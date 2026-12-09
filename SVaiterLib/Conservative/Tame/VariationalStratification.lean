import SVaiterLib.Conservative.Tame.AEGradientOpen
import SVaiterLib.Conservative.Tame.DefinableClarke
import SVaiterLib.OMinimal.Dimension
import SVaiterLib.OMinimal.TangentProjection

/-!
# Variational stratification of definable conservative fields

Bolte, Pauwels, arXiv:1909.10300v4, Theorem 5 (t:var), proved along the remark "Alternative proof" (repeated
use of Theorem 1), not along the paper's ODE argument.

## Main results

* `pfBad_eq`, `isDefinableIn_pfBad`: the bad set `pfBad M f D` of a definable stratum is definable (first-order
  `ε`-`δ` formula).
* `dimE_lt_of_locally_subset_image`: a set locally covered by differentiable images of null subsets of `ℝ^k`
  has dimension `< k`.
* `IsConservativeFieldFor.dimE_pfBad_lt`: on a `C¹` stratum of dimension `k`, `dim (pfBad M f D) < k`.
* `IsConservativeFieldFor.exists_goodCover`: exhaustion by induction on the dimension.
* `IsConservativeFieldFor.hasVariationalStratification_of_definable`: **Theorem 5**, with `C¹` strata
  (unconditional). `IsConservativeFieldFor.hasVariationalStratification_of_definable_of_badSet` derives it
  from the Whitney (a) bad-set lemmas (`WhitneyBadSetLemma S`, `WhitneyBadSetLemmaGraph S`) taken as
  hypotheses; they are only used to make the final stratification Whitney, and are proved in
  `SVaiterLib.OMinimal.BadSetLemma` / `BadSetGraph`.

## Proof

Cell-decompose a definable set `A` of dimension `≤ k` (cells `C` are `C¹`, `f` is `C¹` on each). On each cell,
the bad set `pfBad C f D` is definable of dimension `< dim C ≤ k`, and on `C \ pfBad C f D` every `v ∈ D x` is a
gradient of `f` along the piece. The union of the bad sets has dimension `< k`; recurse. The finitely many good
pieces cover `ℝ^p`; a Whitney stratification adapted to them has strata contained in good pieces, and the
gradient property passes to subsets (`HasFDerivWithinAt.mono`), which gives the projection formula on every
stratum (`image_starProjection_eq_of_forall`). The refinement step uses no tangent-space comparison.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open SVaiterLib.OMinimal

namespace SVaiterLib.Conservative

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient of `f` along `M` at `x`, in `ε`-`δ` form. -/
theorem hasFDerivWithinAt_innerSL_iff {f : E → ℝ} {M : Set E} {x v : E} :
    HasFDerivWithinAt f (innerSL ℝ v) M x ↔ ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y ∈ M, ‖y - x‖ < δ →
      |f y - f x - ⟪v, y - x⟫| ≤ ε * ‖y - x‖ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  simp only [dist_eq_norm, innerSL_apply_apply, Real.norm_eq_abs]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun y hy hd ↦ h hd hy⟩, fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun y hd hy ↦ h y hy hd⟩⟩

end General

section Euclidean

variable {S : Real.OMinimalStructure} {p : ℕ}

local notation "𝔼" p => EuclideanSpace ℝ (Fin p)

/-- `pfBad` as a first-order formula. -/
theorem pfBad_eq (M : Set (𝔼 p)) (f : (𝔼 p) → ℝ) (D : (𝔼 p) → Set (𝔼 p)) :
    pfBad M f D = {x | x ∈ M ∧ ∃ v : 𝔼 p, v ∈ D x ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ y : 𝔼 p, y ∈ M ∧ ‖y - x‖ < δ ∧ ε * ‖y - x‖ < |f y - f x - ⟪v, y - x⟫|} := by
  ext x
  simp only [pfBad, mem_ofPred_eq, hasFDerivWithinAt_innerSL_iff]
  push Not
  rfl

/-- The bad set of a definable stratum for a definable field and potential is definable. -/
theorem isDefinableIn_pfBad {M : Set (𝔼 p)} (hM : IsDefinableIn S M) {f : (𝔼 p) → ℝ}
    (hf : IsDefinableFunIn S f) {D : (𝔼 p) → Set (𝔼 p)} (hD : IsDefinableSetValued S D) :
    IsDefinableIn S (pfBad M f D) := by
  rw [pfBad_eq, isDefinableIn_iff]
  refine defSet_and (hM.defSet DefMap.id) (defSet_exists_vec (defSet_and ?_ (defSet_exists_real
    (defSet_and (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) (defSet_forall_real (defSet_imp
      (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) (defSet_exists_vec ?_)))))))
  · exact (hD.defSet (DefMap.var Sum.inl) (DefMap.var Sum.inr)).of_eq (by ext z; simp)
  · set X : Fin p → (((Fin p ⊕ Fin p) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin p :=
      Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
    set V : Fin p → (((Fin p ⊕ Fin p) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin p :=
      Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr
    have hY := DefMap.var (S := S) (Sum.inr : Fin p → (((Fin p ⊕ Fin p) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin p)
    have hX := DefMap.var (S := S) X
    have hV := DefMap.var (S := S) V
    have hYX := hY.sub hX
    refine (defSet_and (hM.defSet hY) (defSet_and (DefSet.lt_fun (defFun_norm hYX)
      (DefFun.proj (Sum.inl (Sum.inr 0))))
      (DefSet.lt_fun ((DefFun.proj (Sum.inl (Sum.inl (Sum.inr 0)))).mul (defFun_norm hYX))
        (DefFun.abs (((hf.defFun hY).sub (hf.defFun hX)).sub (defFun_inner hV hYX)))))).of_eq ?_
    ext z
    simp only [mem_ofPred_eq, WithLp.toLp_sub, Function.comp_assoc, X, V]
    rfl

/-- **Dimension of locally null images.** If near each of its points `A ⊆ ℝ^n` is contained in the image of a
Lebesgue-null subset of `ℝ^k` by a differentiable map, then `dim A < k` (no definability needed). -/
theorem dimE_lt_of_locally_subset_image {n k : ℕ} {A : Set (𝔼 n)}
    (h : ∀ x ∈ A, ∃ W ∈ 𝓝 x, ∃ ψ : (𝔼 k) → (𝔼 n), Differentiable ℝ ψ ∧
      ∃ N : Set (𝔼 k), volume N = 0 ∧ A ∩ W ⊆ ψ '' N) : dimE A < k := by
  choose! W hW ψ hψ N hN hsub using h
  obtain ⟨t, htA, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A) (f := W)
    fun x hx ↦ mem_nhdsWithin_of_mem_nhds (hW x hx)
  rw [dimE, dim_lt_coe_iff]
  rintro ⟨σ, -, hint⟩
  apply hint.ne_empty
  apply interior_eq_empty_of_volume_eq_zero
  let χ : (𝔼 n) → (Fin k → ℝ) → (Fin k → ℝ) := fun x z ↦ projCoords σ (ψ x (WithLp.toLp 2 z)).ofLp
  have hsub' : projCoords σ '' {y : Fin n → ℝ | WithLp.toLp 2 y ∈ A} ⊆
      ⋃ x ∈ t, χ x '' {z | WithLp.toLp 2 z ∈ N x} := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.mp (hcov hy)
    obtain ⟨m, hm, hme⟩ := hsub x (htA hxt) ⟨hy, hyW⟩
    exact mem_iUnion₂.mpr ⟨x, hxt, m.ofLp, by simpa using hm, by simp [χ, hme]⟩
  refine measure_mono_null hsub' ((measure_biUnion_null_iff htc).mpr fun x hx ↦ ?_)
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (by rw [volume_preimage_toLp]; exact hN x (htA hx))
  have h1 : Differentiable ℝ (fun z : Fin k → ℝ ↦ (WithLp.toLp 2 z : 𝔼 k)) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.differentiable
  have h2 : Differentiable ℝ (fun y : 𝔼 n ↦ projCoords σ y.ofLp) :=
    ((projCoordsL σ).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).differentiable
  exact (h2.comp ((hψ x (htA hx)).comp h1)).differentiableOn

/-- **The bad set of a stratum is small** (arXiv:1909.10300v4, alternative proof of Theorem 5): for a
conservative field `D` for `f`, a `C¹` submanifold `M` of dimension `k` on which `f` is `C¹`,
`dim (pfBad M f D) < k`. -/
theorem IsConservativeFieldFor.dimE_pfBad_lt {D : (𝔼 p) → Set (𝔼 p)} {f : (𝔼 p) → ℝ}
    (hD : IsConservativeFieldFor D f) {M : Set (𝔼 p)} (hM : IsSubmanifold 1 M) (hf : IsCrOn 1 f M)
    {k : ℕ} (hk : ∀ x ∈ M, Module.finrank ℝ (tangentSpace M x) = k) : dimE (pfBad M f D) < k := by
  refine dimE_lt_of_locally_subset_image fun x hx ↦ ?_
  obtain ⟨W, hW, ψ, hψ, N, hN, hsub⟩ := hD.exists_pfBad_subset_image hM hf hx.1
  have := hk x hx.1
  subst this
  exact ⟨W, hW, ψ, hψ, N, hN, hsub⟩

/-- `f` has gradient `v` along `P` at `x` for every `v ∈ D x`, at every `x ∈ P`. -/
def IsGoodPiece (f : (𝔼 p) → ℝ) (D : (𝔼 p) → Set (𝔼 p)) (P : Set (𝔼 p)) : Prop :=
  ∀ x ∈ P, ∀ v ∈ D x, HasFDerivWithinAt f (innerSL ℝ v) P x

/-- **Exhaustion** (induction on the dimension): every definable set of dimension `< k` is covered by finitely
many definable sets on each of which every `v ∈ D x` is a gradient of `f` along the set. -/
theorem IsConservativeFieldFor.exists_goodCover {D : (𝔼 p) → Set (𝔼 p)} {f : (𝔼 p) → ℝ}
    (hD : IsConservativeFieldFor D f) (hDd : IsDefinableSetValued S D) (hfd : IsDefinableFunIn S f) :
    ∀ (k : ℕ) (A : Set (𝔼 p)), S.IsDefinableEuclidean A → dimE A < k →
      ∃ 𝒬 : Finset (Set (𝔼 p)), (∀ P ∈ 𝒬, S.IsDefinableEuclidean P ∧ IsGoodPiece f D P) ∧
        A ⊆ ⋃ P ∈ 𝒬, P := by
  classical
  intro k
  induction k with
  | zero =>
    intro A _ hdim
    have hA : A = ∅ := by
      rw [← dimE_eq_bot_iff]
      simpa using hdim
    exact ⟨∅, by simp, by simp [hA]⟩
  | succ k ih =>
    intro A hA hdim
    obtain ⟨N, C, d, hC, -, hcov, hadapt, hfC, hdC⟩ := exists_cellDecomposition (D := S) {A}
      (by simpa using hA) (fun _ : Fin 1 ↦ f)
      (fun _ ↦ isDefinableFunIn_iff_isDefinableEuclideanFun.mp hfd)
    set I := Finset.univ.filter fun i ↦ C i ⊆ A
    have hdI : ∀ i ∈ I, d i ≤ k := by
      intro i hi
      have h1 : (d i : WithBot ℕ) < (k + 1 : ℕ) := by
        rw [← (hdC i).1]
        exact (dimE_mono (Finset.mem_filter.mp hi).2).trans_lt hdim
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h1)
    have hRd : ∀ i, S.IsDefinableEuclidean (pfBad (C i) f D) := fun i ↦
      isDefinableIn_pfBad (hC i).2.1 hfd hDd
    have hB : S.IsDefinableEuclidean (⋃ i ∈ I, pfBad (C i) f D) :=
      isDefinableEuclidean_biUnion I fun i _ ↦ hRd i
    have hBdim : dimE (⋃ i ∈ I, pfBad (C i) f D) < k :=
      dimE_biUnion_lt I (fun i _ ↦ hRd i) fun i hi ↦
        (hD.dimE_pfBad_lt (hC i).1 (hfC i 0) (hdC i).2).trans_le (by exact_mod_cast hdI i hi)
    obtain ⟨𝒬, h𝒬, hB𝒬⟩ := ih _ hB hBdim
    refine ⟨𝒬 ∪ I.image fun i ↦ C i \ pfBad (C i) f D, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_union.mp hP with hP | hP
      · exact h𝒬 P hP
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
        refine ⟨(hC i).2.1.sdiff (hRd i), fun x hx v hv ↦ ?_⟩
        by_contra hnot
        exact hx.2 ⟨hx.1, v, hv, fun h ↦ hnot (h.mono sdiff_subset)⟩
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x : x ∈ ⋃ i, C i)
      have hiA : C i ⊆ A := (hadapt i A (Finset.mem_singleton_self A)).resolve_right
        fun h ↦ disjoint_left.mp h hxi hx
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA⟩
      by_cases hxR : x ∈ pfBad (C i) f D
      · obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp (hB𝒬 (mem_iUnion₂.mpr ⟨i, hiI, hxR⟩))
        exact mem_iUnion₂.mpr ⟨P, Finset.mem_union_left _ hP, hxP⟩
      · exact mem_iUnion₂.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiI), hxi, hxR⟩

/-- **Theorem 5** (t:var), arXiv:1909.10300v4: a definable conservative field `D` with a definable potential
`f` on `ℝ^p` has a `C¹` variational stratification: there is a `C¹` Whitney stratification of `ℝ^p` on whose
strata `f` is `C¹` and `Proj_{T_x M} D(x) = {grad_M f (x)}` for every `x` in every stratum `M`.
Conditional on the Whitney (a) bad-set lemma for `S` (`WhitneyBadSetLemma S`, `WhitneyBadSetLemmaGraph S`),
used only to make the final stratification Whitney. Proof: the "alternative proof" remark (Theorem 1 on each
stratum, exhaustion by dimension), not the paper's ODE argument. -/
theorem IsConservativeFieldFor.hasVariationalStratification_of_definable_of_badSet (hW : WhitneyBadSetLemma S)
    (hWg : WhitneyBadSetLemmaGraph S) {D : (𝔼 p) → Set (𝔼 p)} {f : (𝔼 p) → ℝ}
    (hD : IsConservativeFieldFor D f) (hDd : IsDefinableSetValued S D) (hfd : IsDefinableFunIn S f) :
    HasVariationalStratification 1 f D := by
  obtain ⟨𝒬, h𝒬, hcov⟩ := hD.exists_goodCover hDd hfd (p + 1) univ
    (Real.OMinimalStructure.IsDefinableEuclidean.univ S p)
    ((dimE_le_ambient _).trans_lt (by exact_mod_cast Nat.lt_succ_self p))
  obtain ⟨n, M, hM, hWM, hfM, -, -, hadapt⟩ := exists_whitneyStratification_of_badSet hW hWg 𝒬
    (fun P hP ↦ (h𝒬 P hP).1) (isDefinableFunIn_iff_isDefinableEuclideanFun.mp hfd)
    hD.locallyLipschitz.continuous
  refine ⟨n, M, hM, hWM, hfM, fun i x hx ↦ ?_⟩
  obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  have hMP : M i ⊆ P := (hadapt i P hP).resolve_right fun h ↦ disjoint_left.mp h hx hxP
  exact image_starProjection_eq_of_forall hx (hfM i) (hD.nonempty x)
    fun v hv ↦ ((h𝒬 P hP).2 x hxP v hv).mono hMP

/-- **Theorem 5** (t:var) of Bolte–Pauwels, unconditional, with `C¹` strata: a definable conservative field
with a definable potential admits a variational (Whitney `C¹`) stratification. -/
theorem IsConservativeFieldFor.hasVariationalStratification_of_definable {D : (𝔼 p) → Set (𝔼 p)}
    {f : (𝔼 p) → ℝ} (hD : IsConservativeFieldFor D f) (hDd : IsDefinableSetValued S D)
    (hfd : IsDefinableFunIn S f) : HasVariationalStratification 1 f D :=
  hD.hasVariationalStratification_of_definable_of_badSet (SVaiterLib.OMinimal.whitneyBadSetLemma S)
    (SVaiterLib.OMinimal.whitneyBadSetLemmaGraph S) hDd hfd

end Euclidean

end SVaiterLib.Conservative
