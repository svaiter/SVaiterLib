import Mathlib
import SVaiterLib.OMinimal.WhitneyCriterion

/-!
# Auxiliary lemmas for the Whitney (a) bad-set lemma

Analytic, measure-theoretic and definability lemmas used in `SVaiterLib.OMinimal.BadSetLemma`:

* `norm_sub_starProjection_le`, `norm_sub_starProjection_sub_le`: distance to a subspace.
* `exists_le_abs_apply`: a vector of norm `≥ c` has a coordinate of absolute value `≥ c / (n + 1)`.
* `mem_tangentConeAt_of_hasDerivAt`: velocity vectors of curves in `M` are tangent to `M`.
* `hasDerivAt_zero_iff`: first-order form of `HasDerivAt γ ξ 0`.
* `false_of_wing`: the final contradiction of the bad-set lemma (a mean value argument).
* `exists_germ_subset`: a finite cover of `(0, τ)` by definable sets has a member containing some
  `(0, τ')`.
* `exists_interior_nonempty_of_cover`: a countable cover of a non-null set by definable sets has a member
  with nonempty interior.
* `defSet_hasDerivAt`, `defMap_deriv_ite`, `defMap_clm`: definability of derivatives and linear maps.
* `exists_open_differentiableAt`: a definable map is differentiable on an open definable set whose
  complement has empty interior.
* `finrank_tangentSpace_le_dimE`: the tangent spaces of a definable `C¹` submanifold have dimension
  at most its dimension.
-/

open Set Filter Topology Metric MeasureTheory
open Real.OMinimalStructure
open SVaiterLib.Conservative hiding graphOn

namespace SVaiterLib.OMinimal

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Analysis -/

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal projection minimises the distance to the subspace. -/
theorem norm_sub_starProjection_le (K : Submodule ℝ E) [K.HasOrthogonalProjection] (y : E) {x : E}
    (hx : x ∈ K) : ‖y - K.starProjection y‖ ≤ ‖y - x‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ (⟨x, hx⟩ : K)

/-- `y ↦ ‖y - P_K y‖` is `1`-Lipschitz. -/
theorem norm_sub_starProjection_sub_le (K : Submodule ℝ E) [K.HasOrthogonalProjection] (y z : E) :
    ‖z - K.starProjection z‖ - ‖y - K.starProjection y‖ ≤ ‖z - y‖ := by
  have h1 : z - K.starProjection z = (y - K.starProjection y) + ((z - y) - K.starProjection (z - y)) := by
    rw [map_sub]; abel
  have h2 : ‖(z - y) - K.starProjection (z - y)‖ ≤ ‖z - y‖ := by
    simpa using norm_sub_starProjection_le K (z - y) K.zero_mem
  rw [h1]
  linarith [norm_add_le (y - K.starProjection y) ((z - y) - K.starProjection (z - y))]

/-- Velocity vectors of curves in `M` are tangent to `M`. -/
theorem mem_tangentConeAt_of_hasDerivAt {M : Set E} {γ : ℝ → E} {v : E} (hγ : HasDerivAt γ v 0)
    (hM : ∀ᶠ r in 𝓝 0, γ r ∈ M) : v ∈ tangentConeAt ℝ M (γ 0) := by
  have hmaps := hγ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := {r | γ r ∈ M})
  rw [tangentConeAt_of_mem_nhds hM] at hmaps
  have h := tangentConeAt_mono (image_subset_iff.mpr fun r hr ↦ hr) (hmaps (mem_univ (1 : ℝ)))
  simpa using h

/-- First-order form of `HasDerivAt γ ξ 0`. -/
theorem hasDerivAt_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → F} {ξ : F} :
    HasDerivAt γ ξ 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, |r| < ρ →
      ‖γ r - γ 0 - r • ξ‖ ≤ ε * |r| := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [Metric.eventually_nhds_iff]
  simp only [zero_add, Real.norm_eq_abs, dist_zero_right]

end Analysis

/-- A vector of norm `≥ c` has a coordinate of absolute value `≥ c / (n + 1)`. -/
theorem exists_le_abs_apply {n : ℕ} {x : 𝔼 n} {c : ℝ} (hc : 0 < c) (hx : c ≤ ‖x‖) :
    ∃ k, c / (n + 1) ≤ |x k| := by
  by_contra h
  push Not at h
  have hsq : ‖x‖ ^ 2 = ∑ k, |x k| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hlt : ∑ k : Fin n, |x k| ^ 2 ≤ ∑ _k : Fin n, (c / (n + 1)) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (abs_nonneg _) (h k).le 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have h1 : (n : ℝ) * (c / (n + 1)) ^ 2 < c ^ 2 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : (n : ℝ) < (n + 1) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hc]
  have h2 : c ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hc.le hx 2
  linarith

/-- **The final contradiction of the bad-set lemma.** If, on an open set `W`, the derivatives along `a`
of `w ↦ σ * g w t k` are `≥ c > 0` for all small `t > 0`, then `g w t` cannot be `≤ t` in norm. -/
theorem false_of_wing {d n : ℕ} {W : Set (Fin d → ℝ)} (hWo : IsOpen W) (hWne : W.Nonempty)
    {a : Fin d → ℝ} {g : (Fin d → ℝ) → ℝ → 𝔼 n} {k : Fin n} {σ c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hσ : |σ| ≤ 1)
    (hder : ∀ w ∈ W, ∀ t, 0 < t → t < τ → ∃ ξ, c ≤ ξ ∧ HasDerivAt (fun r : ℝ ↦ σ * g (w + r • a) t k) ξ 0)
    (hsmall : ∀ w ∈ W, ∀ t, 0 < t → ‖g w t‖ ≤ t) : False := by
  obtain ⟨w₀, hw₀⟩ := hWne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hWo w₀ hw₀
  set r₀ := ρ / (2 * (‖a‖ + 1)) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hseg : ∀ r ∈ Icc (0 : ℝ) r₀, w₀ + r • a ∈ W := fun r hr ↦ hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
    calc r * ‖a‖ ≤ r₀ * (‖a‖ + 1) := by nlinarith [hr.2, norm_nonneg a, hr.1]
      _ = ρ / 2 := by rw [hr₀]; field_simp
      _ < ρ := by linarith)
  set t := min (τ / 2) (c * r₀ / 4) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by positivity)
  have htτ : t < τ := (min_le_left _ _).trans_lt (by linarith)
  set q : ℝ → ℝ := fun r ↦ σ * g (w₀ + r • a) t k
  have hq : ∀ r ∈ Icc (0 : ℝ) r₀, ∃ ξ, c ≤ ξ ∧ HasDerivAt q ξ r := by
    intro r hr
    obtain ⟨ξ, hξ, hd⟩ := hder _ (hseg r hr) t ht0 htτ
    refine ⟨ξ, hξ, ?_⟩
    have := (show HasDerivAt (fun r' : ℝ ↦ σ * g (w₀ + r • a + r' • a) t k) ξ (r - r) by
      rw [sub_self]; exact hd).comp_sub_const r
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun r' ↦ ?_)
    show σ * g (w₀ + r' • a) t k = σ * g (w₀ + r • a + (r' - r) • a) t k
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hcont : ContinuousOn q (Icc 0 r₀) := fun r hr ↦ by
    obtain ⟨ξ, -, hd⟩ := hq r hr
    exact hd.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ q (interior (Icc 0 r₀)) := fun r hr ↦ by
    obtain ⟨ξ, -, hd⟩ := hq r (interior_subset hr)
    exact hd.differentiableAt.differentiableWithinAt
  have hge : ∀ r ∈ interior (Icc (0 : ℝ) r₀), c ≤ deriv q r := fun r hr ↦ by
    obtain ⟨ξ, hξ, hd⟩ := hq r (interior_subset hr)
    rw [hd.deriv]; exact hξ
  have hmvt := (convex_Icc (0 : ℝ) r₀).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge 0
    ⟨le_rfl, hr₀pos.le⟩ r₀ ⟨hr₀pos.le, le_rfl⟩ hr₀pos.le
  have hbound : ∀ r ∈ Icc (0 : ℝ) r₀, |q r| ≤ t := fun r hr ↦ by
    simp only [q, abs_mul]
    calc |σ| * |g (w₀ + r • a) t k| ≤ 1 * ‖g (w₀ + r • a) t‖ :=
          mul_le_mul hσ (by
            have := PiLp.norm_apply_le (g (w₀ + r • a) t) k
            rwa [Real.norm_eq_abs] at this)
            (abs_nonneg _) zero_le_one
      _ ≤ t := by rw [one_mul]; exact hsmall _ (hseg r hr) t ht0
  have h1 := hbound r₀ ⟨hr₀pos.le, le_rfl⟩
  have h2 := hbound 0 ⟨le_rfl, hr₀pos.le⟩
  have h3 : t ≤ c * r₀ / 4 := min_le_right _ _
  have h4 : q r₀ - q 0 ≤ 2 * t := by linarith [abs_le.mp h1, abs_le.mp h2]
  nlinarith

/-! ### O-minimality in one variable, measure -/

section OMin

variable {S : Real.OMinimalStructure}

/-- A finite cover of `(0, τ)` by definable sets has a member containing some `(0, τ')`. -/
theorem exists_germ_subset {ι : Type*} [Fintype ι] {A : ι → Set ℝ} (hA : ∀ i, DefSet₁ S (A i))
    {τ : ℝ} (hτ : 0 < τ) (hcov : Ioo 0 τ ⊆ ⋃ i, A i) : ∃ i, ∃ τ' > 0, Ioo 0 τ' ⊆ A i := by
  by_contra hno
  push Not at hno
  have hgerm : ∀ i, ∃ v ∈ Ioc 0 τ, Disjoint (Ioo 0 v) (A i) := fun i ↦ by
    obtain ⟨v, hv, h | h⟩ := (hA i).germ hτ
    · exact absurd h (hno i v hv.1)
    · exact ⟨v, hv, h⟩
  choose v hv hdisj using hgerm
  obtain ⟨i₀, -⟩ := mem_iUnion.mp (hcov ⟨half_pos hτ, half_lt_self hτ⟩)
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ v ⟨i₀, Finset.mem_univ _⟩
  have hvj := (hv j).1
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨half_pos hvj, (half_lt_self hvj).trans_le (hv j).2⟩)
  exact (hdisj i).notMem_of_mem_left ⟨half_pos hvj,
    (half_lt_self hvj).trans_le (hj i (Finset.mem_univ _))⟩ hi

/-- A countable cover of a non-null set by definable sets has a member with nonempty interior. -/
theorem exists_interior_nonempty_of_cover {ι : Type*} [Countable ι] {k : ℕ} {W : Set (Fin k → ℝ)}
    (hW : volume W ≠ 0) {A : ι → Set (Fin k → ℝ)} (hA : ∀ i, S.IsDefinable (A i))
    (hcov : W ⊆ ⋃ i, A i) : ∃ i, (interior (A i)).Nonempty := by
  by_contra h
  push Not at h
  apply hW
  refine measure_mono_null hcov (measure_iUnion_null fun i ↦ ?_)
  exact volume_eq_zero_of_interior_eq_empty (hA i) (h i)

end OMin

/-! ### Definability of derivatives and linear maps -/

section Def

variable {S : Real.OMinimalStructure} {n : ℕ}

/-- **Definability of `HasDerivAt`** for a definable family of curves `F w : ℝ → ℝⁿ` (indexed by a finite
tuple `w`), with definable substitutions `P` for the index and `Ξ` for the velocity. -/
theorem defSet_hasDerivAt {α β : Type} [Finite α] {F : (α → ℝ) → ℝ → 𝔼 n}
    (hF : DefMap S (fun z : α ⊕ Fin 1 → ℝ ↦ (F (z ∘ Sum.inl) (z (Sum.inr 0))).ofLp))
    {P : (β → ℝ) → (α → ℝ)} (hP : DefMap S P) {Ξ : (β → ℝ) → (Fin n → ℝ)} (hΞ : DefMap S Ξ) :
    DefSet S {w | HasDerivAt (F (P w)) (WithLp.toLp 2 (Ξ w)) 0} := by
  have hsub : ∀ {γ : Type} {Q : (γ → ℝ) → (α → ℝ)} {R : (γ → ℝ) → ℝ}, DefMap S Q → DefFun S R →
      DefMap S (fun z ↦ (F (Q z) (R z)).ofLp) := fun {γ Q R} hQ hR ↦
    hF.comp (F := fun z : γ → ℝ ↦ Sum.elim (Q z) (fun _ : Fin 1 ↦ R z)) (hQ.sumElim fun _ ↦ hR)
  have h : DefSet S {w : β → ℝ | ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, |r| < ρ →
      ‖F (P w) r - F (P w) 0 - r • WithLp.toLp 2 (Ξ w)‖ ≤ ε * |r|} := by
    refine defSet_forall_real (defSet_imp (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
    refine defSet_exists_real (defSet_and (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
    refine defSet_forall_real
      (defSet_imp (DefSet.lt_fun (DefFun.abs (DefFun.proj _)) (DefFun.proj _)) ?_)
    refine DefSet.le_fun ?_ ((DefFun.proj _).mul (DefFun.abs (DefFun.proj _)))
    have hQ := defMap_comp_var hP (Sum.inl ∘ Sum.inl ∘ Sum.inl :
      β → ((β ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
    have hΞ' := defMap_comp_var hΞ (Sum.inl ∘ Sum.inl ∘ Sum.inl :
      β → ((β ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
    exact (defFun_norm (((hsub hQ (DefFun.proj (Sum.inr 0))).sub (hsub hQ (DefFun.const 0))).sub
      (DefMap.smul (DefFun.proj (Sum.inr 0)) hΞ'))).congr fun z ↦ by simp [Function.comp_def]
  refine h.of_eq ?_
  ext w
  simp only [mem_ofPred_eq]
  exact hasDerivAt_zero_iff.symm

open scoped Classical in
/-- The derivative at `0` of a definable family of curves, on a definable set `Ω` of indices where it
exists (extended by `0`), is definable. -/
theorem defMap_deriv_ite {α : Type} [Finite α] {F : (α → ℝ) → ℝ → 𝔼 n}
    (hF : DefMap S (fun z : α ⊕ Fin 1 → ℝ ↦ (F (z ∘ Sum.inl) (z (Sum.inr 0))).ofLp))
    {Ω : Set (α → ℝ)} (hΩ : DefSet S Ω) (hdiff : ∀ w ∈ Ω, DifferentiableAt ℝ (F w) 0) :
    DefMap S (fun w ↦ (if w ∈ Ω then deriv (F w) 0 else 0 : 𝔼 n).ofLp) := by
  refine defMap_of_graph ?_
  have h : DefSet S {z : α ⊕ Fin n → ℝ |
      (z ∘ Sum.inl ∈ Ω ∧ HasDerivAt (F (z ∘ Sum.inl)) (WithLp.toLp 2 (z ∘ Sum.inr)) 0) ∨
      (¬ z ∘ Sum.inl ∈ Ω ∧ ‖(WithLp.toLp 2 (z ∘ Sum.inr) : 𝔼 n)‖ = 0)} :=
    defSet_or (defSet_and (hΩ.comp Sum.inl) (defSet_hasDerivAt hF (DefMap.var Sum.inl)
      (DefMap.var Sum.inr))) (defSet_and (defSet_not (hΩ.comp Sum.inl))
        (DefSet.eq_fun (defFun_norm (DefMap.var Sum.inr)) (DefFun.const 0)))
  refine h.of_eq ?_
  ext z
  simp only [mem_ofPred_eq]
  by_cases hz : z ∘ Sum.inl ∈ Ω
  · simp only [hz, true_and, not_true_eq_false, false_and, or_false, ite_true]
    exact ⟨fun h ↦ h.deriv.symm, fun h ↦ h ▸ (hdiff _ hz).hasDerivAt⟩
  · simp [hz]

/-- Linear maps are definable. -/
theorem defMap_clm {k : ℕ} (L : (𝔼 n) →L[ℝ] (Fin k → ℝ)) :
    DefMap S (fun x : Fin n → ℝ ↦ L (WithLp.toLp 2 x)) := by
  intro j
  refine (DefFun.sum Finset.univ fun i _ ↦ (DefFun.const (L (EuclideanSpace.single i 1) j)).mul
    (DefFun.proj i)).congr fun x ↦ ?_
  have hx : WithLp.toLp 2 x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext l
    simp [Pi.single_apply]
  show _ = L (WithLp.toLp 2 x) j
  rw [hx, map_sum]
  simp [Finset.sum_apply, mul_comm]

/-- A function definable on `V` (PaperLib's sense), extended by `0`, is definable. -/
theorem defFun_extend {m : ℕ} {V : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hf : S.IsDefinableFun V f) [DecidablePred (· ∈ V)] :
    DefFun S (fun w ↦ if w ∈ V then f w else 0) := by
  have hV : S.IsDefinable V := hf.definable_domain
  have h := IsDefinableFun.glue hf (IsDefinableFun.const hV.compl 0)
    (h := fun w ↦ if w ∈ V then f w else 0) (fun x hx ↦ by simp [hx]) (fun x hx ↦ by simp [hx.2])
  rw [union_compl_self] at h
  exact isDefinableFun_univ_iff_defFun.mp h

end Def

/-! ### Generic differentiability, dimension of tangent spaces -/

section Dim

variable {S : Real.OMinimalStructure} {n : ℕ}

/-- **Generic differentiability**: a definable map is differentiable on an open definable set whose
complement has empty interior (the union of the interiors of the cells of a `C¹` cell partition on which
its components are `C¹`). -/
theorem exists_open_differentiableAt {m k : ℕ} {φ : (Fin m → ℝ) → (Fin k → ℝ)} (hφ : DefMap S φ) :
    ∃ G : Set (Fin m → ℝ), IsOpen G ∧ S.IsDefinable G ∧ interior Gᶜ = ∅ ∧
      ∀ z ∈ G, DifferentiableAt ℝ φ z := by
  obtain ⟨𝒟, ⟨hcell, -, hcov⟩, -, -, hfun⟩ := exists_cellPartition_smooth_fin (D := S) (k := 1)
    (by norm_num) ∅ (by simp) (fun _ : Fin k ↦ univ) (fun j x ↦ φ x j)
    (fun j ↦ isDefinableFun_univ_iff_defFun.mpr (hφ j))
  have hdef : ∀ C ∈ 𝒟, S.IsDefinable C := fun C hC ↦ (hcell C hC).choose_spec.isDefinable
  refine ⟨⋃ C ∈ 𝒟, interior C, isOpen_biUnion fun C _ ↦ isOpen_interior,
    IsDefinable.biUnion_finset 𝒟 fun C hC ↦ (hdef C hC).interior, ?_, ?_⟩
  · have hsub : (⋃ C ∈ 𝒟, interior C)ᶜ ⊆ ⋃ C ∈ 𝒟, (C \ interior C) := fun z hz ↦ by
      obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ z : z ∈ ⋃ C ∈ 𝒟, C)
      exact mem_iUnion₂.mpr ⟨C, hC, hzC, fun h ↦ hz (mem_iUnion₂.mpr ⟨C, hC, h⟩)⟩
    have hnull : volume (⋃ C ∈ 𝒟, (C \ interior C)) = 0 := by
      refine measure_mono_null le_rfl ((measure_biUnion_null_iff 𝒟.countable_toSet).mpr ?_)
      intro C hC
      refine volume_eq_zero_of_interior_eq_empty ((hdef C hC).sdiff (hdef C hC).interior) ?_
      refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
      exact (interior_subset hz).2 (interior_mono sdiff_subset hz)
    exact interior_eq_empty_of_volume_eq_zero (measure_mono_null hsub hnull)
  · intro z hz
    obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.mp hz
    obtain ⟨τ, hτ⟩ := hcell C hC
    rw [differentiableAt_pi]
    intro j
    obtain ⟨-, g, hg, hgeq⟩ := hfun C hC τ hτ j (subset_univ _)
    have hO := hτ.isOpen_openProj_image
    have hgd : DifferentiableAt ℝ g (τ.openProj z) :=
      (hg.differentiableOn (by norm_num)).differentiableAt
        (hO.mem_nhds ⟨z, interior_subset hzC, rfl⟩)
    have hproj : DifferentiableAt ℝ τ.openProj z := by
      rw [← projCoords_coordIdx, ← coe_projCoordsL]
      exact (projCoordsL τ.coordIdx).differentiableAt
    refine (hgd.comp z hproj).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hzC] with x hx
    exact hgeq x (interior_subset hx)

/-- The tangent spaces of a definable `C¹` submanifold have dimension at most its dimension. -/
theorem finrank_tangentSpace_le_dimE {Y : Set (𝔼 n)} (hY : IsSubmanifold 1 Y)
    (hYd : S.IsDefinableEuclidean Y) {y : 𝔼 n} (hy : y ∈ Y) :
    (Module.finrank ℝ (tangentSpace Y y) : WithBot ℕ) ≤ dimE Y := by
  obtain ⟨T, hT, g, U, hU, hyU, hg, hYU⟩ := hY y hy
  have hgd : DifferentiableAt ℝ g (T.orthogonalProjectionOnto y) :=
    (hg.differentiable (by norm_num)) _
  have hmemYU : ∀ p ∈ U, Tᗮ.orthogonalProjectionOnto p = g (T.orthogonalProjectionOnto p) →
      p ∈ Y := fun p hp hpg ↦ by
    have : p ∈ Y ∩ U := by rw [hYU]; exact ⟨hp, hpg⟩
    exact this.1
  have hgy : Tᗮ.orthogonalProjectionOnto y = g (T.orthogonalProjectionOnto y) := by
    have : y ∈ Y ∩ U := ⟨hy, hyU⟩
    rw [hYU] at this
    exact this.2
  -- `dim T_y Y ≤ dim T`: `P_T` is injective on `T_y Y`
  have hle1 : Module.finrank ℝ (tangentSpace Y y) ≤ Module.finrank ℝ T := by
    have hcone : ∀ v ∈ tangentSpace Y y, Tᗮ.orthogonalProjectionOnto v =
        fderiv ℝ g (T.orthogonalProjectionOnto y) (T.orthogonalProjectionOnto v) := by
      intro v hv
      have hv' : v ∈ (tangentSpace Y y : Set (𝔼 n)) := hv
      rw [hY.coe_tangentSpace le_rfl hy, tangentConeAt_eq_of_chart hy hU hyU hgd hYU] at hv'
      exact hv'
    let f : tangentSpace Y y →ₗ[ℝ] T :=
      T.orthogonalProjectionOnto.toLinearMap ∘ₗ (tangentSpace Y y).subtype
    refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hP : T.orthogonalProjectionOnto (v : 𝔼 n) = 0 := hv
    have hQ : Tᗮ.orthogonalProjectionOnto (v : 𝔼 n) = 0 := by rw [hcone v v.2, hP, map_zero]
    have := T.starProjection_add_starProjection_orthogonal (v : 𝔼 n)
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hP, hQ] at this
    exact Subtype.ext (by simpa using this.symm)
  -- `dim T ≤ dim Y`: a linear map sends `Y ∩ B(y, r)` onto a set with interior in `ℝ^{dim T}`
  set k := Module.finrank ℝ T
  let e : T ≃L[ℝ] (Fin k → ℝ) :=
    (LinearEquiv.ofFinrankEq T (Fin k → ℝ) (by simp [k])).toContinuousLinearEquiv
  let L : (𝔼 n) →L[ℝ] (Fin k → ℝ) := (e : T →L[ℝ] (Fin k → ℝ)).comp T.orthogonalProjectionOnto
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
  set Y' : Set (Fin n → ℝ) := {x | WithLp.toLp 2 x ∈ Y ∧ ‖WithLp.toLp 2 x - y‖ < r}
  have hY'd : S.IsDefinable Y' := by
    have hYd' : IsDefinableIn S Y := hYd
    refine defSet_iff_isDefinable.mp (defSet_and (hYd'.defSet DefMap.id) (DefSet.lt_fun ?_
      (DefFun.const r)))
    exact (defFun_norm (DefMap.id.sub (DefMap.const y.ofLp))).congr fun x ↦ by simp
  set f : (Fin n → ℝ) → (Fin k → ℝ) := fun x ↦ L (WithLp.toLp 2 x)
  have hfdef : S.IsDefinableMap Y' f :=
    ⟨hY'd, fun j ↦ (isDefinableFun_univ_iff_defFun.mpr (defMap_clm L j)).mono hY'd (subset_univ _)⟩
  set O : Set T := {t | (t : 𝔼 n) + (g t : 𝔼 n) ∈ ball y r}
  have hOo : IsOpen O :=
    isOpen_ball.preimage (continuous_subtype_val.add (continuous_subtype_val.comp hg.continuous))
  have hyO : T.orthogonalProjectionOnto y ∈ O := by
    have := T.starProjection_add_starProjection_orthogonal y
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hgy] at this
    simp only [O, mem_ofPred_eq, this]
    exact mem_ball_self hr
  have hsub : e '' O ⊆ f '' Y' := by
    rintro _ ⟨t, ht, rfl⟩
    set p : 𝔼 n := (t : 𝔼 n) + (g t : 𝔼 n)
    have h1 : T.orthogonalProjectionOnto p = t := by
      simp only [p, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g _).2, add_zero]
    have h2 : Tᗮ.orthogonalProjectionOnto p = g t := by
      simp only [p, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero t.2, zero_add]
    have hpY : p ∈ Y := hmemYU p (hball ht) (by rw [h1, h2])
    refine ⟨p.ofLp, ⟨by simpa using hpY, by
      have ht' : p ∈ ball y r := ht
      simpa [← dist_eq_norm] using ht'⟩, ?_⟩
    simp [f, L, h1]
  have hint : (interior (f '' Y')).Nonempty :=
    ⟨e (T.orthogonalProjectionOnto y), interior_mono hsub
      (mem_interior_iff_mem_nhds.mpr ((e.toHomeomorph.isOpenMap O hOo).mem_nhds ⟨_, hyO, rfl⟩))⟩
  have hdimk : dim (f '' Y') = k := dim_eq_ambient_iff.mpr hint
  have hle2 : (k : WithBot ℕ) ≤ dimE Y := by
    rw [← hdimk]
    refine (dim_image_le hfdef).trans (dim_mono fun x hx ↦ hx.1)
  exact (Nat.cast_le.mpr hle1).trans hle2

end Dim

end SVaiterLib.OMinimal
