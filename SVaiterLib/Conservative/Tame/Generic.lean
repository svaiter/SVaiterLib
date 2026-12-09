import Mathlib
import SVaiterLib.Conservative.AEGradient
import SVaiterLib.Conservative.Tame.Definable
import SVaiterLib.OMinimal.Cells
import SVaiterLib.Conservative.DefinableAD

/-!
# Definable conservative fields are gradients outside finitely many manifolds

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4: the manifold part of Corollary 6 (`D_f = {∇f}` "on the complement of finitely
many smooth manifolds with dimension at most `p − 1`") and of Corollary 7 (cor. `l:BP`), for an arbitrary
definable conservative field.

## Main results

* `defSet_hasGradientAt`: for a definable `f : ℝ^p → ℝ`, the relation `HasGradientAt f g x` is definable in
  `(x, g)` (ε–δ formula).
* `isDefinableIn_not_eq_gradient`: for definable `f` and `D`, the bad set
  `{x | ¬ (DifferentiableAt ℝ f x ∧ D x = {∇f x})}` is definable.
* `IsConservativeFieldFor.exists_submanifolds_eq_gradient`: if `D` is a definable conservative field for a
  definable `f`, the bad set is the disjoint union of finitely many definable `C¹` submanifolds, each of
  o-minimal dimension and tangent dimension `≤ p − 1`; outside of them `f` is differentiable and
  `D x = {∇f x}`.
* `Program.exists_submanifolds_forwardField_eq_gradient`, `Program.exists_submanifolds_backwardField_eq_gradient`:
  **Corollary 6**, equation (Df=grad), for the automatic differentiation fields of a program with definable
  elementary functions and fields (definability from `SVaiterLib/Conservative/DefinableAD.lean`).
* `FFNet.exists_submanifolds_bpField_eq_gradient`: **Corollary 7** (l:BP), manifold claim, for the
  backpropagation field `BP_{f_i}` of a feed-forward network with definable activations, loss and fields.

## Proof

The bad set is definable and Lebesgue null (Theorem 1, `IsConservativeFieldFor.ae_eq_gradient`), hence of
dimension `< p` (`dimE_lt_ambient_iff_volume`). A `C¹` cell decomposition adapted to it
(`exists_cellDecomposition`) writes it as the union of the cells it contains, each of dimension `≤ p − 1`.
This differs from the paper's proof (which goes through the variational stratification of Theorem 5 and the
strata of maximal dimension) and does not need the projection formula.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open Real.OMinimalStructure

namespace SVaiterLib.Conservative

open SVaiterLib.OMinimal (dimE dimE_mono dimE_lt_ambient_iff_volume exists_cellDecomposition)

local notation "𝔼" p => EuclideanSpace ℝ (Fin p)

variable {S : Real.OMinimalStructure} {p : ℕ}

/-- ε–δ form of `HasGradientAt`. -/
theorem hasGradientAt_iff_forall_abs_le {f : (𝔼 p) → ℝ} {g x : 𝔼 p} :
    HasGradientAt f g x ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : 𝔼 p, ‖h‖ < δ → |f (x + h) - f x - ⟪g, h⟫| ≤ ε * ‖h‖ := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  simp only [Metric.eventually_nhds_iff, dist_zero_right, Real.norm_eq_abs]

/-- For a definable `f`, the relation `HasGradientAt f g x` is definable in `(x, g)` (variables `Sum.inl`
for `x`, `Sum.inr` for `g`). -/
theorem defSet_hasGradientAt {f : (𝔼 p) → ℝ} (hf : IsDefinableFunIn S f) :
    DefSet S {w : Fin p ⊕ Fin p → ℝ |
      HasGradientAt f (WithLp.toLp 2 (w ∘ Sum.inr)) (WithLp.toLp 2 (w ∘ Sum.inl))} := by
  -- innermost block: `x, g, ε, δ, h`
  let X : ((((Fin p ⊕ Fin p) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin p → ℝ) → (Fin p → ℝ) :=
    fun w ↦ w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let G : ((((Fin p ⊕ Fin p) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin p → ℝ) → (Fin p → ℝ) :=
    fun w ↦ w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr
  let H : ((((Fin p ⊕ Fin p) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin p → ℝ) → (Fin p → ℝ) := fun w ↦ w ∘ Sum.inr
  have hX : DefMap S X := DefMap.var _
  have hG : DefMap S G := DefMap.var _
  have hH : DefMap S H := DefMap.var _
  have h1 : DefSet S {w : (((Fin p ⊕ Fin p) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin p → ℝ |
      ‖(WithLp.toLp 2 (H w) : 𝔼 p)‖ < w (Sum.inl (Sum.inr 0)) →
        |f (WithLp.toLp 2 (X w + H w)) - f (WithLp.toLp 2 (X w)) -
            ⟪(WithLp.toLp 2 (G w) : 𝔼 p), WithLp.toLp 2 (H w)⟫| ≤
          w (Sum.inl (Sum.inl (Sum.inr 0))) * ‖(WithLp.toLp 2 (H w) : 𝔼 p)‖} :=
    (DefSet.lt_fun (defFun_norm hH) (DefFun.proj _)).imp
      (DefSet.le_fun ((((hf.defFun (hX.add hH)).sub (hf.defFun hX)).sub
        (defFun_inner hG hH)).abs) ((DefFun.proj _).mul (defFun_norm hH)))
  have h2 := DefSet.exists_ ((DefSet.lt_fun (DefFun.const 0) (DefFun.proj (Sum.inr 0))).inter
    (DefSet.forall_ h1))
  have h3 := DefSet.forall_ ((DefSet.lt_fun (DefFun.const 0) (DefFun.proj (Sum.inr 0))).imp h2)
  refine h3.of_eq ?_
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, hasGradientAt_iff_forall_abs_le, X, G, H]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hh⟩ := h ![ε] hε
    exact ⟨δ 0, hδ, fun u hu ↦ by simpa [Function.comp_def] using hh u.ofLp (by simpa using hu)⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hh⟩ := h (ε 0) hε
    exact ⟨![δ], hδ, fun u hu ↦ by simpa [Function.comp_def] using hh (WithLp.toLp 2 u) (by simpa using hu)⟩

/-- **Definability of the bad set.** For definable `f` and `D`, the set of points where `f` is not
differentiable or `D x ≠ {∇f x}` is definable. -/
theorem isDefinableIn_not_eq_gradient {f : (𝔼 p) → ℝ} {D : (𝔼 p) → Set (𝔼 p)}
    (hf : IsDefinableFunIn S f) (hD : IsDefinableSetValued S D) :
    IsDefinableIn S {x | ¬ (DifferentiableAt ℝ f x ∧ D x = {gradient f x})} := by
  -- variables `x, g, v`
  have hmem : DefSet S {z : (Fin p ⊕ Fin p) ⊕ Fin p → ℝ |
      WithLp.toLp 2 (z ∘ Sum.inr) ∈ D (WithLp.toLp 2 (z ∘ Sum.inl ∘ Sum.inl))} :=
    hD.defSet (DefMap.var _) (DefMap.var _)
  have heq : DefSet S {z : (Fin p ⊕ Fin p) ⊕ Fin p → ℝ |
      ‖(WithLp.toLp 2 (z ∘ Sum.inr - z ∘ Sum.inl ∘ Sum.inr) : 𝔼 p)‖ = 0} :=
    DefSet.eq_fun (defFun_norm ((DefMap.var _).sub (DefMap.var _))) (DefFun.const 0)
  have hgood := DefSet.exists_ ((defSet_hasGradientAt hf).inter
    (DefSet.forall_ ((hmem.imp heq).inter (heq.imp hmem))))
  refine isDefinableIn_iff.mpr (hgood.compl.of_eq ?_)
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, mem_inter_iff, not_iff_not, Sum.elim_comp_inl,
    Sum.elim_comp_inr, norm_eq_zero, WithLp.toLp_sub, sub_eq_zero]
  constructor
  · rintro ⟨g, hg, hD'⟩
    have hg' : HasGradientAt f (WithLp.toLp 2 g) (WithLp.toLp 2 x) := by
      simpa [Function.comp_def] using hg
    refine ⟨hg'.differentiableAt, ?_⟩
    rw [hg'.gradient]
    ext v
    have := hD' v.ofLp
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at this
    simp only [WithLp.toLp_ofLp, mem_singleton_iff] at this ⊢
    exact ⟨this.1, fun h ↦ this.2 (by rw [h])⟩
  · rintro ⟨hdiff, hDx⟩
    refine ⟨(gradient f (WithLp.toLp 2 x)).ofLp, ?_, fun v ↦ ?_⟩
    · simpa [Function.comp_def] using hdiff.hasGradientAt
    · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, hDx, mem_singleton_iff]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by rw [h]⟩

/-- **Definable conservative fields are gradients outside finitely many manifolds** (the manifold part of
arXiv:1909.10300v4, Corollary 6 (no label) and Corollary 7 (l:BP), for any definable conservative field).
If `f` and `D` are definable in an o-minimal structure and `D` is a conservative field for `f`, then the set
of points where `f` is not differentiable or `D x ≠ {∇f x}` is the disjoint union of finitely many nonempty
definable `C¹` submanifolds `M i`, each of o-minimal dimension `≤ p − 1` with all tangent spaces of
dimension `≤ p − 1`. In particular `f` is differentiable with `D x = {∇f x}` outside `⋃ i, M i`. -/
theorem IsConservativeFieldFor.exists_submanifolds_eq_gradient {f : (𝔼 p) → ℝ} {D : (𝔼 p) → Set (𝔼 p)}
    (hcons : IsConservativeFieldFor D f) (hf : IsDefinableFunIn S f) (hD : IsDefinableSetValued S D) :
    ∃ (N : ℕ) (M : Fin N → Set (𝔼 p)),
      (∀ i, IsSubmanifold 1 (M i) ∧ IsDefinableIn S (M i) ∧ (M i).Nonempty ∧
        dimE (M i) ≤ ((p - 1 : ℕ) : WithBot ℕ) ∧
        ∀ x ∈ M i, Module.finrank ℝ (tangentSpace (M i) x) ≤ p - 1) ∧
      Pairwise (Function.onFun Disjoint M) ∧
      ⋃ i, M i = {x | ¬ (DifferentiableAt ℝ f x ∧ D x = {gradient f x})} ∧
      ∀ x ∉ ⋃ i, M i, DifferentiableAt ℝ f x ∧ D x = {gradient f x} := by
  classical
  set B : Set (𝔼 p) := {x | ¬ (DifferentiableAt ℝ f x ∧ D x = {gradient f x})} with hB
  have hBdef : IsDefinableIn S B := isDefinableIn_not_eq_gradient hf hD
  have hBnull : volume B = 0 := ae_iff.1 hcons.ae_eq_gradient
  have hBdim : dimE B < p := (dimE_lt_ambient_iff_volume (D := S) hBdef).2 hBnull
  obtain ⟨N, C, d, hC, hdisj, hcov, hadapt, -, hdim⟩ :=
    exists_cellDecomposition (D := S) {B}
      (fun A hA ↦ by rw [Finset.mem_singleton.1 hA]; exact hBdef) (Fin.elim0 : Fin 0 → (𝔼 p) → ℝ)
      (fun j ↦ j.elim0)
  let s : Finset (Fin N) := Finset.univ.filter fun i ↦ C i ⊆ B
  let e := s.equivFin
  let M : Fin s.card → Set (𝔼 p) := fun j ↦ C (e.symm j)
  have hsub : ∀ j, M j ⊆ B := fun j ↦ (Finset.mem_filter.1 (e.symm j).2).2
  have hdle : ∀ j, d (e.symm j) ≤ p - 1 := by
    intro j
    have h1 : ((d (e.symm j) : ℕ) : WithBot ℕ) < p :=
      (hdim (e.symm j)).1 ▸ (dimE_mono (hsub j)).trans_lt hBdim
    have : d (e.symm j) < p := by exact_mod_cast h1
    omega
  have hunion : ⋃ j, M j = B := by
    refine Subset.antisymm (iUnion_subset hsub) fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ ⋃ i, C i)
    rcases hadapt i B (Finset.mem_singleton_self B) with h | h
    · exact mem_iUnion.2 ⟨e ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩⟩, by simpa [M] using hi⟩
    · exact absurd hx (disjoint_left.1 h hi)
  refine ⟨s.card, M, fun j ↦ ⟨(hC _).1, (hC _).2.1, (hC _).2.2, ?_, fun x hx ↦ ?_⟩, ?_, hunion, ?_⟩
  · rw [(hdim _).1]; exact_mod_cast hdle j
  · rw [(hdim _).2 x hx]; exact hdle j
  · intro j k hjk
    exact hdisj fun h ↦ hjk (e.symm.injective (Subtype.ext h))
  · intro x hx
    rw [hunion] at hx
    simpa [hB] using hx

/-! ### Corollary 6 -/

namespace Program

variable {q : ℕ} (P : Program p q)

/-- **Corollary 6** of arXiv:1909.10300v4, equation (Df=grad), forward mode: if all the elementary functions
`g_k` and their conservative fields `D_k` are definable, then the set of points where `f` is not
differentiable or the forward automatic differentiation field differs from `{∇f}` is the disjoint union of
finitely many nonempty definable `C¹` submanifolds of dimension `≤ p − 1`. -/
theorem exists_submanifolds_forwardField_eq_gradient {D : P.Fields}
    (hcons : ∀ k : Fin q, p ≤ (k : ℕ) → IsConservativeFieldFor (D k) (P.g k))
    (hg : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableFunIn S (P.g k))
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableSetValued S (D k)) :
    ∃ (N : ℕ) (M : Fin N → Set (𝔼 p)),
      (∀ i, IsSubmanifold 1 (M i) ∧ IsDefinableIn S (M i) ∧ (M i).Nonempty ∧
        dimE (M i) ≤ ((p - 1 : ℕ) : WithBot ℕ) ∧
        ∀ x ∈ M i, Module.finrank ℝ (tangentSpace (M i) x) ≤ p - 1) ∧
      Pairwise (Function.onFun Disjoint M) ∧
      ⋃ i, M i = {x | ¬ (DifferentiableAt ℝ P.eval x ∧ P.forwardField D x = {gradient P.eval x})} ∧
      ∀ x ∉ ⋃ i, M i, DifferentiableAt ℝ P.eval x ∧ P.forwardField D x = {gradient P.eval x} :=
  (P.isConservativeFieldFor_forwardField hcons).exists_submanifolds_eq_gradient
    (P.isDefinableFunIn_eval hg) (P.isDefinableSetValued_forwardField hg hD)

/-- **Corollary 6** of arXiv:1909.10300v4, equation (Df=grad), backward mode (Algorithm 2). -/
theorem exists_submanifolds_backwardField_eq_gradient {D : P.Fields}
    (hcons : ∀ k : Fin q, p ≤ (k : ℕ) → IsConservativeFieldFor (D k) (P.g k))
    (hg : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableFunIn S (P.g k))
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableSetValued S (D k)) :
    ∃ (N : ℕ) (M : Fin N → Set (𝔼 p)),
      (∀ i, IsSubmanifold 1 (M i) ∧ IsDefinableIn S (M i) ∧ (M i).Nonempty ∧
        dimE (M i) ≤ ((p - 1 : ℕ) : WithBot ℕ) ∧
        ∀ x ∈ M i, Module.finrank ℝ (tangentSpace (M i) x) ≤ p - 1) ∧
      Pairwise (Function.onFun Disjoint M) ∧
      ⋃ i, M i = {x | ¬ (DifferentiableAt ℝ P.eval x ∧ P.backwardField D x = {gradient P.eval x})} ∧
      ∀ x ∉ ⋃ i, M i, DifferentiableAt ℝ P.eval x ∧ P.backwardField D x = {gradient P.eval x} :=
  (P.isConservativeFieldFor_backwardField hcons).exists_submanifolds_eq_gradient
    (P.isDefinableFunIn_eval hg) (P.isDefinableSetValued_backwardField hg hD)

end Program

/-! ### Corollary 7 -/

namespace FFNet

variable (N : FFNet)

/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4, manifold claim: if the activations `σ_j`, the loss `ℓ` and
their conservative fields are definable, then `BP_{f_i} = {∇f_i}` (with `f_i` differentiable) outside a finite
disjoint union of nonempty definable `C¹` submanifolds of dimension `≤ d − 1` (`d` the number of weights),
and this union is exactly the set where the claim fails. -/
theorem exists_submanifolds_bpField_eq_gradient {x : EuclideanSpace ℝ (Fin (N.n 0))}
    {ℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ} {Dσ : ℕ → ℝ → Set ℝ}
    {Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}
    (hσc : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j)) (hℓc : IsConservativeFieldFor Dℓ ℓ)
    (hσ : ∀ j, DefFun₁ S (N.σ j)) (hℓ : IsDefinableFunIn S ℓ)
    (hDσ : ∀ j, DefSetValued₁ S (Dσ j)) (hDℓ : IsDefinableSetValued S Dℓ) :
    ∃ (K : ℕ) (M : Fin K → Set (𝔼 N.numParams)),
      (∀ i, IsSubmanifold 1 (M i) ∧ IsDefinableIn S (M i) ∧ (M i).Nonempty ∧
        dimE (M i) ≤ ((N.numParams - 1 : ℕ) : WithBot ℕ) ∧
        ∀ w ∈ M i, Module.finrank ℝ (tangentSpace (M i) w) ≤ N.numParams - 1) ∧
      Pairwise (Function.onFun Disjoint M) ∧
      ⋃ i, M i = {w | ¬ (DifferentiableAt ℝ (fun w ↦ ℓ (N.predictor w x)) w ∧
        N.bpField x ℓ Dσ Dℓ w = {gradient (fun w ↦ ℓ (N.predictor w x)) w})} ∧
      ∀ w ∉ ⋃ i, M i, DifferentiableAt ℝ (fun w ↦ ℓ (N.predictor w x)) w ∧
        N.bpField x ℓ Dσ Dℓ w = {gradient (fun w ↦ ℓ (N.predictor w x)) w} :=
  have h := isDefinable_bpField (N := N) (x := x) hσ hℓ hDσ hDℓ
  (isConservativeFieldFor_bpField hσc hℓc).exists_submanifolds_eq_gradient h.1 h.2

end FFNet

end SVaiterLib.Conservative
