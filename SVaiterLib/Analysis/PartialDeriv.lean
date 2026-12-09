import SVaiterLib.Analysis.LipschitzDeriv
import SVaiterLib.Probability.UniformAvg

/-!
# Partial gradients and Hessian blocks on a product `E × X` of inner product spaces

For `f : E × X → ℝ`, with `E`, `X` real inner product spaces (finite-dimensional where Riesz duality is used):

* `partialGrad₁ f z x ∈ E`, `partialGrad₂ f z x ∈ X`: the gradients `∇₁ f(z, x)`, `∇₂ f(z, x)` of
  `z ↦ f(z, x)` and `x ↦ f(z, x)` (Riesz representatives of `fderiv ℝ f (z, x) ∘ inl`, `∘ inr`);
* `partialHess₁₁ f z x : E →L E`: the derivative of `z ↦ ∇₁ f(z, x)`;
* `partialHess₁₂ f z x : X →L E`: the derivative of `x ↦ ∇₁ f(z, x)`, and
  `partialHess₂₁ f z x : E →L X`, its adjoint (`v ↦ ∇ₓ ⟪∇₁ f(z, x), v⟫`);
* `partialGrad₁Deriv f p : E × X →L E` and `partialHess₁₁Deriv f p : E × X →L (E →L E)`: the joint derivatives
  of `(z, x) ↦ ∇₁ f(z, x)` and `(z, x) ↦ ∇²₁₁ f(z, x)`.

The bounds they inherit from Lipschitz bounds on `iteratedFDeriv ℝ k f` (for the max norm of `E × X`), their
symmetry, their differentiability, and their commutation with finite uniform averages of functions
(`partialGrad₁_avg`, …, `partialHess₂₁_avg`) follow.

**Implementation.** Nested continuous-linear-map types over `E × X` (such as `E × X →L (E × X →L ℝ)`) make
instance synthesis fail in this toolchain when written directly. All such objects are therefore produced
by generic operators over an arbitrary normed space `V`, in `SVaiterLib.PartialDeriv.Internal`: `rieszL`
(inverse Riesz map), `pg ι` (partial gradient `ℓ ↦ ∇(ℓ ∘ ι)`), `ph ι κ` (Hessian block `A ↦ pg ι ∘ A ∘ κ`),
`hessP`, `gradD`, `hessD`. They are implementation details; use the `partial*` API.

Originally developed for the formalization of M. Dagréou et al., arXiv:2201.13409v4
(https://github.com/svaiter/dagreou2022bilevel).
-/

open scoped InnerProductSpace RealInnerProductSpace Topology
open Filter Set

namespace SVaiterLib

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Internal generic operators -/

namespace PartialDeriv.Internal

section Riesz

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']

/-- The inverse Riesz map `StrongDual ℝ E' → E'`, as an `ℝ`-linear continuous map. -/
def rieszL : StrongDual ℝ E' →L[ℝ] E' :=
  LinearMap.mkContinuous
    { toFun := fun ℓ => (InnerProductSpace.toDual ℝ E').symm ℓ
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    1 (fun ℓ => by simp)

/-- `rieszL` is the inverse of the Riesz isometry `InnerProductSpace.toDual`. -/
theorem rieszL_apply (ℓ : StrongDual ℝ E') : rieszL ℓ = (InnerProductSpace.toDual ℝ E').symm ℓ := rfl

/-- `⟪rieszL ℓ, w⟫ = ℓ w`. -/
theorem inner_rieszL (ℓ : StrongDual ℝ E') (w : E') : ⟪rieszL ℓ, w⟫ = ℓ w := by
  rw [rieszL_apply, InnerProductSpace.toDual_symm_apply]

/-- `rieszL` is norm-preserving. -/
theorem norm_rieszL (ℓ : StrongDual ℝ E') : ‖rieszL ℓ‖ = ‖ℓ‖ := by
  rw [rieszL_apply, LinearIsometryEquiv.norm_map]

omit [CompleteSpace E'] in
/-- A norm bound from inner-product bounds. -/
theorem norm_le_of_forall_inner_le' {y : E'} {C : ℝ} (hC : 0 ≤ C) (h : ∀ w, ⟪y, w⟫ ≤ C * ‖w‖) :
    ‖y‖ ≤ C := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hC
  have h1 := h y
  rw [real_inner_self_eq_norm_sq] at h1
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  nlinarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Partial gradient operator along `ι : E' →L V`: `ℓ ↦ ∇(ℓ ∘ ι) ∈ E'`. -/
def pg (ι : E' →L[ℝ] V) : (V →L[ℝ] ℝ) →L[ℝ] E' :=
  rieszL ∘L (ContinuousLinearMap.compL ℝ E' V ℝ).flip ι

/-- `pg ι ℓ` is the Riesz representative of `ℓ ∘ ι`. -/
theorem pg_apply (ι : E' →L[ℝ] V) (ℓ : V →L[ℝ] ℝ) :
    pg ι ℓ = (InnerProductSpace.toDual ℝ E').symm (ℓ.comp ι) := rfl

/-- `⟪pg ι ℓ, w⟫ = ℓ (ι w)`. -/
theorem inner_pg (ι : E' →L[ℝ] V) (ℓ : V →L[ℝ] ℝ) (w : E') : ⟪pg ι ℓ, w⟫ = ℓ (ι w) := by
  rw [pg_apply, InnerProductSpace.toDual_symm_apply]; rfl

/-- `‖pg ι ℓ‖ ≤ ‖ℓ‖` when `‖ι‖ ≤ 1`. -/
theorem norm_pg_apply_le {ι : E' →L[ℝ] V} (hι : ‖ι‖ ≤ 1) (ℓ : V →L[ℝ] ℝ) : ‖pg ι ℓ‖ ≤ ‖ℓ‖ := by
  rw [pg_apply, LinearIsometryEquiv.norm_map]
  calc ‖ℓ.comp ι‖ ≤ ‖ℓ‖ * ‖ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖ℓ‖ * 1 := by gcongr
    _ = ‖ℓ‖ := mul_one _

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Partial Hessian-block operator: `A ↦ pg ι ∘ A ∘ κ : F' →L E'`. -/
def ph (ι : E' →L[ℝ] V) (κ : F' →L[ℝ] V) : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (F' →L[ℝ] E') :=
  (ContinuousLinearMap.compL ℝ F' V E').flip κ ∘L ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) E' (pg ι)

/-- `ph ι κ A = pg ι ∘ A ∘ κ`. -/
theorem ph_apply (ι : E' →L[ℝ] V) (κ : F' →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) :
    ph ι κ A = ((pg ι).comp A).comp κ := rfl

/-- `ph ι κ A u = pg ι (A (κ u))`. -/
theorem ph_apply_apply (ι : E' →L[ℝ] V) (κ : F' →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) (u : F') :
    ph ι κ A u = pg ι (A (κ u)) := rfl

/-- `⟪ph ι κ A u, w⟫ = A (κ u) (ι w)`. -/
theorem inner_ph (ι : E' →L[ℝ] V) (κ : F' →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) (u : F') (w : E') :
    ⟪ph ι κ A u, w⟫ = A (κ u) (ι w) := by
  rw [ph_apply_apply, inner_pg]

/-- `‖ph ι κ A‖ ≤ ‖A‖` when `‖ι‖, ‖κ‖ ≤ 1`. -/
theorem norm_ph_apply_le {ι : E' →L[ℝ] V} {κ : F' →L[ℝ] V} (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1)
    (A : V →L[ℝ] V →L[ℝ] ℝ) : ‖ph ι κ A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u => ?_
  rw [ph_apply_apply]
  calc ‖pg ι (A (κ u))‖ ≤ ‖A (κ u)‖ := norm_pg_apply_le hι _
    _ ≤ ‖A‖ * ‖κ u‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (‖κ‖ * ‖u‖) := by gcongr; exact κ.le_opNorm u
    _ ≤ ‖A‖ * (1 * ‖u‖) := by gcongr
    _ = ‖A‖ * ‖u‖ := by ring

variable (ι : E' →L[ℝ] V) (κ : F' →L[ℝ] V) (f : V → ℝ)

/-- Partial Hessian block of `f` at `q`: `pg ι ∘ ∇²f(q) ∘ κ`. -/
def hessP (q : V) : F' →L[ℝ] E' := ph ι κ (fderiv ℝ (fderiv ℝ f) q)

/-- Derivative of the partial gradient `q ↦ pg ι (∇f(q))`: `pg ι ∘ ∇²f(q)`. -/
def gradD (q : V) : V →L[ℝ] E' := (pg ι).comp (fderiv ℝ (fderiv ℝ f) q)

/-- Derivative of the partial Hessian block `q ↦ hessP ι κ f q`: `ph ι κ ∘ ∇³f(q)`. -/
def hessD (q : V) : V →L[ℝ] (F' →L[ℝ] E') := (ph ι κ).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) q)

variable {ι κ f}

/-- `q ↦ pg ι (f'(q))` has derivative `gradD ι f q` where `f'` is differentiable. -/
theorem hasFDerivAt_pg_fderiv {q : V} (h : DifferentiableAt ℝ (fderiv ℝ f) q) :
    HasFDerivAt (fun q' => pg ι (fderiv ℝ f q')) (gradD ι f q) q :=
  (pg ι).hasFDerivAt.comp q h.hasFDerivAt

/-- `q ↦ hessP ι κ f q` has derivative `hessD ι κ f q` where `f''` is differentiable. -/
theorem hasFDerivAt_hessP {q : V} (h : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) q) :
    HasFDerivAt (fun q' => hessP ι κ f q') (hessD ι κ f q) q := by
  -- explicit instances: unification of nested continuous-linear-map instances fails otherwise
  have h1 := h.hasFDerivAt
  have h2 := @ContinuousLinearMap.hasFDerivAt ℝ _ (V →L[ℝ] V →L[ℝ] ℝ) _ _ _ (F' →L[ℝ] E') _ _ _ (ph ι κ)
    (fderiv ℝ (fderiv ℝ f) q)
  exact @HasFDerivAt.comp ℝ _ V _ _ (V →L[ℝ] V →L[ℝ] ℝ) _ _ (F' →L[ℝ] E') _ _ _ _ _
    (fderiv ℝ (fderiv ℝ f)) _ q (ph ι κ) _ h2 h1

/-- `gradD ι f q ∘ κ = hessP ι κ f q`. -/
theorem gradD_comp (q : V) : (gradD ι f q).comp κ = hessP ι κ f q := rfl

/-- `gradD ι f q v = pg ι (f''(q) v)`. -/
theorem gradD_apply (q v : V) : gradD ι f q v = pg ι (fderiv ℝ (fderiv ℝ f) q v) := rfl

/-- `hessP ι κ f q u = pg ι (f''(q) (κ u))`. -/
theorem hessP_apply (q : V) (u : F') : hessP ι κ f q u = pg ι (fderiv ℝ (fderiv ℝ f) q (κ u)) := rfl

/-- `⟪hessP ι κ f q u, w⟫ = f''(q) (κ u) (ι w)`. -/
theorem inner_hessP (q : V) (u : F') (w : E') :
    ⟪hessP ι κ f q u, w⟫ = fderiv ℝ (fderiv ℝ f) q (κ u) (ι w) :=
  inner_ph _ _ _ _ _

/-- `q ↦ pg ι (f'(q))` is `L`-Lipschitz when `f'` is and `‖ι‖ ≤ 1`. -/
theorem norm_pg_fderiv_sub_le (hι : ‖ι‖ ≤ 1) {L : NNReal} (hL : LipschitzWith L (fderiv ℝ f)) (p q : V) :
    ‖pg ι (fderiv ℝ f p) - pg ι (fderiv ℝ f q)‖ ≤ L * ‖p - q‖ := by
  rw [← map_sub]
  refine (norm_pg_apply_le hι _).trans ?_
  have := hL.dist_le_mul p q
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- `‖hessP ι κ f q‖ ≤ L` when `f'` is `L`-Lipschitz. -/
theorem norm_hessP_le (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) {L : NNReal} (hL : LipschitzWith L (fderiv ℝ f))
    (q : V) : ‖hessP ι κ f q‖ ≤ L :=
  (norm_ph_apply_le hι hκ _).trans (norm_fderiv_le_of_lipschitz ℝ hL)

/-- `hessP ι κ f` is `L`-Lipschitz when `f''` is. -/
theorem norm_hessP_sub_le (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) {L : NNReal}
    (hL : LipschitzWith L (fderiv ℝ (fderiv ℝ f))) (p q : V) :
    ‖hessP ι κ f p - hessP ι κ f q‖ ≤ L * ‖p - q‖ := by
  rw [hessP, hessP, ← map_sub]
  refine (norm_ph_apply_le hι hκ _).trans ?_
  have := hL.dist_le_mul p q
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- `‖gradD ι f q‖ ≤ L` when `f'` is `L`-Lipschitz. -/
theorem norm_gradD_le (hι : ‖ι‖ ≤ 1) {L : NNReal} (hL : LipschitzWith L (fderiv ℝ f)) (q : V) :
    ‖gradD ι f q‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ L.2 fun v => ?_
  rw [gradD_apply]
  calc ‖pg ι (fderiv ℝ (fderiv ℝ f) q v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) q v‖ := norm_pg_apply_le hι _
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * ‖v‖ := by gcongr; exact norm_fderiv_le_of_lipschitz ℝ hL

/-- `gradD ι f` is `L`-Lipschitz when `f''` is. -/
theorem norm_gradD_sub_le (hι : ‖ι‖ ≤ 1) {L : NNReal} (hL : LipschitzWith L (fderiv ℝ (fderiv ℝ f)))
    (p q : V) : ‖gradD ι f p - gradD ι f q‖ ≤ L * ‖p - q‖ := by
  have hpq : ‖fderiv ℝ (fderiv ℝ f) p - fderiv ℝ (fderiv ℝ f) q‖ ≤ L * ‖p - q‖ := by
    have := hL.dist_le_mul p q
    rwa [dist_eq_norm, dist_eq_norm] at this
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [sub_apply, gradD_apply, gradD_apply, ← map_sub]
  calc ‖pg ι ((fderiv ℝ (fderiv ℝ f) p) v - (fderiv ℝ (fderiv ℝ f) q) v)‖
      ≤ ‖(fderiv ℝ (fderiv ℝ f) p) v - (fderiv ℝ (fderiv ℝ f) q) v‖ := norm_pg_apply_le hι _
    _ = ‖(fderiv ℝ (fderiv ℝ f) p - fderiv ℝ (fderiv ℝ f) q) v‖ := by rw [sub_apply]
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) p - fderiv ℝ (fderiv ℝ f) q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * ‖p - q‖ * ‖v‖ := by gcongr

/-- The coefficients of `hessD ι κ f q` are those of the third derivative `∇³f(q)`. -/
theorem inner_hessD (q v : V) (u : F') (w : E') :
    ⟪hessD ι κ f q v u, w⟫ = iteratedFDeriv ℝ 3 f q ![v, κ u, ι w] := by
  rw [hessD, ContinuousLinearMap.comp_apply, inner_ph, fderiv_fderiv_fderiv_apply_eq]

omit [CompleteSpace E'] in
/-- A map `T : V →L (F' →L E')` whose coefficients are those of a trilinear form `M` is bounded by `‖M‖`. -/
theorem norm_le_of_inner_eq_three (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) (T : V →L[ℝ] (F' →L[ℝ] E'))
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ)
    (hT : ∀ v u w, ⟪T v u, w⟫ = M ![v, κ u, ι w]) : ‖T‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine norm_le_of_forall_inner_le' (by positivity) fun w => ?_
  rw [hT]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_apply_three_le _ _ _ _).trans ?_
  have h1 : ‖κ u‖ ≤ ‖u‖ := (κ.le_opNorm u).trans (by nlinarith [norm_nonneg u])
  have h2 : ‖ι w‖ ≤ ‖w‖ := (ι.le_opNorm w).trans (by nlinarith [norm_nonneg w])
  calc ‖M‖ * (‖v‖ * ‖κ u‖ * ‖ι w‖) ≤ ‖M‖ * (‖v‖ * ‖u‖ * ‖w‖) := by gcongr
    _ = ‖M‖ * ‖v‖ * ‖u‖ * ‖w‖ := by ring

/-- `‖hessD ι κ f q‖ ≤ L` when `iteratedFDeriv ℝ 2 f` is `L`-Lipschitz. -/
theorem norm_hessD_le (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) {L : NNReal}
    (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f)) (q : V) : ‖hessD ι κ f q‖ ≤ L := by
  refine (norm_le_of_inner_eq_three hι hκ _ (iteratedFDeriv ℝ 3 f q)
    fun v u w => inner_hessD q v u w).trans ?_
  rw [← norm_fderiv_iteratedFDeriv]
  exact norm_fderiv_le_of_lipschitz ℝ hL

/-- `hessD ι κ f` is `L`-Lipschitz when `iteratedFDeriv ℝ 3 f` is. -/
theorem norm_hessD_sub_le (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) {L : NNReal}
    (hL : LipschitzWith L (iteratedFDeriv ℝ 3 f)) (p q : V) :
    ‖hessD ι κ f p - hessD ι κ f q‖ ≤ L * ‖p - q‖ := by
  refine (norm_le_of_inner_eq_three hι hκ _ (iteratedFDeriv ℝ 3 f p - iteratedFDeriv ℝ 3 f q)
    fun v u w => ?_).trans ?_
  · rw [sub_apply, sub_apply, inner_sub_left, inner_hessD,
      inner_hessD, sub_apply]
  have := hL.dist_le_mul p q
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- `hasFDerivAt_pg_fderiv` for `f` of class `C²`. -/
theorem hasFDerivAt_pg_of_contDiff_two (h : ContDiff ℝ 2 f) (q : V) :
    HasFDerivAt (fun q' => pg ι (fderiv ℝ f q')) (gradD ι f q) q :=
  hasFDerivAt_pg_fderiv (differentiable_fderiv_of_contDiff_two h q)

/-- `hasFDerivAt_hessP` for `f` of class `C³`. -/
theorem hasFDerivAt_hessP_of_contDiff_three (h : ContDiff ℝ 3 f) (q : V) :
    HasFDerivAt (fun q' => hessP ι κ f q') (hessD ι κ f q) q :=
  hasFDerivAt_hessP (differentiable_fderiv_fderiv_of_contDiff_three h q)

/-- The diagonal block `hessP ι ι f q` of a `C²` function is self-adjoint. -/
theorem inner_hessP_comm (h : ContDiff ℝ 2 f) (q : V) (u w : E') :
    ⟪hessP ι ι f q u, w⟫ = ⟪u, hessP ι ι f q w⟫ := by
  rw [inner_hessP, real_inner_comm, inner_hessP]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- `norm_pg_fderiv_sub_le` from a Lipschitz `iteratedFDeriv ℝ 1 f`. -/
theorem norm_pg_fderiv_sub_le' (hι : ‖ι‖ ≤ 1) {L : NNReal} (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f))
    (p q : V) : ‖pg ι (fderiv ℝ f p) - pg ι (fderiv ℝ f q)‖ ≤ L * ‖p - q‖ :=
  norm_pg_fderiv_sub_le hι (lipschitzWith_fderiv_of_iteratedFDeriv_one hL) p q

/-- `norm_hessP_le` from a Lipschitz `iteratedFDeriv ℝ 1 f`. -/
theorem norm_hessP_le' (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) {L : NNReal}
    (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (q : V) : ‖hessP ι κ f q‖ ≤ L :=
  norm_hessP_le hι hκ (lipschitzWith_fderiv_of_iteratedFDeriv_one hL) q

/-- `norm_hessP_sub_le` from a Lipschitz `iteratedFDeriv ℝ 2 f`. -/
theorem norm_hessP_sub_le' (hι : ‖ι‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) {L : NNReal}
    (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f)) (p q : V) :
    ‖hessP ι κ f p - hessP ι κ f q‖ ≤ L * ‖p - q‖ :=
  norm_hessP_sub_le hι hκ (lipschitzWith_fderiv_fderiv_of_iteratedFDeriv_two hL) p q

/-- `norm_gradD_le` from a Lipschitz `iteratedFDeriv ℝ 1 f`. -/
theorem norm_gradD_le' (hι : ‖ι‖ ≤ 1) {L : NNReal} (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (q : V) :
    ‖gradD ι f q‖ ≤ L :=
  norm_gradD_le hι (lipschitzWith_fderiv_of_iteratedFDeriv_one hL) q

/-- `norm_gradD_sub_le` from a Lipschitz `iteratedFDeriv ℝ 2 f`. -/
theorem norm_gradD_sub_le' (hι : ‖ι‖ ≤ 1) {L : NNReal} (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f))
    (p q : V) : ‖gradD ι f p - gradD ι f q‖ ≤ L * ‖p - q‖ :=
  norm_gradD_sub_le hι (lipschitzWith_fderiv_fderiv_of_iteratedFDeriv_two hL) p q

end Riesz

end PartialDeriv.Internal

open PartialDeriv.Internal

/-! ## Partial derivatives on `E × X` -/

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- `∇₁ f(z, x) ∈ E`: the gradient of `z ↦ f(z, x)`, i.e. the Riesz representative of
`fderiv ℝ f (z, x) ∘ inl`. -/
def partialGrad₁ (f : E × X → ℝ) (z : E) (x : X) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ f (z, x)).comp (ContinuousLinearMap.inl ℝ E X))

/-- `∇₂ f(z, x) ∈ X`: the gradient of `x ↦ f(z, x)`. -/
def partialGrad₂ (f : E × X → ℝ) (z : E) (x : X) : X :=
  (InnerProductSpace.toDual ℝ X).symm ((fderiv ℝ f (z, x)).comp (ContinuousLinearMap.inr ℝ E X))

/-- `∇²₁₁ f(z, x) : E →L E`: the Hessian block in the first variable, the derivative of `z ↦ ∇₁ f(z, x)`. -/
def partialHess₁₁ (f : E × X → ℝ) (z : E) (x : X) : E →L[ℝ] E :=
  fderiv ℝ (fun z' => partialGrad₁ f z' x) z

/-- `∇²₁₂ f(z, x) : X →L E`: the cross Hessian block, the derivative of `x ↦ ∇₁ f(z, x)`. -/
def partialHess₁₂ (f : E × X → ℝ) (z : E) (x : X) : X →L[ℝ] E :=
  fderiv ℝ (fun x' => partialGrad₁ f z x') x

/-- `∇²₂₁ f(z, x) : E →L X`: the cross Hessian block `v ↦ ∇ₓ ⟪∇₁ f(z, x), v⟫`, the adjoint of the derivative of
`x ↦ ∇₁ f(z, x)` (`= (∇²₁₂ f(z, x))*`, see `partialHess₂₁_eq_adjoint`). -/
def partialHess₂₁ (f : E × X → ℝ) (z : E) (x : X) : E →L[ℝ] X :=
  ContinuousLinearMap.adjoint (fderiv ℝ (fun x' => partialGrad₁ f z x') x)

/-- The joint derivative of `(z, x) ↦ ∇₁ f(z, x)` at `p` (for a `C²` function, see
`hasFDerivAt_partialGrad₁`): `(a, b) ↦ ∇²₁₁ f(p) a + ∇²₁₂ f(p) b`. -/
def partialGrad₁Deriv (f : E × X → ℝ) (p : E × X) : E × X →L[ℝ] E :=
  gradD (ContinuousLinearMap.inl ℝ E X) f p

/-- The joint derivative of `(z, x) ↦ ∇²₁₁ f(z, x)` at `p` (for a `C³` function, see
`hasFDerivAt_partialHess₁₁`). -/
def partialHess₁₁Deriv (f : E × X → ℝ) (p : E × X) : E × X →L[ℝ] (E →L[ℝ] E) :=
  hessD (ContinuousLinearMap.inl ℝ E X) (ContinuousLinearMap.inl ℝ E X) f p

section Formulas

variable (f : E × X → ℝ)

/-- `∇₁ f` through the internal operator `pg inl` (definitional). -/
theorem partialGrad₁_eq (z : E) (x : X) :
    partialGrad₁ f z x = pg (ContinuousLinearMap.inl ℝ E X) (fderiv ℝ f (z, x)) := rfl

/-- `∇₂ f` through the internal operator `pg inr` (definitional). -/
theorem partialGrad₂_eq (z : E) (x : X) :
    partialGrad₂ f z x = pg (ContinuousLinearMap.inr ℝ E X) (fderiv ℝ f (z, x)) := rfl

/-- `⟪∇₁ f(z, x), w⟫ = f'(z, x)(w, 0)`. -/
theorem inner_partialGrad₁ (z : E) (x : X) (w : E) : ⟪partialGrad₁ f z x, w⟫ = fderiv ℝ f (z, x) (w, 0) := by
  rw [partialGrad₁_eq, inner_pg]; rfl

/-- `⟪∇₂ f(z, x), w⟫ = f'(z, x)(0, w)`. -/
theorem inner_partialGrad₂ (z : E) (x : X) (w : X) : ⟪partialGrad₂ f z x, w⟫ = fderiv ℝ f (z, x) (0, w) := by
  rw [partialGrad₂_eq, inner_pg]; rfl

/-- `f'(z, x)(a, b) = ⟪∇₁ f, a⟫ + ⟪∇₂ f, b⟫`. -/
theorem fderiv_apply_eq_inner_partialGrad (z : E) (x : X) (a : E) (b : X) :
    fderiv ℝ f (z, x) (a, b) = ⟪partialGrad₁ f z x, a⟫ + ⟪partialGrad₂ f z x, b⟫ := by
  rw [inner_partialGrad₁, inner_partialGrad₂, ← map_add]
  simp

/-- `∇²₂₁ f = (∇²₁₂ f)*` (definitional). -/
theorem partialHess₂₁_eq_adjoint (z : E) (x : X) :
    partialHess₂₁ f z x = ContinuousLinearMap.adjoint (partialHess₁₂ f z x) := rfl

variable {f}

/-- The joint derivative of `(z, x) ↦ ∇₁ f(z, x)`, for `f` of class `C²`. -/
theorem hasFDerivAt_partialGrad₁ (hf : ContDiff ℝ 2 f) (p : E × X) :
    HasFDerivAt (fun q : E × X => partialGrad₁ f q.1 q.2) (partialGrad₁Deriv f p) p :=
  hasFDerivAt_pg_of_contDiff_two (ι := ContinuousLinearMap.inl ℝ E X) hf p

/-- Implementation lemma: the derivative of `z ↦ ∇₁ f(z, x)` as an internal `hessP` block. -/
theorem hasFDerivAt_partialGrad₁_left_hessP (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    HasFDerivAt (fun z' => partialGrad₁ f z' x)
      (hessP (ContinuousLinearMap.inl ℝ E X) (ContinuousLinearMap.inl ℝ E X) f (z, x)) z := by
  have h := (hasFDerivAt_partialGrad₁ hf (z, x)).comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z x)
  exact h

/-- Implementation lemma: the derivative of `x ↦ ∇₁ f(z, x)` as an internal `hessP` block. -/
theorem hasFDerivAt_partialGrad₁_right_hessP (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    HasFDerivAt (fun x' => partialGrad₁ f z x')
      (hessP (ContinuousLinearMap.inl ℝ E X) (ContinuousLinearMap.inr ℝ E X) f (z, x)) x := by
  have h := (hasFDerivAt_partialGrad₁ hf (z, x)).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) z x)
  exact h

/-- Implementation lemma: `∇²₁₁ f` as an internal `hessP` block (for `f` of class `C²`). -/
theorem partialHess₁₁_eq (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    partialHess₁₁ f z x = hessP (ContinuousLinearMap.inl ℝ E X) (ContinuousLinearMap.inl ℝ E X) f (z, x) :=
  (hasFDerivAt_partialGrad₁_left_hessP hf z x).fderiv

/-- Implementation lemma: `∇²₁₂ f` as an internal `hessP` block (for `f` of class `C²`). -/
theorem partialHess₁₂_eq (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    partialHess₁₂ f z x = hessP (ContinuousLinearMap.inl ℝ E X) (ContinuousLinearMap.inr ℝ E X) f (z, x) :=
  (hasFDerivAt_partialGrad₁_right_hessP hf z x).fderiv

/-- `z ↦ ∇₁ f(z, x)` has derivative `∇²₁₁ f(z, x)`, for `f` of class `C²`. -/
theorem hasFDerivAt_partialGrad₁_left (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    HasFDerivAt (fun z' => partialGrad₁ f z' x) (partialHess₁₁ f z x) z := by
  rw [partialHess₁₁_eq hf]; exact hasFDerivAt_partialGrad₁_left_hessP hf z x

/-- `x ↦ ∇₁ f(z, x)` has derivative `∇²₁₂ f(z, x)`, for `f` of class `C²`. -/
theorem hasFDerivAt_partialGrad₁_right (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    HasFDerivAt (fun x' => partialGrad₁ f z x') (partialHess₁₂ f z x) x := by
  rw [partialHess₁₂_eq hf]; exact hasFDerivAt_partialGrad₁_right_hessP hf z x

/-- `∇_{(z,x)} ∇₁ f(p) (a, b) = ∇²₁₁ f(p) a + ∇²₁₂ f(p) b`. -/
theorem partialGrad₁Deriv_apply_prod (hf : ContDiff ℝ 2 f) (p : E × X) (a : E) (b : X) :
    partialGrad₁Deriv f p (a, b) = partialHess₁₁ f p.1 p.2 a + partialHess₁₂ f p.1 p.2 b := by
  rw [partialHess₁₁_eq hf, partialHess₁₂_eq hf, partialGrad₁Deriv, ← gradD_comp, ← gradD_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  simp

/-- The partial derivative in `z`: `d/dz f(z, x) = ⟪∇₁ f(z, x), ·⟫`. -/
theorem hasFDerivAt_partial_left (hf : Differentiable ℝ f) (z : E) (x : X) :
    HasFDerivAt (fun z' => f (z', x)) (InnerProductSpace.toDual ℝ E (partialGrad₁ f z x)) z := by
  have h := (hf (z, x)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z x)
  have e : InnerProductSpace.toDual ℝ E (partialGrad₁ f z x)
      = (fderiv ℝ f (z, x)).comp (ContinuousLinearMap.inl ℝ E X) := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, inner_partialGrad₁]
    rfl
  rw [e]
  exact h

/-- The partial derivative in `x`: `d/dx f(z, x) = ⟪∇₂ f(z, x), ·⟫`. -/
theorem hasFDerivAt_partial_right (hf : Differentiable ℝ f) (z : E) (x : X) :
    HasFDerivAt (fun x' => f (z, x')) (InnerProductSpace.toDual ℝ X (partialGrad₂ f z x)) x := by
  have h := (hf (z, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) z x)
  have e : InnerProductSpace.toDual ℝ X (partialGrad₂ f z x)
      = (fderiv ℝ f (z, x)).comp (ContinuousLinearMap.inr ℝ E X) := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, inner_partialGrad₂]
    rfl
  rw [e]
  exact h

/-- The joint derivative of `(z, x) ↦ ∇²₁₁ f(z, x)`, for `f` of class `C³`. -/
theorem hasFDerivAt_partialHess₁₁ (hf : ContDiff ℝ 3 f) (p : E × X) :
    HasFDerivAt (fun q : E × X => partialHess₁₁ f q.1 q.2) (partialHess₁₁Deriv f p) p := by
  have h := hasFDerivAt_hessP_of_contDiff_three (ι := ContinuousLinearMap.inl ℝ E X)
    (κ := ContinuousLinearMap.inl ℝ E X) hf p
  have e : (fun q : E × X => partialHess₁₁ f q.1 q.2) = fun q =>
      hessP (ContinuousLinearMap.inl ℝ E X) (ContinuousLinearMap.inl ℝ E X) f (q.1, q.2) := by
    funext q; exact partialHess₁₁_eq (hf.of_le (by norm_num)) _ _
  rw [e]
  exact h

end Formulas

/-! ## Bounds from Lipschitz derivatives -/

section Bounds

variable {f : E × X → ℝ} {L : NNReal}

/-- `(z, x) ↦ ∇₁ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 1 f` is. -/
theorem norm_partialGrad₁_sub_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z z' : E) (x x' : X) :
    ‖partialGrad₁ f z x - partialGrad₁ f z' x'‖ ≤ L * ‖(z, x) - (z', x')‖ :=
  norm_pg_fderiv_sub_le' (ContinuousLinearMap.norm_inl_le_one ℝ E X) hL (z, x) (z', x')

/-- `(z, x) ↦ ∇₂ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 1 f` is. -/
theorem norm_partialGrad₂_sub_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z z' : E) (x x' : X) :
    ‖partialGrad₂ f z x - partialGrad₂ f z' x'‖ ≤ L * ‖(z, x) - (z', x')‖ :=
  norm_pg_fderiv_sub_le' (ContinuousLinearMap.norm_inr_le_one ℝ E X) hL (z, x) (z', x')

/-- `z ↦ ∇₁ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 1 f` is. -/
theorem norm_partialGrad₁_sub_left_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z z' : E) (x : X) :
    ‖partialGrad₁ f z x - partialGrad₁ f z' x‖ ≤ L * ‖z - z'‖ := by
  refine (norm_partialGrad₁_sub_le hL z z' x x).trans (le_of_eq ?_)
  simp [Prod.norm_def]

/-- `x ↦ ∇₁ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 1 f` is. -/
theorem norm_partialGrad₁_sub_right_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z : E) (x x' : X) :
    ‖partialGrad₁ f z x - partialGrad₁ f z x'‖ ≤ L * ‖x - x'‖ := by
  refine (norm_partialGrad₁_sub_le hL z z x x').trans (le_of_eq ?_)
  simp [Prod.norm_def]

/-- `z ↦ ∇₂ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 1 f` is. -/
theorem norm_partialGrad₂_sub_left_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z z' : E) (x : X) :
    ‖partialGrad₂ f z x - partialGrad₂ f z' x‖ ≤ L * ‖z - z'‖ := by
  refine (norm_partialGrad₂_sub_le hL z z' x x).trans (le_of_eq ?_)
  simp [Prod.norm_def]

/-- `x ↦ ∇₂ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 1 f` is. -/
theorem norm_partialGrad₂_sub_right_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z : E) (x x' : X) :
    ‖partialGrad₂ f z x - partialGrad₂ f z x'‖ ≤ L * ‖x - x'‖ := by
  refine (norm_partialGrad₂_sub_le hL z z x x').trans (le_of_eq ?_)
  simp [Prod.norm_def]

/-- `‖∇₁ f(z, x) - ∇₁ f(z', x')‖ ≤ ‖f'(z, x) - f'(z', x')‖`. -/
theorem norm_partialGrad₁_sub_le_norm_fderiv_sub (f : E × X → ℝ) (z z' : E) (x x' : X) :
    ‖partialGrad₁ f z x - partialGrad₁ f z' x'‖ ≤ ‖fderiv ℝ f (z, x) - fderiv ℝ f (z', x')‖ := by
  unfold partialGrad₁
  rw [← map_sub, LinearIsometryEquiv.norm_map, ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one _ _ _))

/-- `‖∇₂ f(z, x) - ∇₂ f(z', x')‖ ≤ ‖f'(z, x) - f'(z', x')‖`. -/
theorem norm_partialGrad₂_sub_le_norm_fderiv_sub (f : E × X → ℝ) (z z' : E) (x x' : X) :
    ‖partialGrad₂ f z x - partialGrad₂ f z' x'‖ ≤ ‖fderiv ℝ f (z, x) - fderiv ℝ f (z', x')‖ := by
  unfold partialGrad₂
  rw [← map_sub, LinearIsometryEquiv.norm_map, ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _))

/-- Same as `norm_partialGrad₁_sub_le`, from an `L`-Lipschitz `fderiv ℝ f`. -/
theorem norm_partialGrad₁_sub_le_of_lipschitz_fderiv (hf : LipschitzWith L (fderiv ℝ f))
    (z z' : E) (x x' : X) : ‖partialGrad₁ f z x - partialGrad₁ f z' x'‖ ≤ L * ‖(z, x) - (z', x')‖ :=
  (norm_partialGrad₁_sub_le_norm_fderiv_sub f z z' x x').trans (hf.norm_sub_le _ _)

/-- Same as `norm_partialGrad₂_sub_le`, from an `L`-Lipschitz `fderiv ℝ f`. -/
theorem norm_partialGrad₂_sub_le_of_lipschitz_fderiv (hf : LipschitzWith L (fderiv ℝ f))
    (z z' : E) (x x' : X) : ‖partialGrad₂ f z x - partialGrad₂ f z' x'‖ ≤ L * ‖(z, x) - (z', x')‖ :=
  (norm_partialGrad₂_sub_le_norm_fderiv_sub f z z' x x').trans (hf.norm_sub_le _ _)

/-- An `L`-Lipschitz `fderiv ℝ f` bounds `∇²₁₁ f` by `L` (no differentiability of `∇₁ f` needed: `fderiv` is
`0` where it does not exist). -/
theorem norm_partialHess₁₁_le_of_lipschitz_fderiv (hf : LipschitzWith L (fderiv ℝ f)) (z : E) (x : X) :
    ‖partialHess₁₁ f z x‖ ≤ L := by
  unfold partialHess₁₁
  refine norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_partialGrad₁_sub_le_of_lipschitz_fderiv hf z₁ z₂ x x).trans (le_of_eq ?_)
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

/-- An `L`-Lipschitz `fderiv ℝ f` bounds `∇²₁₂ f` by `L`. -/
theorem norm_partialHess₁₂_le_of_lipschitz_fderiv (hf : LipschitzWith L (fderiv ℝ f)) (z : E) (x : X) :
    ‖partialHess₁₂ f z x‖ ≤ L := by
  unfold partialHess₁₂
  refine norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_partialGrad₁_sub_le_of_lipschitz_fderiv hf z z x₁ x₂).trans (le_of_eq ?_)
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

/-- An `L`-Lipschitz `fderiv ℝ f` bounds `∇²₂₁ f` by `L`. -/
theorem norm_partialHess₂₁_le_of_lipschitz_fderiv (hf : LipschitzWith L (fderiv ℝ f)) (z : E) (x : X) :
    ‖partialHess₂₁ f z x‖ ≤ L := by
  rw [partialHess₂₁_eq_adjoint, LinearIsometryEquiv.norm_map]
  exact norm_partialHess₁₂_le_of_lipschitz_fderiv hf z x

/-- An `L`-Lipschitz `iteratedFDeriv ℝ 1 f` bounds `∇²₁₁ f` by `L`. -/
theorem norm_partialHess₁₁_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z : E) (x : X) :
    ‖partialHess₁₁ f z x‖ ≤ L :=
  norm_partialHess₁₁_le_of_lipschitz_fderiv (lipschitzWith_fderiv_of_iteratedFDeriv_one hL) z x

/-- An `L`-Lipschitz `iteratedFDeriv ℝ 1 f` bounds `∇²₁₂ f` by `L`. -/
theorem norm_partialHess₁₂_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z : E) (x : X) :
    ‖partialHess₁₂ f z x‖ ≤ L :=
  norm_partialHess₁₂_le_of_lipschitz_fderiv (lipschitzWith_fderiv_of_iteratedFDeriv_one hL) z x

/-- An `L`-Lipschitz `iteratedFDeriv ℝ 1 f` bounds `∇²₂₁ f` by `L`. -/
theorem norm_partialHess₂₁_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (z : E) (x : X) :
    ‖partialHess₂₁ f z x‖ ≤ L :=
  norm_partialHess₂₁_le_of_lipschitz_fderiv (lipschitzWith_fderiv_of_iteratedFDeriv_one hL) z x

variable (hf : ContDiff ℝ 2 f)
include hf

/-- `(z, x) ↦ ∇²₁₁ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 2 f` is (`f` of class `C²`). -/
theorem norm_partialHess₁₁_sub_le (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f)) (z z' : E) (x x' : X) :
    ‖partialHess₁₁ f z x - partialHess₁₁ f z' x'‖ ≤ L * ‖(z, x) - (z', x')‖ := by
  rw [partialHess₁₁_eq hf, partialHess₁₁_eq hf]
  exact norm_hessP_sub_le' (ContinuousLinearMap.norm_inl_le_one ℝ E X)
    (ContinuousLinearMap.norm_inl_le_one ℝ E X) hL (z, x) (z', x')

/-- `(z, x) ↦ ∇²₁₂ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 2 f` is (`f` of class `C²`). -/
theorem norm_partialHess₁₂_sub_le (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f)) (z z' : E) (x x' : X) :
    ‖partialHess₁₂ f z x - partialHess₁₂ f z' x'‖ ≤ L * ‖(z, x) - (z', x')‖ := by
  rw [partialHess₁₂_eq hf, partialHess₁₂_eq hf]
  exact norm_hessP_sub_le' (ContinuousLinearMap.norm_inl_le_one ℝ E X)
    (ContinuousLinearMap.norm_inr_le_one ℝ E X) hL (z, x) (z', x')

/-- `(z, x) ↦ ∇²₂₁ f(z, x)` is `L`-Lipschitz when `iteratedFDeriv ℝ 2 f` is (`f` of class `C²`). -/
theorem norm_partialHess₂₁_sub_le (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f)) (z z' : E) (x x' : X) :
    ‖partialHess₂₁ f z x - partialHess₂₁ f z' x'‖ ≤ L * ‖(z, x) - (z', x')‖ := by
  rw [partialHess₂₁_eq_adjoint, partialHess₂₁_eq_adjoint, ← map_sub, LinearIsometryEquiv.norm_map]
  exact norm_partialHess₁₂_sub_le hf hL z z' x x'

/-- `∇²₁₁ f(z, x)` is self-adjoint. -/
theorem partialHess₁₁_symm (z : E) (x : X) (u w : E) :
    ⟪partialHess₁₁ f z x u, w⟫ = ⟪u, partialHess₁₁ f z x w⟫ := by
  rw [partialHess₁₁_eq hf]; exact inner_hessP_comm hf _ u w

omit hf in
/-- `‖∇_{(z,x)} ∇₁ f‖ ≤ L` when `iteratedFDeriv ℝ 1 f` is `L`-Lipschitz. -/
theorem norm_partialGrad₁Deriv_le (hL : LipschitzWith L (iteratedFDeriv ℝ 1 f)) (p : E × X) :
    ‖partialGrad₁Deriv f p‖ ≤ L :=
  norm_gradD_le' (ContinuousLinearMap.norm_inl_le_one ℝ E X) hL p

omit hf in
/-- `∇_{(z,x)} ∇₁ f` is `L`-Lipschitz when `iteratedFDeriv ℝ 2 f` is. -/
theorem norm_partialGrad₁Deriv_sub_le (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f)) (p q : E × X) :
    ‖partialGrad₁Deriv f p - partialGrad₁Deriv f q‖ ≤ L * ‖p - q‖ :=
  norm_gradD_sub_le' (ContinuousLinearMap.norm_inl_le_one ℝ E X) hL p q

omit hf in
/-- `‖∇_{(z,x)} ∇²₁₁ f‖ ≤ L` when `iteratedFDeriv ℝ 2 f` is `L`-Lipschitz. -/
theorem norm_partialHess₁₁Deriv_le (hL : LipschitzWith L (iteratedFDeriv ℝ 2 f)) (p : E × X) :
    ‖partialHess₁₁Deriv f p‖ ≤ L :=
  norm_hessD_le (ContinuousLinearMap.norm_inl_le_one ℝ E X) (ContinuousLinearMap.norm_inl_le_one ℝ E X) hL p

omit hf in
/-- `∇_{(z,x)} ∇²₁₁ f` is `L`-Lipschitz when `iteratedFDeriv ℝ 3 f` is. -/
theorem norm_partialHess₁₁Deriv_sub_le (hL : LipschitzWith L (iteratedFDeriv ℝ 3 f)) (p q : E × X) :
    ‖partialHess₁₁Deriv f p - partialHess₁₁Deriv f q‖ ≤ L * ‖p - q‖ :=
  norm_hessD_sub_le (ContinuousLinearMap.norm_inl_le_one ℝ E X)
    (ContinuousLinearMap.norm_inl_le_one ℝ E X) hL p q

end Bounds

/-! ## Differentiability of `∇₁ f` -/

section Differentiability

variable {f : E × X → ℝ}

/-- For `f` of class `C²`, `(z, x) ↦ ∇₁ f(z, x)` is differentiable. -/
theorem differentiable_partialGrad₁ (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fun p : E × X => partialGrad₁ f p.1 p.2) :=
  fun p => (hasFDerivAt_partialGrad₁ hf p).differentiableAt

/-- For `f` of class `C²`, `z ↦ ∇₁ f(z, x)` is differentiable at `z`. -/
theorem differentiableAt_partialGrad₁_left (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    DifferentiableAt ℝ (fun z' => partialGrad₁ f z' x) z :=
  (hasFDerivAt_partialGrad₁_left hf z x).differentiableAt

/-- For `f` of class `C²`, `x ↦ ∇₁ f(z, x)` is differentiable at `x`. -/
theorem differentiableAt_partialGrad₁_right (hf : ContDiff ℝ 2 f) (z : E) (x : X) :
    DifferentiableAt ℝ (fun x' => partialGrad₁ f z x') x :=
  (hasFDerivAt_partialGrad₁_right hf z x).differentiableAt

/-- For `f` of class `C²`, `z ↦ ∇₁ f(z, x)` is differentiable. -/
theorem differentiable_partialGrad₁_left (hf : ContDiff ℝ 2 f) (x : X) :
    Differentiable ℝ (fun z => partialGrad₁ f z x) :=
  fun z => differentiableAt_partialGrad₁_left hf z x

/-- For `f` of class `C²`, `x ↦ ∇₁ f(z, x)` is differentiable. -/
theorem differentiable_partialGrad₁_right (hf : ContDiff ℝ 2 f) (z : E) :
    Differentiable ℝ (fun x => partialGrad₁ f z x) :=
  fun x => differentiableAt_partialGrad₁_right hf z x

end Differentiability

/-! ## Finite averages of functions -/

section Avg

open SVaiterLib.Probability

variable {ι : Type*} [Fintype ι]

/-- `∇₁` commutes with finite uniform averages of functions differentiable at the point. -/
theorem partialGrad₁_avg {f : ι → E × X → ℝ} {z : E} {x : X} (h : ∀ i, DifferentiableAt ℝ (f i) (z, x)) :
    partialGrad₁ (fun p => avg (fun i => f i p)) z x = avg (fun i => partialGrad₁ (f i) z x) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_partialGrad₁, fderiv_avg h, avg_apply, inner_avg_left]
  simp only [inner_partialGrad₁]

/-- `∇₂` commutes with finite uniform averages of functions differentiable at the point. -/
theorem partialGrad₂_avg {f : ι → E × X → ℝ} {z : E} {x : X} (h : ∀ i, DifferentiableAt ℝ (f i) (z, x)) :
    partialGrad₂ (fun p => avg (fun i => f i p)) z x = avg (fun i => partialGrad₂ (f i) z x) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_partialGrad₂, fderiv_avg h, avg_apply, inner_avg_left]
  simp only [inner_partialGrad₂]

/-- `∇²₁₁` commutes with finite uniform averages of `C²` functions. -/
theorem partialHess₁₁_avg {f : ι → E × X → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (z : E) (x : X) :
    partialHess₁₁ (fun p => avg (fun i => f i p)) z x = avg (fun i => partialHess₁₁ (f i) z x) := by
  have hd : ∀ i p, DifferentiableAt ℝ (f i) p := fun i p =>
    ((hf i).differentiable (by norm_num)) p
  have : (fun z' => partialGrad₁ (fun p => avg (fun i => f i p)) z' x) =
      fun z' => avg (fun i => partialGrad₁ (f i) z' x) := by
    funext z'; exact partialGrad₁_avg fun i => hd i _
  unfold partialHess₁₁
  rw [this, fderiv_avg fun i => differentiableAt_partialGrad₁_left (hf i) z x]

/-- `∇²₁₂` commutes with finite uniform averages of `C²` functions. -/
theorem partialHess₁₂_avg {f : ι → E × X → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (z : E) (x : X) :
    partialHess₁₂ (fun p => avg (fun i => f i p)) z x = avg (fun i => partialHess₁₂ (f i) z x) := by
  have hd : ∀ i p, DifferentiableAt ℝ (f i) p := fun i p =>
    ((hf i).differentiable (by norm_num)) p
  have : (fun x' => partialGrad₁ (fun p => avg (fun i => f i p)) z x') =
      fun x' => avg (fun i => partialGrad₁ (f i) z x') := by
    funext x'; exact partialGrad₁_avg fun i => hd i _
  unfold partialHess₁₂
  rw [this, fderiv_avg fun i => differentiableAt_partialGrad₁_right (hf i) z x]

/-- `∇²₂₁ (avg f) v = avg (∇²₂₁ f_i v)` for `C²` functions `f_i`. -/
theorem partialHess₂₁_apply_avg {f : ι → E × X → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (z : E) (x : X) (v : E) :
    partialHess₂₁ (fun p => avg (fun i => f i p)) z x v = avg (fun i => partialHess₂₁ (f i) z x v) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [partialHess₂₁_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, partialHess₁₂_avg hf, avg_apply,
    inner_avg_right, inner_avg_left]
  simp only [partialHess₂₁_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- `∇²₂₁` commutes with finite uniform averages of `C²` functions. -/
theorem partialHess₂₁_avg {f : ι → E × X → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (z : E) (x : X) :
    partialHess₂₁ (fun p => avg (fun i => f i p)) z x = avg (fun i => partialHess₂₁ (f i) z x) := by
  ext v
  rw [partialHess₂₁_apply_avg hf, avg_apply]

end Avg

end

end SVaiterLib
