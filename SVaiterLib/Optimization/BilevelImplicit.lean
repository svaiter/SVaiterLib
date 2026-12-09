import SVaiterLib.Optimization.ParametricArgmin

/-!
# Bilevel problems with a strongly convex inner problem: adjoint solution and value function

For an outer function `F : E × X → ℝ` and an inner function `G : E × X → ℝ` satisfying
`ParametricStrongConvex G μ L1 L2`, with inner solution `z*(x) = argminMap G x`:

* `bilevelAdjoint G F x = v*(x) = -[∇²₁₁G(z*(x), x)]⁻¹ ∇₁F(z*(x), x)`, the solution of the adjoint linear
  system `∇²₁₁G v + ∇₁F = 0` (`partialHess₁₁_bilevelAdjoint`), with `‖v*‖ ≤ C/μ` when `‖∇₁F(z*(x), x)‖ ≤ C`,
  Lipschitz (`norm_bilevelAdjoint_sub_le`), and coercivity of `v ↦ ∇²₁₁G(z, x) v + ∇₁F(z, x)` around `v*`
  (`inner_bilevelAdjoint_coercive`);
* for `G` of class `C³` and `F` of class `C²` with Lipschitz derivatives: `v*` is differentiable with derivative
  `bilevelAdjointDeriv` (`hasFDerivAt_bilevelAdjoint`), Lipschitz with an explicit constant
  (`norm_bilevelAdjointDeriv_sub_le`), and the quadratic Taylor bound;
* the value function `bilevelValue G F x = h(x) = F(z*(x), x)` has gradient
  `bilevelGrad G F x = ∇²₂₁G(z*, x) v*(x) + ∇₂F(z*, x)` (`hasGradientAt_bilevelValue`), which is Lipschitz
  (`norm_bilevelGrad_sub_le`), with the descent inequality (`bilevelValue_descent`).

All constants are explicit; Lipschitz constants are for the max norm on `E × X`.

Originally developed for the formalization of M. Dagréou et al., arXiv:2201.13409v4
(https://github.com/svaiter/dagreou2022bilevel).
-/

open scoped InnerProductSpace RealInnerProductSpace Topology
open Filter Set

namespace SVaiterLib

noncomputable section

set_option linter.unusedSectionVars false

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- The adjoint solution `v*(x) = -[∇²₁₁G(z*(x), x)]⁻¹ ∇₁F(z*(x), x)`, with `z*(x) = argminMap G x`. -/
def bilevelAdjoint (G F : E × X → ℝ) (x : X) : E :=
  -(Ring.inverse (partialHess₁₁ G (argminMap G x) x)) (partialGrad₁ F (argminMap G x) x)

/-- The value function `h(x) = F(z*(x), x)` of the bilevel problem. -/
def bilevelValue (G F : E × X → ℝ) (x : X) : ℝ :=
  F (argminMap G x, x)

/-- The gradient of the value function (hypergradient): `∇²₂₁G(z*(x), x) v*(x) + ∇₂F(z*(x), x)`. -/
def bilevelGrad (G F : E × X → ℝ) (x : X) : X :=
  partialHess₂₁ G (argminMap G x) x (bilevelAdjoint G F x) + partialGrad₂ F (argminMap G x) x

/-- Derivative of `x ↦ ∇²₁₁G(z*(x), x)`. -/
def bilevelHessDeriv (G : E × X → ℝ) (x : X) : X →L[ℝ] (E →L[ℝ] E) :=
  (partialHess₁₁Deriv G (argminMap G x, x)).comp (argminGraphDeriv G x)

/-- Derivative of `x ↦ ∇₁F(z*(x), x)`: `∇²₁₁F dz*(x) + ∇²₁₂F`. -/
def bilevelGradDeriv (G F : E × X → ℝ) (x : X) : X →L[ℝ] E :=
  (partialGrad₁Deriv F (argminMap G x, x)).comp (argminGraphDeriv G x)

/-- The derivative of the adjoint solution:
`dv*(x) k = [∇²₁₁G]⁻¹ (d(∇²₁₁G)(x) k [∇²₁₁G]⁻¹ ∇₁F - d(∇₁F)(x) k)`, all at `(z*(x), x)`. -/
def bilevelAdjointDeriv (G F : E × X → ℝ) (x : X) : X →L[ℝ] E :=
  (Ring.inverse (partialHess₁₁ G (argminMap G x) x)).comp
    ((ContinuousLinearMap.apply ℝ E (Ring.inverse (partialHess₁₁ G (argminMap G x) x)
      (partialGrad₁ F (argminMap G x) x))).comp (bilevelHessDeriv G x) - bilevelGradDeriv G F x)

variable {G F : E × X → ℝ} {μ CF : ℝ} {L1 L2 L3 L1F L2F : NNReal}

/-- `v*(x) = -([∇²₁₁G]⁻¹ ∇₁F)` at `(z*(x), x)`. -/
theorem bilevelAdjoint_eq (x : X) :
    bilevelAdjoint G F x
      = -(Ring.inverse (partialHess₁₁ G (argminMap G x) x) (partialGrad₁ F (argminMap G x) x)) := by
  simp [bilevelAdjoint]

/-- `h = F ∘ (x ↦ (z*(x), x))`. -/
theorem bilevelValue_eq : bilevelValue G F = F ∘ fun y : X => (argminMap G y, y) := rfl

/-- `bilevelAdjointDeriv` applied to a vector. -/
theorem bilevelAdjointDeriv_apply (x : X) (k : X) :
    bilevelAdjointDeriv G F x k = Ring.inverse (partialHess₁₁ G (argminMap G x) x)
      (bilevelHessDeriv G x k (Ring.inverse (partialHess₁₁ G (argminMap G x) x)
        (partialGrad₁ F (argminMap G x) x)) - bilevelGradDeriv G F x k) := rfl

namespace ParametricStrongConvex

/-! ## The adjoint solution -/

section Adjoint

variable (hG : ParametricStrongConvex G μ L1 L2)
include hG

/-- `‖v*(x)‖ ≤ C/μ` when `‖∇₁F(z*(x), x)‖ ≤ C`. -/
theorem norm_bilevelAdjoint_le (hC : ∀ x, ‖partialGrad₁ F (argminMap G x) x‖ ≤ CF) (x : X) :
    ‖bilevelAdjoint G F x‖ ≤ CF / μ := by
  have hμ := hG.mu_pos
  rw [bilevelAdjoint_eq, norm_neg]
  calc _ ≤ ‖Ring.inverse (partialHess₁₁ G (argminMap G x) x)‖ * ‖partialGrad₁ F (argminMap G x) x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 / μ * CF := mul_le_mul (hG.norm_inverse_partialHess₁₁_le _ _) (hC x) (norm_nonneg _)
        (by positivity)
    _ = CF / μ := by ring

/-- `v*(x)` solves the adjoint system `∇²₁₁G(z*(x), x) v + ∇₁F(z*(x), x) = 0`. -/
theorem partialHess₁₁_bilevelAdjoint (x : X) :
    partialHess₁₁ G (argminMap G x) x (bilevelAdjoint G F x) + partialGrad₁ F (argminMap G x) x = 0 := by
  rw [bilevelAdjoint_eq, map_neg, hG.partialHess₁₁_inverse_apply, neg_add_cancel]

/-- A solution of the adjoint system is `v*(x)`. -/
theorem eq_bilevelAdjoint {v : E} {x : X}
    (h : partialHess₁₁ G (argminMap G x) x v + partialGrad₁ F (argminMap G x) x = 0) :
    v = bilevelAdjoint G F x := by
  have h1 : partialHess₁₁ G (argminMap G x) x v = -partialGrad₁ F (argminMap G x) x :=
    eq_neg_of_add_eq_zero_left h
  rw [bilevelAdjoint_eq, ← map_neg, ← h1, hG.inverse_partialHess₁₁_apply]

/-- `v*` is Lipschitz, with constant `C L2/μ² (1 + L1/μ) + L1F/μ (1 + L1/μ)`, when `∇F` is `L1F`-Lipschitz and
`‖∇₁F(z*(x), x)‖ ≤ C`. -/
theorem norm_bilevelAdjoint_sub_le (hF1 : LipschitzWith L1F (iteratedFDeriv ℝ 1 F))
    (hC : ∀ x, ‖partialGrad₁ F (argminMap G x) x‖ ≤ CF) (x x' : X) :
    ‖bilevelAdjoint G F x - bilevelAdjoint G F x'‖
      ≤ (CF * L2 / μ ^ 2 * (1 + L1 / μ) + L1F / μ * (1 + L1 / μ)) * ‖x - x'‖ := by
  have hμ := hG.mu_pos
  have hp := hG.norm_argminGraph_sub_le le_rfl x x'
  rw [bilevelAdjoint_eq, bilevelAdjoint_eq, neg_sub_neg, norm_sub_rev]
  refine (norm_apply_sub_apply_le _ _ _ _).trans ?_
  have h1 := hG.norm_inverse_partialHess₁₁_sub_le (argminMap G x) (argminMap G x') x x'
  have h3 := hG.norm_inverse_partialHess₁₁_le (argminMap G x') x'
  have h4 := norm_partialGrad₁_sub_le hF1 (argminMap G x) (argminMap G x') x x'
  have hd := norm_nonneg (x - x')
  have hCF : 0 ≤ CF := (norm_nonneg _).trans (hC x)
  calc _ ≤ 1 / μ ^ 2 * (L2 * ((1 + L1 / μ) * ‖x - x'‖)) * CF
        + 1 / μ * (L1F * ((1 + L1 / μ) * ‖x - x'‖)) :=
        add_le_add (mul_le_mul (h1.trans (by gcongr)) (hC x) (norm_nonneg _) (by positivity))
          (mul_le_mul h3 (h4.trans (by gcongr)) (norm_nonneg _) (by positivity))
    _ = _ := by field_simp

/-- Coercivity of the adjoint system around `v*`:
`⟪∇²₁₁G(z, x) v + ∇₁F(z, x), v - v*(x)⟫ ≥ μ ‖v - v*(x)‖² - (L1F + L2 C/μ) ‖z - z*(x)‖ ‖v - v*(x)‖`. -/
theorem inner_bilevelAdjoint_coercive (hF1 : LipschitzWith L1F (iteratedFDeriv ℝ 1 F))
    (hC : ∀ x, ‖partialGrad₁ F (argminMap G x) x‖ ≤ CF) (z v : E) (x : X) :
    μ * ‖v - bilevelAdjoint G F x‖ ^ 2
        - (L1F + L2 * CF / μ) * ‖z - argminMap G x‖ * ‖v - bilevelAdjoint G F x‖
      ≤ ⟪partialHess₁₁ G z x v + partialGrad₁ F z x, v - bilevelAdjoint G F x⟫ := by
  have hμ := hG.mu_pos
  set zs := argminMap G x
  set vs := bilevelAdjoint G F x
  have h0 : partialHess₁₁ G zs x vs + partialGrad₁ F zs x = 0 := hG.partialHess₁₁_bilevelAdjoint x
  have e : partialHess₁₁ G z x v + partialGrad₁ F z x = partialHess₁₁ G z x (v - vs)
      + ((partialHess₁₁ G z x - partialHess₁₁ G zs x) vs + (partialGrad₁ F z x - partialGrad₁ F zs x)) := by
    rw [map_sub, sub_apply]
    linear_combination (norm := abel) h0
  rw [e, inner_add_left]
  have hcoer := hG.partialHess₁₁_coercive z x (v - vs)
  have hr : ‖(partialHess₁₁ G z x - partialHess₁₁ G zs x) vs + (partialGrad₁ F z x - partialGrad₁ F zs x)‖
      ≤ (L1F + L2 * CF / μ) * ‖z - zs‖ := by
    have h1 : ‖partialHess₁₁ G z x - partialHess₁₁ G zs x‖ ≤ L2 * ‖z - zs‖ := by
      refine (norm_partialHess₁₁_sub_le hG.contDiff hG.lip2 z zs x x).trans (le_of_eq ?_)
      simp [Prod.norm_def]
    have h2 := norm_partialGrad₁_sub_left_le hF1 z zs x
    have h3 : ‖vs‖ ≤ CF / μ := hG.norm_bilevelAdjoint_le hC x
    calc _ ≤ ‖partialHess₁₁ G z x - partialHess₁₁ G zs x‖ * ‖vs‖ + ‖partialGrad₁ F z x - partialGrad₁ F zs x‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl)
      _ ≤ L2 * ‖z - zs‖ * (CF / μ) + L1F * ‖z - zs‖ := by gcongr
      _ = (L1F + L2 * CF / μ) * ‖z - zs‖ := by ring
  have hi'' := abs_real_inner_le_norm ((partialHess₁₁ G z x - partialHess₁₁ G zs x) vs
    + (partialGrad₁ F z x - partialGrad₁ F zs x)) (v - vs)
  have hi' := neg_abs_le ⟪(partialHess₁₁ G z x - partialHess₁₁ G zs x) vs
    + (partialGrad₁ F z x - partialGrad₁ F zs x), v - vs⟫
  have := mul_le_mul_of_nonneg_right hr (norm_nonneg (v - vs))
  nlinarith

end Adjoint

/-! ## Differentiability of the adjoint solution -/

section AdjointDeriv

variable (hG : ParametricStrongConvex G μ L1 L2) (hG3 : ContDiff ℝ 3 G)
include hG hG3

/-- `x ↦ ∇²₁₁G(z*(x), x)` has derivative `bilevelHessDeriv G x`. -/
theorem hasFDerivAt_partialHess₁₁_argmin (x : X) :
    HasFDerivAt (fun y => partialHess₁₁ G (argminMap G y) y) (bilevelHessDeriv G x) x :=
  HasFDerivAt.comp (f := fun y => (argminMap G y, y)) (g := fun q : E × X => partialHess₁₁ G q.1 q.2) x
    (hasFDerivAt_partialHess₁₁ hG3 (argminMap G x, x)) (hG.hasFDerivAt_argminGraph x)

omit hG3 in
/-- `x ↦ ∇₁F(z*(x), x)` has derivative `bilevelGradDeriv G F x` for `F` of class `C²`. -/
theorem hasFDerivAt_partialGrad₁_argmin (hF : ContDiff ℝ 2 F) (x : X) :
    HasFDerivAt (fun y => partialGrad₁ F (argminMap G y) y) (bilevelGradDeriv G F x) x :=
  HasFDerivAt.comp (f := fun y => (argminMap G y, y)) (g := fun q : E × X => partialGrad₁ F q.1 q.2) x
    (hasFDerivAt_partialGrad₁ hF (argminMap G x, x)) (hG.hasFDerivAt_argminGraph x)

/-- `v*` is differentiable with derivative `bilevelAdjointDeriv` (`G` of class `C³`, `F` of class `C²`). -/
theorem hasFDerivAt_bilevelAdjoint (hF : ContDiff ℝ 2 F) (x : X) :
    HasFDerivAt (bilevelAdjoint G F) (bilevelAdjointDeriv G F x) x := by
  set H := fun y => partialHess₁₁ G (argminMap G y) y with hHdef
  have hunit : IsUnit (H x) := hG.isUnit_partialHess₁₁ (argminMap G x) x
  obtain ⟨u, hu⟩ := hunit
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hinv
  have hB := hinv.comp x (hG.hasFDerivAt_partialHess₁₁_argmin hG3 x)
  have hc := hG.hasFDerivAt_partialGrad₁_argmin hF x
  have hv := (hB.clm_apply hc).neg
  have e : bilevelAdjoint G F = fun y => -((Ring.inverse (H y)) (partialGrad₁ F (argminMap G y) y)) := by
    funext y; exact bilevelAdjoint_eq y
  rw [e]
  refine HasFDerivAt.congr_fderiv
    (f := fun y => -((Ring.inverse (H y)) (partialGrad₁ F (argminMap G y) y))) hv ?_
  ext k
  have hux : (↑u⁻¹ : E →L[ℝ] E) = Ring.inverse (H x) := by rw [← Ring.inverse_unit, hu]
  simp only [bilevelAdjointDeriv_apply, neg_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mulLeftRight_apply, hux, map_sub,
    Function.comp_apply, hHdef]
  abel

/-- `v*` is differentiable (`G` of class `C³`, `F` of class `C²`). -/
theorem differentiable_bilevelAdjoint (hF : ContDiff ℝ 2 F) : Differentiable ℝ (bilevelAdjoint G F : X → E) :=
  fun x => (hG.hasFDerivAt_bilevelAdjoint hG3 hF x).differentiableAt

/-- The derivative of `v*` is `bilevelAdjointDeriv`. -/
theorem fderiv_bilevelAdjoint (hF : ContDiff ℝ 2 F) (x : X) :
    fderiv ℝ (bilevelAdjoint G F) x = bilevelAdjointDeriv G F x :=
  (hG.hasFDerivAt_bilevelAdjoint hG3 hF x).fderiv

omit hG3 in
/-- `‖d/dx ∇²₁₁G(z*(x), x)‖ ≤ L2 (1 + K)` for any `K ≥ L1/μ`. -/
theorem norm_bilevelHessDeriv_le {K : ℝ} (hK : L1 / μ ≤ K) (x : X) : ‖bilevelHessDeriv G x‖ ≤ L2 * (1 + K) := by
  rw [bilevelHessDeriv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul (norm_partialHess₁₁Deriv_le hG.lip2 _) (hG.norm_argminGraphDeriv_le hK x)
    (norm_nonneg _) L2.2

omit hG3 in
/-- `x ↦ d/dx ∇²₁₁G(z*(x), x)` is Lipschitz, given a Lipschitz constant `Lz` of `dz*`. -/
theorem norm_bilevelHessDeriv_sub_le (hL3 : LipschitzWith L3 (iteratedFDeriv ℝ 3 G)) {K Lz : ℝ}
    (hK : L1 / μ ≤ K) (hLz : ∀ x y : X, ‖argminDeriv G x - argminDeriv G y‖ ≤ Lz * ‖x - y‖) (x y : X) :
    ‖bilevelHessDeriv G x - bilevelHessDeriv G y‖ ≤ (L3 * (1 + K) ^ 2 + L2 * Lz) * ‖x - y‖ := by
  have hμ := hG.mu_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  rw [bilevelHessDeriv, bilevelHessDeriv]
  refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
  have h1 := norm_partialHess₁₁Deriv_sub_le hL3 (argminMap G x, x) (argminMap G y, y)
  have h2 := hG.norm_argminGraphDeriv_le hK x
  have h3 := norm_partialHess₁₁Deriv_le hG.lip2 (argminMap G y, y)
  have h4 := (norm_argminGraphDeriv_sub_le G x y).trans (hLz x y)
  have hp := hG.norm_argminGraph_sub_le hK x y
  have hd := norm_nonneg (x - y)
  calc _ ≤ L3 * ((1 + K) * ‖x - y‖) * (1 + K) + L2 * (Lz * ‖x - y‖) := by
        gcongr
        · exact h1.trans (by gcongr)
    _ = _ := by ring

omit hG3 in
/-- `‖d/dx ∇₁F(z*(x), x)‖ ≤ L1F (1 + K)` for any `K ≥ L1/μ`. -/
theorem norm_bilevelGradDeriv_le (hF1 : LipschitzWith L1F (iteratedFDeriv ℝ 1 F)) {K : ℝ} (hK : L1 / μ ≤ K)
    (x : X) : ‖bilevelGradDeriv G F x‖ ≤ L1F * (1 + K) := by
  rw [bilevelGradDeriv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul (norm_partialGrad₁Deriv_le hF1 _) (hG.norm_argminGraphDeriv_le hK x) (norm_nonneg _) L1F.2

omit hG3 in
/-- `x ↦ d/dx ∇₁F(z*(x), x)` is Lipschitz, given a Lipschitz constant `Lz` of `dz*`. -/
theorem norm_bilevelGradDeriv_sub_le (hF1 : LipschitzWith L1F (iteratedFDeriv ℝ 1 F))
    (hF2 : LipschitzWith L2F (iteratedFDeriv ℝ 2 F)) {K Lz : ℝ} (hK : L1 / μ ≤ K)
    (hLz : ∀ x y : X, ‖argminDeriv G x - argminDeriv G y‖ ≤ Lz * ‖x - y‖) (x y : X) :
    ‖bilevelGradDeriv G F x - bilevelGradDeriv G F y‖ ≤ (L2F * (1 + K) ^ 2 + L1F * Lz) * ‖x - y‖ := by
  have hμ := hG.mu_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  rw [bilevelGradDeriv, bilevelGradDeriv]
  refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
  have h1 := norm_partialGrad₁Deriv_sub_le hF2 (argminMap G x, x) (argminMap G y, y)
  have h2 := hG.norm_argminGraphDeriv_le hK x
  have h3 := norm_partialGrad₁Deriv_le hF1 (argminMap G y, y)
  have h4 := (norm_argminGraphDeriv_sub_le G x y).trans (hLz x y)
  have hp := hG.norm_argminGraph_sub_le hK x y
  have hd := norm_nonneg (x - y)
  calc _ ≤ L2F * ((1 + K) * ‖x - y‖) * (1 + K) + L1F * (Lz * ‖x - y‖) := by
        gcongr
        · exact h1.trans (by gcongr)
    _ = _ := by ring

omit hG3 in
/-- The derivative of `v*` is Lipschitz, given a common Lipschitz bound `K ≥ L1/μ` of `z*` and `v*`, a Lipschitz
constant `Lz` of `dz*` and `‖∇₁F(z*(x), x)‖ ≤ C`:
`L2 (1 + K)/μ² · L2 (1 + K) · C/μ + (L3 (1 + K)² + L2 Lz)/μ · C/μ + L2 (1 + K)/μ · K
  + L2 (1 + K)/μ² · L1F (1 + K) + (L2F (1 + K)² + L1F Lz)/μ`. -/
theorem norm_bilevelAdjointDeriv_sub_le (hL3 : LipschitzWith L3 (iteratedFDeriv ℝ 3 G))
    (hF1 : LipschitzWith L1F (iteratedFDeriv ℝ 1 F)) (hF2 : LipschitzWith L2F (iteratedFDeriv ℝ 2 F))
    (hC : ∀ x, ‖partialGrad₁ F (argminMap G x) x‖ ≤ CF) {K Lz : ℝ} (hK : L1 / μ ≤ K)
    (hvK : ∀ x y : X, ‖bilevelAdjoint G F x - bilevelAdjoint G F y‖ ≤ K * ‖x - y‖)
    (hLz : ∀ x y : X, ‖argminDeriv G x - argminDeriv G y‖ ≤ Lz * ‖x - y‖) (x y : X) :
    ‖bilevelAdjointDeriv G F x - bilevelAdjointDeriv G F y‖ ≤
      (L2 * (1 + K) / μ ^ 2 * (L2 * (1 + K)) * (CF / μ)
        + (L3 * (1 + K) ^ 2 + L2 * Lz) / μ * (CF / μ)
        + L2 * (1 + K) / μ * K
        + L2 * (1 + K) / μ ^ 2 * (L1F * (1 + K))
        + (L2F * (1 + K) ^ 2 + L1F * Lz) / μ) * ‖x - y‖ := by
  have hμ := hG.mu_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hp := hG.norm_argminGraph_sub_le hK x y
  have hd := norm_nonneg (x - y)
  set Bx := Ring.inverse (partialHess₁₁ G (argminMap G x) x)
  set By := Ring.inverse (partialHess₁₁ G (argminMap G y) y)
  set wx := Bx (partialGrad₁ F (argminMap G x) x)
  set wy := By (partialGrad₁ F (argminMap G y) y)
  have hB : ‖Bx - By‖ ≤ L2 * (1 + K) / μ ^ 2 * ‖x - y‖ := by
    refine (hG.norm_inverse_partialHess₁₁_sub_le _ _ _ _).trans ?_
    calc 1 / μ ^ 2 * (L2 * ‖(argminMap G x, x) - (argminMap G y, y)‖)
        ≤ 1 / μ ^ 2 * (L2 * ((1 + K) * ‖x - y‖)) := by gcongr
      _ = _ := by field_simp
  have hBy : ‖By‖ ≤ 1 / μ := hG.norm_inverse_partialHess₁₁_le _ _
  have hwx : ‖wx‖ ≤ CF / μ := by
    have := hG.norm_bilevelAdjoint_le hC x; rwa [bilevelAdjoint_eq, norm_neg] at this
  have hwy : ‖wy‖ ≤ CF / μ := by
    have := hG.norm_bilevelAdjoint_le hC y; rwa [bilevelAdjoint_eq, norm_neg] at this
  have hw : ‖wx - wy‖ ≤ K * ‖x - y‖ := by
    have := hvK x y; rwa [bilevelAdjoint_eq, bilevelAdjoint_eq, neg_sub_neg, norm_sub_rev] at this
  have hHx := hG.norm_bilevelHessDeriv_le hK x
  have hHs := hG.norm_bilevelHessDeriv_sub_le hL3 hK hLz x y
  have hcx := hG.norm_bilevelGradDeriv_le hF1 hK x
  have hcs := hG.norm_bilevelGradDeriv_sub_le hF1 hF2 hK hLz x y
  have hCF : 0 ≤ CF / μ := (norm_nonneg _).trans hwx
  have hAx : ‖(ContinuousLinearMap.apply ℝ E wx).comp (bilevelHessDeriv G x)‖ ≤ CF / μ * (L2 * (1 + K)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((norm_clm_apply_le wx).trans hwx) hHx (norm_nonneg _) hCF)
  have hAs : ‖(ContinuousLinearMap.apply ℝ E wx).comp (bilevelHessDeriv G x)
      - (ContinuousLinearMap.apply ℝ E wy).comp (bilevelHessDeriv G y)‖
      ≤ K * ‖x - y‖ * (L2 * (1 + K)) + CF / μ * ((L3 * (1 + K) ^ 2 + L2 * Lz) * ‖x - y‖) := by
    refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
    rw [← map_sub]
    exact add_le_add (mul_le_mul ((norm_clm_apply_le _).trans hw) hHx (norm_nonneg _) (by positivity))
      (mul_le_mul ((norm_clm_apply_le _).trans hwy) hHs (norm_nonneg _) hCF)
  rw [bilevelAdjointDeriv, bilevelAdjointDeriv]
  refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
  have hAB : ‖(ContinuousLinearMap.apply ℝ E wx).comp (bilevelHessDeriv G x) - bilevelGradDeriv G F x‖
      ≤ CF / μ * (L2 * (1 + K)) + L1F * (1 + K) := (norm_sub_le _ _).trans (add_le_add hAx hcx)
  have hAB' : ‖(ContinuousLinearMap.apply ℝ E wx).comp (bilevelHessDeriv G x) - bilevelGradDeriv G F x
      - ((ContinuousLinearMap.apply ℝ E wy).comp (bilevelHessDeriv G y) - bilevelGradDeriv G F y)‖
      ≤ K * ‖x - y‖ * (L2 * (1 + K)) + CF / μ * ((L3 * (1 + K) ^ 2 + L2 * Lz) * ‖x - y‖)
        + (L2F * (1 + K) ^ 2 + L1F * Lz) * ‖x - y‖ := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hAs hcs)
  calc _ ≤ L2 * (1 + K) / μ ^ 2 * ‖x - y‖ * (CF / μ * (L2 * (1 + K)) + L1F * (1 + K))
        + 1 / μ * (K * ‖x - y‖ * (L2 * (1 + K)) + CF / μ * ((L3 * (1 + K) ^ 2 + L2 * Lz) * ‖x - y‖)
        + (L2F * (1 + K) ^ 2 + L1F * Lz) * ‖x - y‖) := by
        gcongr
    _ = _ := by field_simp; ring

/-- Quadratic Taylor bound for `v*`, given a Lipschitz constant `L` of its derivative. -/
theorem norm_bilevelAdjoint_taylor_le (hF : ContDiff ℝ 2 F) {L : ℝ}
    (hL : ∀ x x' : X, ‖bilevelAdjointDeriv G F x - bilevelAdjointDeriv G F x'‖ ≤ L * ‖x - x'‖) (x x' : X) :
    ‖bilevelAdjoint G F x' - bilevelAdjoint G F x - fderiv ℝ (bilevelAdjoint G F) x (x' - x)‖
      ≤ L / 2 * ‖x' - x‖ ^ 2 := by
  rw [hG.fderiv_bilevelAdjoint hG3 hF]
  exact norm_sub_sub_fderiv_le (fun p => hG.hasFDerivAt_bilevelAdjoint hG3 hF p) hL x x'

end AdjointDeriv

/-! ## The value function -/

section Value

variable (hG : ParametricStrongConvex G μ L1 L2)
include hG

/-- The gradient of the value function: `∇h(x) = ∇²₂₁G(z*(x), x) v*(x) + ∇₂F(z*(x), x)`, for `F`
differentiable. -/
theorem hasGradientAt_bilevelValue (hF : Differentiable ℝ F) (x : X) :
    HasGradientAt (bilevelValue G F) (bilevelGrad G F x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, bilevelValue_eq]
  have h := HasFDerivAt.comp (f := fun y : X => (argminMap G y, y)) x (hF (argminMap G x, x)).hasFDerivAt
    (hG.hasFDerivAt_argminGraph x)
  refine h.congr_fderiv ?_
  ext k
  set zs := argminMap G x
  have e1 : (fderiv ℝ F (zs, x)).comp (argminGraphDeriv G x) k = fderiv ℝ F (zs, x) (argminDeriv G x k, k) :=
    rfl
  rw [e1, fderiv_apply_eq_inner_partialGrad, InnerProductSpace.toDual_apply_apply, bilevelGrad,
    inner_add_left, partialHess₂₁_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, bilevelAdjoint_eq,
    inner_neg_left, argminDeriv, neg_apply, ContinuousLinearMap.comp_apply, inner_neg_right,
    hG.inner_inverse_partialHess₁₁_comm]

/-- `∇h(x) = ∇₂F(z*(x), x) + ∇²₂₁G(z*(x), x) v*(x)`. -/
theorem hasGradientAt_bilevelValue' (hF : Differentiable ℝ F) (x : X) :
    HasGradientAt (bilevelValue G F)
      (partialGrad₂ F (argminMap G x) x + partialHess₂₁ G (argminMap G x) x (bilevelAdjoint G F x)) x := by
  rw [add_comm]; exact hG.hasGradientAt_bilevelValue hF x

/-- `∇h = bilevelGrad G F`. -/
theorem gradient_bilevelValue (hF : Differentiable ℝ F) (x : X) :
    gradient (bilevelValue G F) x = bilevelGrad G F x :=
  (hG.hasGradientAt_bilevelValue hF x).gradient

/-- `∇h` is Lipschitz, with constant `L2 (1 + K) C/μ + L1 K + L1F (1 + K)` for any common Lipschitz constant
`K ≥ L1/μ` of `z*` and `v*`, when `∇F` is `L1F`-Lipschitz and `‖∇₁F(z*(x), x)‖ ≤ C`. -/
theorem norm_bilevelGrad_sub_le (hF1 : LipschitzWith L1F (iteratedFDeriv ℝ 1 F))
    (hC : ∀ x, ‖partialGrad₁ F (argminMap G x) x‖ ≤ CF) {K : ℝ} (hK : L1 / μ ≤ K)
    (hvK : ∀ x y : X, ‖bilevelAdjoint G F x - bilevelAdjoint G F y‖ ≤ K * ‖x - y‖) (x y : X) :
    ‖bilevelGrad G F x - bilevelGrad G F y‖ ≤ (L2 * (1 + K) * CF / μ + L1 * K + L1F * (1 + K)) * ‖x - y‖ := by
  have hμ := hG.mu_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hp := hG.norm_argminGraph_sub_le hK x y
  have hd := norm_nonneg (x - y)
  have hCF : 0 ≤ CF := (norm_nonneg _).trans (hC x)
  rw [bilevelGrad, bilevelGrad, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖partialHess₂₁ G (argminMap G x) x (bilevelAdjoint G F x)
      - partialHess₂₁ G (argminMap G y) y (bilevelAdjoint G F y)‖
      ≤ L2 * ((1 + K) * ‖x - y‖) * (CF / μ) + L1 * (K * ‖x - y‖) := by
    refine (norm_apply_sub_apply_le _ _ _ _).trans (add_le_add ?_ ?_)
    · exact mul_le_mul ((norm_partialHess₂₁_sub_le hG.contDiff hG.lip2 _ _ _ _).trans (by gcongr))
        (hG.norm_bilevelAdjoint_le hC x) (norm_nonneg _) (by positivity)
    · exact mul_le_mul (norm_partialHess₂₁_le hG.lip1 _ _) (hvK x y) (norm_nonneg _) L1.2
  have h2 : ‖partialGrad₂ F (argminMap G x) x - partialGrad₂ F (argminMap G y) y‖
      ≤ L1F * ((1 + K) * ‖x - y‖) :=
    (norm_partialGrad₂_sub_le hF1 _ _ _ _).trans (by gcongr)
  calc _ ≤ L2 * ((1 + K) * ‖x - y‖) * (CF / μ) + L1 * (K * ‖x - y‖) + L1F * ((1 + K) * ‖x - y‖) :=
        add_le_add h1 h2
    _ = _ := by field_simp

/-- Descent inequality for the value function, given a Lipschitz constant `Lh` of its gradient:
`h(x') ≤ h(x) + ⟪∇h(x), x' - x⟫ + Lh/2 ‖x' - x‖²`. -/
theorem bilevelValue_descent (hF : Differentiable ℝ F) {Lh : ℝ}
    (hL : ∀ x y : X, ‖bilevelGrad G F x - bilevelGrad G F y‖ ≤ Lh * ‖x - y‖) (x x' : X) :
    bilevelValue G F x' ≤ bilevelValue G F x + ⟪bilevelGrad G F x, x' - x⟫ + Lh / 2 * ‖x' - x‖ ^ 2 := by
  have hT := norm_sub_sub_fderiv_le (f := bilevelValue G F)
    (f' := fun y => InnerProductSpace.toDual ℝ X (bilevelGrad G F y)) (L := Lh)
    (fun p => (hasGradientAt_iff_hasFDerivAt.1 (hG.hasGradientAt_bilevelValue hF p)))
    (fun p q => by rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hL p q) x x'
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at hT
  have := le_abs_self (bilevelValue G F x' - bilevelValue G F x - ⟪bilevelGrad G F x, x' - x⟫)
  linarith

end Value

end ParametricStrongConvex

end

end SVaiterLib
