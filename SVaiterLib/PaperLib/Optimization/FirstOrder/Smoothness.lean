/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/FirstOrder/Smoothness.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/FirstOrder/Smoothness.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import SVaiterLib.PaperLib.Optimization.FirstOrder.PolyakStepsize
import SVaiterLib.PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Coordinate-Free `L`-Smoothness and Euclidean Closed-Ball Projection

Coordinate-free `L`-smoothness (`HasLipschitzGrad`) on real inner product spaces, first-order
supporting-hyperplane and strong-convexity bridges, and the explicit Euclidean closed-ball
projection `projClosedBall` onto `Metric.closedBall c r`.

## Main declarations

* `TauCeti.HasLipschitzGrad`, `TauCeti.hasLipschitzGrad_def`, `TauCeti.hasLipschitzGrad_iff`:
  coordinate-free `L`-smoothness (`0 ≤ L`, `HasFDerivAt f (innerSL ℝ (g x)) x`, and
  `‖g x - g y‖ ≤ L * ‖x - y‖`), quadratic sandwich bounds (`abs_sub_sub_inner_le`), Fermat
  stationarity (`grad_eq_zero_of_isMin`), and self-bounding gradient inequalities
  (`norm_grad_sq_le_two_mul_sub_of_isMin`).
* `ConvexOn.add_inner_le_of_hasFDerivAt`, `StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt`,
  `StrongConvexOn.half_mul_norm_sub_sq_le_of_isMin`, `StrongConvexOn.le_of_hasLipschitzGrad`:
  first-order convex and strongly convex bridges.
* `TauCeti.projClosedBall`: explicit Euclidean closed-ball projection onto `Metric.closedBall c r`,
  with closed-ball range, idempotency, continuity, measurability, variational inequality
  (`inner_sub_projClosedBall_nonpos`), firm Pythagorean decrease, and nonexpansiveness.
* `TauCeti.hasLipschitzGrad_half_norm_sq`, `TauCeti.not_hasLipschitzGrad_half_norm_sq_of_lt`:
  concrete non-vacuity and sharpness witnesses on nontrivial real inner product spaces.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Coordinate-free `L`-smoothness and convex first-order bridges -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate-free `L`-smoothness (`C^{1,1}_L`) on a real inner product space: `0 ≤ L`,
`HasFDerivAt f (innerSL ℝ (g x)) x` for every `x`, and `‖g x - g y‖ ≤ L * ‖x - y‖`. -/
def HasLipschitzGrad (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Defining condition for `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_def (L : ℝ) (f : E → ℝ) (g : E → E) :
    HasLipschitzGrad L f g =
      (0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) := rfl

/-- Characterization of `TauCeti.HasLipschitzGrad` as nonnegativity of `L`, Fréchet
differentiability with gradient `g`, and global `L`-Lipschitzness of `g`. -/
@[simp, grind =]
theorem hasLipschitzGrad_iff {L : ℝ} {f : E → ℝ} {g : E → E} :
    HasLipschitzGrad L f g ↔
      0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖ := Iff.rfl

namespace HasLipschitzGrad

/-- The smoothness constant `L` is nonnegative. -/
theorem nonneg {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) : 0 ≤ L := h.1

/-- The Fréchet derivative of `f` at `x` is given by the inner product with `g x`. -/
theorem hasFDerivAt {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.1 x

/-- The gradient field `g` is globally `L`-Lipschitz. -/
theorem lipschitz {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) (x y : E) :
    ‖g x - g y‖ ≤ L * ‖x - y‖ := h.2.2 x y

/-- Monotonicity of `HasLipschitzGrad` in the smoothness constant `L ≤ L'`. -/
theorem mono {L L' : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) (hLL' : L ≤ L') :
    HasLipschitzGrad L' f g :=
  ⟨h.nonneg.trans hLL', h.hasFDerivAt, fun x y ↦
    (h.lipschitz x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Every `L`-smooth function is globally continuous. -/
theorem continuous {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (h.hasFDerivAt x).continuousAt

/-- Every `L`-Lipschitz gradient field is globally continuous. -/
theorem continuous_grad {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) :
    Continuous g := by
  have hlip : LipschitzWith (Real.toNNReal L) g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L h.nonneg] using h.lipschitz x y
  exact hlip.continuous

/-- Negating an `L`-smooth pair preserves `L`-smoothness. -/
theorem neg {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) :
    HasLipschitzGrad L (-f) (-g) := by
  refine ⟨h.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [Pi.neg_apply, map_neg] using (h.hasFDerivAt x).neg
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact h.lipschitz x y

/-- Quadratic upper bound (`Descent Lemma`) for `HasLipschitzGrad`. -/
theorem apply_le_add_inner_add_div_norm_sq {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  TauCeti.apply_le_add_inner_add_div_norm_sq h.hasFDerivAt h.lipschitz x y

/-- **Quadratic smoothness sandwich:** `|f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2`. -/
theorem abs_sub_sub_inner_le {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g)
    (x y : E) : |f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have hneg := h.neg.apply_le_add_inner_add_div_norm_sq x y
    simp only [Pi.neg_apply, inner_neg_left] at hneg
    linarith
  · linarith [h.apply_le_add_inner_add_div_norm_sq x y]

/-- First-order Fermat stationarity: at a global minimizer `xStar`, `g xStar = 0`. -/
theorem grad_eq_zero_of_isMin {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g)
    {xStar : E} (hmin : IsMinOn f univ xStar) : g xStar = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • g xStar)
  have hloc : IsLocalMin φ 0 :=
    Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (xStar + t • g xStar))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • g xStar) (g xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g xStar)).const_add xStar
  have hd : HasDerivAt φ (‖g xStar‖ ^ 2) 0 := by
    have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • g xStar) := by
      simpa only [zero_smul, add_zero] using h.hasFDerivAt xStar
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hpath
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
  have hsq : ‖g xStar‖ ^ 2 = 0 := hloc.hasDerivAt_eq_zero hd
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- Quadratic suboptimality upper bound `f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2` at a global
minimizer `xStar`. -/
theorem sub_le_half_mul_norm_sub_sq_of_isMin {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2 := by
  have hle := h.apply_le_add_inner_add_div_norm_sq xStar x
  rw [h.grad_eq_zero_of_isMin hmin, inner_zero_left, add_zero] at hle
  linarith

/-- Self-bounding gradient inequality `‖g x‖ ^ 2 ≤ 2 * L * (f x - f xStar)` at a global
minimizer `xStar`, valid for all `L ≥ 0` (including `L = 0`). -/
theorem norm_grad_sq_le_two_mul_sub_of_isMin {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - f xStar) := by
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := h.lipschitz x xStar
    rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero, h.grad_eq_zero_of_isMin hmin] at hlip
    simp [hlip, ← hL0]
  · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
      (h.apply_le_add_inner_add_div_norm_sq x) (fun y ↦ hmin (mem_univ y))

end HasLipschitzGrad

/-- First-order supporting hyperplane inequality for differentiable convex functions:
`f x + ⟪g x, y - x⟫ ≤ f y`. -/
theorem _root_.ConvexOn.add_inner_le_of_hasFDerivAt {f : E → ℝ} {g : E → E} {x : E}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (y : E) :
    f x + ⟪g x, y - x⟫ ≤ f y := by
  have hle := (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt
    (mem_univ x) (mem_univ y) hd.hasFDerivWithinAt
  simpa using hle

/-- First-order tangent paraboloid inequality for differentiable `τ`-strongly convex functions:
`f x + ⟪g x, y - x⟫ + τ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem _root_.StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt {τ : ℝ} {f : E → ℝ} {g : E → E}
    {x : E} (hf : StrongConvexOn univ τ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (y : E) :
    f x + ⟪g x, y - x⟫ + τ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hle := hf.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y) hd.hasFDerivWithinAt
  simpa using hle

/-- Quadratic lower growth `τ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar` at any global minimizer of
a `τ`-strongly convex function (without requiring differentiability). -/
theorem _root_.StrongConvexOn.half_mul_norm_sub_sq_le_of_isMin {τ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ τ f) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    τ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * (τ / 2 * ‖x - xStar‖ ^ 2) ≤ f x - f xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hf.2 (mem_univ xStar) (mem_univ x) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hmin_y : f xStar ≤ f ((1 - t) • xStar + t • x) := hmin (mem_univ _)
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hconv
    have hmul : t * ((1 - t) * (τ / 2 * ‖x - xStar‖ ^ 2)) ≤ t * (f x - f xStar) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (τ / 2 * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (τ / 2 * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- On a nontrivial inner product space, strong convexity parameter `τ` cannot exceed gradient
Lipschitz constant `L`. -/
theorem _root_.StrongConvexOn.le_of_hasLipschitzGrad [Nontrivial E] {τ L : ℝ} {f : E → ℝ}
    {g : E → E} (hconv : StrongConvexOn univ τ f) (hsmooth : HasLipschitzGrad L f g) :
    τ ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt 0) v
  have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq 0 v
  have hv2 : 0 < ‖v - 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (by simpa using hv))
  nlinarith

end Smoothness

/-! ### Euclidean closed-ball projection geometry -/

section ProjClosedBall

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial projection of `x` onto the closed ball `Metric.closedBall c r` in a real normed space;
on a real inner product space this coincides with the Euclidean metric projection. -/
def projClosedBall (c : E) (r : ℝ) (x : E) : E :=
  if ‖x - c‖ ≤ r then x else c + (r / ‖x - c‖) • (x - c)

/-- Defining formula for `TauCeti.projClosedBall`. -/
theorem projClosedBall_def (c : E) (r : ℝ) (x : E) :
    projClosedBall c r x = if ‖x - c‖ ≤ r then x else c + (r / ‖x - c‖) • (x - c) := rfl

/-- Inside `Metric.closedBall c r`, `projClosedBall` acts as the identity. -/
theorem projClosedBall_of_norm_sub_le {c : E} {r : ℝ} {x : E} (hx : ‖x - c‖ ≤ r) :
    projClosedBall c r x = x := by
  rw [projClosedBall_def, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- Every point of `Metric.closedBall c r` is fixed by `projClosedBall c r`. -/
theorem projClosedBall_of_mem_closedBall {c : E} {r : ℝ} {x : E} (hx : x ∈ closedBall c r) :
    projClosedBall c r x = x :=
  projClosedBall_of_norm_sub_le (mem_closedBall_iff_norm.1 hx)

/-- Outside `Metric.closedBall c r`, `projClosedBall` rescales radially onto the sphere. -/
theorem projClosedBall_of_lt_norm_sub {c : E} {r : ℝ} {x : E} (hx : r < ‖x - c‖) :
    projClosedBall c r x = c + (r / ‖x - c‖) • (x - c) := by
  rw [projClosedBall_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)]

/-- Projecting the center `c` onto `Metric.closedBall c r` fixes `c`. -/
@[simp, grind =]
theorem projClosedBall_center (c : E) (r : ℝ) : projClosedBall c r c = c := by
  rw [projClosedBall_def]
  split_ifs <;> simp

/-- Projecting onto the zero-radius closed ball `Metric.closedBall c 0` returns `c`. -/
@[simp, grind =]
theorem projClosedBall_zero_radius (c x : E) : projClosedBall c 0 x = c := by
  rw [projClosedBall_def]
  split_ifs with hx
  · have hx0 : ‖x - c‖ = 0 := le_antisymm hx (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hx0)
  · simp

/-- For `0 ≤ r`, `projClosedBall c r x` lies in `Metric.closedBall c r`. -/
theorem mem_closedBall_projClosedBall {c : E} {r : ℝ} (hr : 0 ≤ r) (x : E) :
    projClosedBall c r x ∈ closedBall c r := by
  rw [mem_closedBall_iff_norm, projClosedBall_def]
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x - c‖ := hr.trans_lt (not_le.1 hx)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ _ hpos.ne']

/-- Distance bound `‖projClosedBall c r x - c‖ ≤ r` for `0 ≤ r`. -/
theorem norm_projClosedBall_sub_le {c : E} {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖projClosedBall c r x - c‖ ≤ r :=
  mem_closedBall_iff_norm.1 (mem_closedBall_projClosedBall hr x)

/-- For `0 ≤ r`, `projClosedBall c r x = x` if and only if `x ∈ Metric.closedBall c r`. -/
theorem projClosedBall_eq_self_iff {c : E} {r : ℝ} (hr : 0 ≤ r) {x : E} :
    projClosedBall c r x = x ↔ x ∈ closedBall c r :=
  ⟨fun h ↦ h ▸ mem_closedBall_projClosedBall hr x, projClosedBall_of_mem_closedBall⟩

/-- For `0 ≤ r`, `projClosedBall c r` is idempotent. -/
@[simp, grind =]
theorem projClosedBall_idempotent {c : E} {r : ℝ} (hr : 0 ≤ r) (x : E) :
    projClosedBall c r (projClosedBall c r x) = projClosedBall c r x :=
  projClosedBall_of_norm_sub_le (norm_projClosedBall_sub_le hr x)

/-- Continuity of `projClosedBall c r` for any radius `0 ≤ r`. -/
theorem continuous_projClosedBall (c : E) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (projClosedBall c r) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · have hzero : projClosedBall c 0 = fun _ : E ↦ c := funext (projClosedBall_zero_radius c)
    rw [hzero]
    exact continuous_const
  · have heq : projClosedBall c r = fun x : E ↦ c + (r / max r ‖x - c‖) • (x - c) := by
      ext x
      by_cases hx : ‖x - c‖ ≤ r
      · rw [projClosedBall_of_norm_sub_le hx, max_eq_left hx, div_self hrpos.ne', one_smul,
          add_sub_cancel]
      · rw [projClosedBall_of_lt_norm_sub (not_le.1 hx), max_eq_right (not_le.1 hx).le]
    rw [heq]
    have hden : Continuous fun x : E ↦ max r ‖x - c‖ := by fun_prop
    exact continuous_const.add ((continuous_const.div hden
      (fun x ↦ (hrpos.trans_le (le_max_left r _)).ne')).smul
      (continuous_id.sub continuous_const))

/-- Measurability of `projClosedBall c r` for every radius `r : ℝ`. -/
theorem measurable_projClosedBall [MeasurableSpace E] [BorelSpace E] (c : E) (r : ℝ) :
    Measurable (projClosedBall c r) := by
  by_cases hr : 0 ≤ r
  · exact (continuous_projClosedBall c hr).measurable
  · have hne : ∀ x : E, ¬ (‖x - c‖ ≤ r) := fun x hx ↦ hr ((norm_nonneg _).trans hx)
    have hcont : ContinuousOn (projClosedBall c r) {x : E | x ≠ c} := by
      have hsub : ContinuousOn (fun x : E ↦ c + (r / ‖x - c‖) • (x - c)) {x : E | x ≠ c} := by
        refine continuousOn_const.add ?_
        refine (continuousOn_const.div (continuous_norm.comp
          (continuous_id.sub continuous_const)).continuousOn ?_).smul
          (continuous_id.sub continuous_const).continuousOn
        intro x hx
        exact norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
      exact hsub.congr fun x _ ↦ projClosedBall_of_lt_norm_sub (not_le.1 (hne x))
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : projClosedBall c r ⁻¹' U =
        ({x : E | x ≠ c} ∩ projClosedBall c r ⁻¹' U) ∪ ({c} ∩ projClosedBall c r ⁻¹' U) := by
      ext x
      by_cases hxc : x = c <;> simp [hxc]
    rw [hpre]
    have hopen : IsOpen ({x : E | x ≠ c} ∩ projClosedBall c r ⁻¹' U) := by
      rw [isOpen_iff_mem_nhds]
      intro x ⟨hxc, hxU⟩
      have hcat : ContinuousAt (projClosedBall c r) x :=
        hcont.continuousAt (isOpen_ne.mem_nhds hxc)
      exact Filter.inter_mem (isOpen_ne.mem_nhds hxc) (hcat.preimage_mem_nhds (hU.mem_nhds hxU))
    refine hopen.measurableSet.union ?_
    by_cases hcU : c ∈ U
    · have hsing : {c} ∩ projClosedBall c r ⁻¹' U = {c} := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_preimage]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [h] using hcU⟩⟩
      rw [hsing]
      exact (isClosed_singleton (x := c)).measurableSet
    · have hemp : {c} ∩ projClosedBall c r ⁻¹' U = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, mem_empty_iff_false, iff_false,
          not_and]
        intro hxc
        simpa [hxc] using hcU
      rw [hemp]
      exact MeasurableSet.empty

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational inequality characterizing Euclidean closed-ball projection: for all
`y ∈ closedBall c r`, `⟪x - projClosedBall c r x, y - projClosedBall c r x⟫ ≤ 0`. -/
theorem inner_sub_projClosedBall_nonpos (c : E) (r : ℝ) (x : E) {y : E} (hy : y ∈ closedBall c r) :
    ⟪x - projClosedBall c r x, y - projClosedBall c r x⟫ ≤ 0 := by
  rw [mem_closedBall_iff_norm] at hy
  by_cases hx : ‖x - c‖ ≤ r
  · rw [projClosedBall_of_norm_sub_le hx, sub_self, inner_zero_left]
  · have hlt : r < ‖x - c‖ := not_le.1 hx
    have hr : 0 ≤ r := (norm_nonneg (y - c)).trans hy
    have hxn : 0 < ‖x - c‖ := hr.trans_lt hlt
    set p := c + (r / ‖x - c‖) • (x - c)
    rw [projClosedBall_of_lt_norm_sub hlt]
    have hxp : x - p = (1 - r / ‖x - c‖) • (x - c) := by
      dsimp only [p]
      rw [sub_smul, one_smul]
      abel
    have hcs : ⟪x - c, y - p⟫ ≤ 0 := by
      have hyp : y - p = (y - c) - (r / ‖x - c‖) • (x - c) := by dsimp only [p]; abel
      rw [hyp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, div_mul_cancel₀ _ hxn.ne']
      have hin := (real_inner_le_norm (x - c) (y - c)).trans
        (mul_le_mul_of_nonneg_left hy (norm_nonneg (x - c)))
      linarith
    rw [hxp, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 ((div_le_one hxn).2 hlt.le)) hcs

/-- Firm Pythagorean decrease for closed-ball projection: for `y ∈ closedBall c r`,
`‖projClosedBall c r x - y‖ ^ 2 + ‖x - projClosedBall c r x‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem norm_projClosedBall_sub_sq_add_norm_sq_le (c : E) (r : ℝ) (x : E) {y : E}
    (hy : y ∈ closedBall c r) :
    ‖projClosedBall c r x - y‖ ^ 2 + ‖x - projClosedBall c r x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  set p := projClosedBall c r x
  have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, p - y⟫ + ‖p - y‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (x - p) (p - y)
  have hvi : 0 ≤ ⟪x - p, p - y⟫ := by
    have hnp := inner_sub_projClosedBall_nonpos c r x hy
    rw [show y - p = -(p - y) by abel, inner_neg_right] at hnp
    linarith
  linarith

/-- Squared nonexpansiveness of `projClosedBall` toward every `y ∈ closedBall c r`. -/
theorem norm_projClosedBall_sub_sq_le (c : E) (r : ℝ) (x : E) {y : E} (hy : y ∈ closedBall c r) :
    ‖projClosedBall c r x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  linarith [norm_projClosedBall_sub_sq_add_norm_sq_le c r x hy,
    sq_nonneg ‖x - projClosedBall c r x‖]

/-- Nonexpansiveness of `projClosedBall` toward every `y ∈ closedBall c r`. -/
theorem norm_projClosedBall_sub_le_norm_sub (c : E) (r : ℝ) (x : E) {y : E}
    (hy : y ∈ closedBall c r) : ‖projClosedBall c r x - y‖ ≤ ‖x - y‖ := by
  have hsq := norm_projClosedBall_sub_sq_le c r x hy
  by_contra! hlt
  nlinarith [norm_nonneg (projClosedBall c r x - y), norm_nonneg (x - y)]

/-- Global `1`-Lipschitz nonexpansiveness of Euclidean closed-ball projection for `0 ≤ r`. -/
theorem norm_projClosedBall_sub_projClosedBall_le (c : E) {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    ‖projClosedBall c r x - projClosedBall c r y‖ ≤ ‖x - y‖ := by
  set px := projClosedBall c r x
  set py := projClosedBall c r y
  have h1 : ⟪x - px, py - px⟫ ≤ 0 :=
    inner_sub_projClosedBall_nonpos c r x (mem_closedBall_projClosedBall hr y)
  have h2 : ⟪y - py, px - py⟫ ≤ 0 :=
    inner_sub_projClosedBall_nonpos c r y (mem_closedBall_projClosedBall hr x)
  have h2' : 0 ≤ ⟪y - py, py - px⟫ := by
    rw [show py - px = -(px - py) by abel, inner_neg_right]
    linarith
  have hsum : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫ := by
    have hdiff : ⟪(x - y) - (px - py), py - px⟫ ≤ 0 := by
      rw [show (x - y) - (px - py) = (x - px) - (y - py) by abel, inner_sub_left]
      linarith
    rw [inner_sub_left, show py - px = -(px - py) by abel, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq] at hdiff
    linarith
  have hcs := hsum.trans (real_inner_le_norm (x - y) (px - py))
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hcs)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end InnerProduct

end ProjClosedBall

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half the squared norm `x ↦ ‖x‖ ^ 2 / 2` has `1`-Lipschitz gradient `id`. -/
theorem hasLipschitzGrad_half_norm_sq :
    HasLipschitzGrad 1 (fun x : E ↦ ‖x‖ ^ 2 / 2) id := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasFDerivAt (fun y : E ↦ (2 : ℝ)⁻¹ • ‖y‖ ^ 2) ((2 : ℝ)⁻¹ • (2 • innerSL ℝ x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (2 : ℝ)⁻¹
    have hd' : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / 2) ((2 : ℝ)⁻¹ • (2 • innerSL ℝ x)) x := by
      convert hd using 1
      ext y
      simp [div_eq_inv_mul]
    refine hd'.congr_fderiv ?_
    ext v
    simp [nsmul_eq_mul]
  · simp

/-- Sharpness witness: on any nontrivial inner product space, `x ↦ ‖x‖ ^ 2 / 2` with gradient
`id` does not have `L`-Lipschitz gradient for any `L < 1`. -/
theorem not_hasLipschitzGrad_half_norm_sq_of_lt [Nontrivial E] {L : ℝ} (hL : L < 1) :
    ¬ HasLipschitzGrad L (fun x : E ↦ ‖x‖ ^ 2 / 2) id := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hlip := h.lipschitz v 0
  simp only [id_eq, sub_zero] at hlip
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith

end Witnesses

end TauCeti

end
