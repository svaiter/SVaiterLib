/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/FirstOrder/PolyakStepsize.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/FirstOrder/PolyakStepsize.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Polyak Subgradient and Stochastic Polyak Step-Sizes

Given a real-valued objective `f : H → ℝ` and a target value `f_star : ℝ` on a real inner product
space `H`, Polyak's step-size `γ * (f x - f_star) / ‖g‖ ^ 2` chooses the subgradient step length
directly from the current optimality gap and subgradient norm. Together with its stochastic capped
counterpart `spsStepsize` introduced by Loizou, Vaswani, Laradji, and Lacoste-Julien, this module
develops deterministic and stochastic Polyak step-size convergence theory on canonical `Mathlib` and
`TauCeti` inner-product and subdifferential carriers.

## Main declarations

* `TauCeti.polyakStepsize`, `TauCeti.polyakStep`, `TauCeti.polyakIter`: relaxed deterministic Polyak
  step-size, single-step update, and iterate sequence.
* `TauCeti.norm_sub_smul_sub_sq`, `TauCeti.norm_polyakStep_sub_sq_eq`,
  `TauCeti.norm_polyakStep_sub_sq_le`, `TauCeti.norm_polyakStep_sub_le`: exact inner-product
  expansion, unconditional subdifferential Fejér decrease, and Fejér monotonicity.
* `TauCeti.sum_sub_sq_div_norm_sq_le`, `TauCeti.exists_lt_and_sub_le_of_polyakIter`,
  `TauCeti.norm_polyakIter_sub_sq_le_of_error_bound`,
  `TauCeti.norm_polyakIter_sub_sq_le_of_quad_growth`: telescoping sum, `O(1 / √K)` best-iterate
  suboptimality under bounded subgradients, and linear contraction under quadratic sharpness.
* `TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound`,
  `TauCeti.apply_le_add_inner_add_div_norm_sq_of_hasGradientAt`,
  `TauCeti.norm_sq_le_two_mul_sub_of_hasGradientAt`: gradient self-bounding inequality
  `‖g‖ ^ 2 ≤ 2 * L * (f x - f_star)` and Polyak step-size lower bound `γ / (2 * L)`.
* `TauCeti.spsUncappedStepsize`, `TauCeti.spsStepsize`, `TauCeti.spsStep`,
  `TauCeti.norm_spsStep_sub_sq_le`, `TauCeti.min_mul_sub_le_spsStepsize_mul_sub`,
  `TauCeti.norm_spsStep_sub_sq_le_of_smooth`, `TauCeti.sum_mul_norm_spsStep_sub_sq_le`,
  `TauCeti.pmf_sum_norm_spsStep_sub_sq_le`: Loizou et al. Stochastic Polyak Step-Size, one-step
  convex decrease, smooth step lower bound, and `Finset`/`PMF` expected Fejér descent.
* `TauCeti.polyakStep_norm_sq_at_two`, `TauCeti.polyakIter_norm_sq_at_one`,
  `TauCeti.exists_nontrivial_polyakIter_contraction`,
  `TauCeti.exists_nontrivial_polyakStep_fejer_failure`,
  `TauCeti.exists_euclidean_fin2_sps_witness`: concrete non-vacuity and sharpness witnesses on
  nontrivial inner product spaces and `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Deterministic Polyak step-size, step operator, and iterate sequence -/

section PolyakDefs

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Relaxed deterministic Polyak step-size `γ * (f x - f_star) / ‖g‖ ^ 2` (equal to `0` when
`‖g‖ = 0` via totalized real division). -/
def polyakStepsize (γ f_star : ℝ) (f : H → ℝ) (g : H) (x : H) : ℝ :=
  γ * (f x - f_star) / ‖g‖ ^ 2

/-- Defining formula for `TauCeti.polyakStepsize`. -/
theorem polyakStepsize_def (γ f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    polyakStepsize γ f_star f g x = γ * (f x - f_star) / ‖g‖ ^ 2 := rfl

@[simp, grind =] theorem polyakStepsize_zero_grad (γ f_star : ℝ) (f : H → ℝ) (x : H) :
    polyakStepsize γ f_star f 0 x = 0 := by
  simp [polyakStepsize_def]

@[simp, grind =] theorem polyakStepsize_zero_relax (f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    polyakStepsize 0 f_star f g x = 0 := by
  simp [polyakStepsize_def]

/-- When `f x = f_star`, the Polyak step-size vanishes. -/
theorem polyakStepsize_of_eq (γ : ℝ) {f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hx : f x = f_star) : polyakStepsize γ f_star f g x = 0 := by
  simp [polyakStepsize_def, hx]

/-- Nonnegativity of `polyakStepsize` when `0 ≤ γ` and `f_star ≤ f x`. -/
theorem polyakStepsize_nonneg {γ f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hγ : 0 ≤ γ) (hfx : f_star ≤ f x) : 0 ≤ polyakStepsize γ f_star f g x :=
  div_nonneg (mul_nonneg hγ (sub_nonneg.2 hfx)) (sq_nonneg ‖g‖)

/-- On a normed group, `0 < polyakStepsize γ f_star f g x` for `0 < γ` and `g ≠ 0` iff
`f_star < f x`. -/
theorem polyakStepsize_pos_iff {E : Type*} [NormedAddCommGroup E] {γ f_star : ℝ} {f : E → ℝ}
    {g : E} {x : E} (hγ : 0 < γ) (hg : g ≠ 0) :
    0 < polyakStepsize γ f_star f g x ↔ f_star < f x := by
  rw [polyakStepsize_def, div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.2 hg)),
    mul_pos_iff_of_pos_left hγ, sub_pos]

/-- Cancellation `polyakStepsize γ f_star f g x * ‖g‖ ^ 2 = γ * (f x - f_star)` when `‖g‖ ≠ 0`. -/
theorem polyakStepsize_mul_norm_sq_of_norm_ne_zero (γ f_star : ℝ) (f : H → ℝ) {g : H} (x : H)
    (hg : ‖g‖ ≠ 0) : polyakStepsize γ f_star f g x * ‖g‖ ^ 2 = γ * (f x - f_star) :=
  div_mul_cancel₀ _ (pow_ne_zero 2 hg)

/-- Cancellation `polyakStepsize γ f_star f g x * ‖g‖ ^ 2 = γ * (f x - f_star)` on a normed group
when `g ≠ 0`. -/
theorem polyakStepsize_mul_norm_sq {E : Type*} [NormedAddCommGroup E] (γ f_star : ℝ) (f : E → ℝ)
    {g : E} (x : E) (hg : g ≠ 0) :
    polyakStepsize γ f_star f g x * ‖g‖ ^ 2 = γ * (f x - f_star) :=
  polyakStepsize_mul_norm_sq_of_norm_ne_zero γ f_star f x (norm_ne_zero_iff.2 hg)

variable [NormedSpace ℝ H]

/-- Single-step Polyak subgradient update `x - polyakStepsize γ f_star f g x • g`. -/
def polyakStep (γ f_star : ℝ) (f : H → ℝ) (g : H) (x : H) : H :=
  x - polyakStepsize γ f_star f g x • g

/-- Defining formula for `TauCeti.polyakStep`. -/
theorem polyakStep_def (γ f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    polyakStep γ f_star f g x = x - polyakStepsize γ f_star f g x • g := rfl

@[simp, grind =] theorem polyakStep_zero_grad (γ f_star : ℝ) (f : H → ℝ) (x : H) :
    polyakStep γ f_star f 0 x = x := by
  simp [polyakStep_def]

@[simp, grind =] theorem polyakStep_zero_relax (f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    polyakStep 0 f_star f g x = x := by
  simp [polyakStep_def]

/-- When `f x = f_star`, `polyakStep` leaves `x` fixed. -/
theorem polyakStep_of_eq (γ : ℝ) {f_star : ℝ} {f : H → ℝ} (g : H) {x : H} (hx : f x = f_star) :
    polyakStep γ f_star f g x = x := by
  rw [polyakStep_def, polyakStepsize_of_eq γ g hx, zero_smul, sub_zero]

/-- Polyak subgradient iterate sequence `x_{k + 1} = polyakStep γ f_star f (G x_k) x_k`
from `x₀`. -/
def polyakIter (γ f_star : ℝ) (f : H → ℝ) (G : H → H) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun _ x ↦ polyakStep γ f_star f (G x) x

/-- Defining formula for `TauCeti.polyakIter`. -/
theorem polyakIter_def (γ f_star : ℝ) (f : H → ℝ) (G : H → H) (x₀ : H) (k : ℕ) :
    polyakIter γ f_star f G x₀ k =
      Nat.rec x₀ (fun _ x ↦ polyakStep γ f_star f (G x) x) k := rfl

@[simp, grind =] theorem polyakIter_zero (γ f_star : ℝ) (f : H → ℝ) (G : H → H) (x₀ : H) :
    polyakIter γ f_star f G x₀ 0 = x₀ := rfl

@[simp, grind =] theorem polyakIter_succ (γ f_star : ℝ) (f : H → ℝ) (G : H → H) (x₀ : H) (k : ℕ) :
    polyakIter γ f_star f G x₀ (k + 1) =
      polyakStep γ f_star f (G (polyakIter γ f_star f G x₀ k)) (polyakIter γ f_star f G x₀ k) :=
  rfl

/-- With relaxation parameter `γ = 0`, `polyakIter` remains fixed at `x₀`. -/
@[simp, grind =] theorem polyakIter_zero_relax (f_star : ℝ) (f : H → ℝ) (G : H → H) (x₀ : H)
    (k : ℕ) : polyakIter 0 f_star f G x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- With the zero subgradient oracle `G = 0`, `polyakIter` remains fixed at `x₀`. -/
@[simp, grind =] theorem polyakIter_zero_grad (γ f_star : ℝ) (f : H → ℝ) (x₀ : H) (k : ℕ) :
    polyakIter γ f_star f 0 x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Starting `polyakIter` at a point `x₀` with `f x₀ = f_star` yields the constant sequence
`x₀`. -/
theorem polyakIter_of_eq (γ : ℝ) {f_star : ℝ} {f : H → ℝ} (G : H → H) {x₀ : H}
    (hx₀ : f x₀ = f_star) (k : ℕ) : polyakIter γ f_star f G x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyakIter_succ, ih, polyakStep_of_eq γ (G x₀) hx₀]

/-- Equivalence between `polyakIter` and `Function.iterate` of the single-step Polyak map. -/
theorem polyakIter_eq_iterate (γ f_star : ℝ) (f : H → ℝ) (G : H → H) (x₀ : H) (k : ℕ) :
    polyakIter γ f_star f G x₀ k = (fun x ↦ polyakStep γ f_star f (G x) x)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyakIter_succ, Function.iterate_succ_apply', ih]

end PolyakDefs

/-! ### Exact inner-product expansion and Polyak subgradient convergence theorems -/

section PolyakFejer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact real inner-product expansion of a one-step linear displacement `x - α • g` relative to a
reference point `z`. -/
theorem norm_sub_smul_sub_sq (x z g : H) (α : ℝ) :
    ‖x - α • g - z‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * α * ⟪g, x - z⟫ + α ^ 2 * ‖g‖ ^ 2 := by
  have hrew : x - α • g - z = (x - z) - α • g := by abel
  rw [hrew, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - z) g, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Exact squared-distance identity after a single `polyakStep` when `g ≠ 0`. -/
theorem norm_polyakStep_sub_sq_eq (γ f_star : ℝ) (f : H → ℝ) {g : H} (x z : H) (hg : g ≠ 0) :
    ‖polyakStep γ f_star f g x - z‖ ^ 2 =
      ‖x - z‖ ^ 2 - 2 * (γ * (f x - f_star) / ‖g‖ ^ 2) * ⟪g, x - z⟫ +
        γ ^ 2 * (f x - f_star) ^ 2 / ‖g‖ ^ 2 := by
  have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
  rw [polyakStep_def, norm_sub_smul_sub_sq, polyakStepsize_def]
  have hsq : (γ * (f x - f_star) / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 =
      γ ^ 2 * (f x - f_star) ^ 2 / ‖g‖ ^ 2 := by
    field_simp
  rw [hsq]

private lemma sub_le_inner_of_mem_subdifferential {f : H → ℝ} {g x z : H}
    (hg : g ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    f x - f z ≤ ⟪g, x - z⟫ := by
  have hsub := (mem_subdifferential_coe_iff (innerₗ H) f).1 hg z
  rw [innerₗ_apply_apply, show z - x = -(x - z) by abel, inner_neg_left, real_inner_comm] at hsub
  linarith

/-- **Unconditional Polyak subgradient Fejér decrease:** for any subgradient `g ∈ ∂f(x)` with
`f z ≤ f_star ≤ f x` and `0 ≤ γ`, both when `g ≠ 0` and when `g = 0`,
`‖polyakStep γ f_star f g x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - γ * (2 - γ) * (f x - f_star) ^ 2 / ‖g‖ ^ 2`. -/
theorem norm_polyakStep_sub_sq_le {γ f_star : ℝ} {f : H → ℝ} {g x z : H}
    (hγ : 0 ≤ γ) (hg : g ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star) (hfx : f_star ≤ f x) :
    ‖polyakStep γ f_star f g x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - γ * (2 - γ) * (f x - f_star) ^ 2 / ‖g‖ ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg_ne
  · simp
  · rw [norm_polyakStep_sub_sq_eq γ f_star f x z hg_ne]
    have hinner : f x - f_star ≤ ⟪g, x - z⟫ :=
      (by linarith : f x - f_star ≤ f x - f z).trans (sub_le_inner_of_mem_subdifferential hg)
    have hα : 0 ≤ γ * (f x - f_star) / ‖g‖ ^ 2 :=
      div_nonneg (mul_nonneg hγ (sub_nonneg.2 hfx)) (sq_nonneg ‖g‖)
    have hmul : 2 * (γ * (f x - f_star) / ‖g‖ ^ 2) * (f x - f_star) ≤
        2 * (γ * (f x - f_star) / ‖g‖ ^ 2) * ⟪g, x - z⟫ :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hα)
    have halg : 2 * (γ * (f x - f_star) / ‖g‖ ^ 2) * (f x - f_star) -
        γ ^ 2 * (f x - f_star) ^ 2 / ‖g‖ ^ 2 =
        γ * (2 - γ) * (f x - f_star) ^ 2 / ‖g‖ ^ 2 := by ring
    linarith

/-- **Fejér monotonicity** of `polyakStep` for `0 ≤ γ ≤ 2`. -/
theorem norm_polyakStep_sub_le {γ f_star : ℝ} {f : H → ℝ} {g x z : H}
    (hγ₀ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    (hg : g ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star) (hfx : f_star ≤ f x) :
    ‖polyakStep γ f_star f g x - z‖ ≤ ‖x - z‖ := by
  have hdrop : 0 ≤ γ * (2 - γ) * (f x - f_star) ^ 2 / ‖g‖ ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hγ₀ (sub_nonneg.2 hγ₂)) (sq_nonneg _)) (sq_nonneg _)
  have hsq : ‖polyakStep γ f_star f g x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
    (norm_polyakStep_sub_sq_le hγ₀ hg hz hfx).trans (sub_le_self _ hdrop)
  by_contra! hlt
  nlinarith [norm_nonneg (polyakStep γ f_star f g x - z), norm_nonneg (x - z)]

/-- **Telescoping sum across `K` steps of `polyakIter`:**
`γ * (2 - γ) * ∑ k ∈ range K, (f x_k - f_star) ^ 2 / ‖G x_k‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 - ‖x_K - z‖ ^ 2`. -/
theorem sum_sub_sq_div_norm_sq_le {γ f_star : ℝ} {f : H → ℝ} {G : H → H} {x₀ z : H} {K : ℕ}
    (hγ : 0 ≤ γ)
    (hG : ∀ k < K,
      G (polyakIter γ f_star f G x₀ k) ∈
        subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) (polyakIter γ f_star f G x₀ k))
    (hz : f z ≤ f_star)
    (hfx : ∀ k < K, f_star ≤ f (polyakIter γ f_star f G x₀ k)) :
    γ * (2 - γ) *
        (∑ k ∈ Finset.range K,
          (f (polyakIter γ f_star f G x₀ k) - f_star) ^ 2 /
            ‖G (polyakIter γ f_star f G x₀ k)‖ ^ 2) ≤
      ‖x₀ - z‖ ^ 2 - ‖polyakIter γ f_star f G x₀ K - z‖ ^ 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, polyakIter_succ]
    have ih' := ih (fun j hj ↦ hG j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hfx j (Nat.lt_succ_of_lt hj))
    have hstep := norm_polyakStep_sub_sq_le hγ (hG k (Nat.lt_succ_self k)) hz
      (hfx k (Nat.lt_succ_self k))
    have hdiv : γ * (2 - γ) *
        ((f (polyakIter γ f_star f G x₀ k) - f_star) ^ 2 /
          ‖G (polyakIter γ f_star f G x₀ k)‖ ^ 2) =
        γ * (2 - γ) * (f (polyakIter γ f_star f G x₀ k) - f_star) ^ 2 /
          ‖G (polyakIter γ f_star f G x₀ k)‖ ^ 2 := by ring
    linarith

/-- **$O(1 / \sqrt{K})$ best-iterate suboptimality of Polyak's subgradient method** for `0 < K`,
`0 < γ < 2`, and `B`-bounded subgradients `‖G x_k‖ ≤ B`. -/
theorem exists_lt_and_sub_le_of_polyakIter {γ f_star B : ℝ} {f : H → ℝ} {G : H → H} {x₀ z : H}
    {K : ℕ} (hK : 0 < K) (hγ₀ : 0 < γ) (hγ₂ : γ < 2)
    (hG : ∀ k < K,
      G (polyakIter γ f_star f G x₀ k) ∈
        subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) (polyakIter γ f_star f G x₀ k))
    (hz : f z ≤ f_star)
    (hfx : ∀ k < K, f_star ≤ f (polyakIter γ f_star f G x₀ k))
    (hB : ∀ k < K, ‖G (polyakIter γ f_star f G x₀ k)‖ ≤ B) :
    ∃ k < K,
      f (polyakIter γ f_star f G x₀ k) - f_star ≤
        B * ‖x₀ - z‖ / Real.sqrt (γ * (2 - γ) * K) := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 hK)
  have hden_pos : 0 < γ * (2 - γ) * K :=
    mul_pos (mul_pos hγ₀ (sub_pos.2 hγ₂)) (Nat.cast_pos.2 hK)
  have hrhs_nonneg : 0 ≤ B * ‖x₀ - z‖ / Real.sqrt (γ * (2 - γ) * K) :=
    div_nonneg (mul_nonneg hB₀ (norm_nonneg _)) (Real.sqrt_nonneg _)
  by_cases hzero : ∃ k < K, G (polyakIter γ f_star f G x₀ k) = 0
  · obtain ⟨k, hk, hgk⟩ := hzero
    refine ⟨k, hk, ?_⟩
    have hle := sub_le_inner_of_mem_subdifferential (z := z) (hG k hk)
    rw [hgk, inner_zero_left] at hle
    exact (by linarith : f (polyakIter γ f_star f G x₀ k) - f_star ≤ 0).trans hrhs_nonneg
  · push Not at hzero
    have hB_pos : 0 < B := (norm_pos_iff.2 (hzero 0 hK)).trans_le (hB 0 hK)
    obtain ⟨kMin, hkMin_mem, hkMin⟩ := Finset.exists_min_image (Finset.range K)
      (fun k ↦ f (polyakIter γ f_star f G x₀ k) - f_star) (Finset.nonempty_range_iff.2 hK.ne')
    have hkMin_lt : kMin < K := Finset.mem_range.1 hkMin_mem
    refine ⟨kMin, hkMin_lt, ?_⟩
    set m := f (polyakIter γ f_star f G x₀ kMin) - f_star
    have hm_nonneg : 0 ≤ m := sub_nonneg.2 (hfx kMin hkMin_lt)
    have hsum_low : (K : ℝ) * (m ^ 2 / B ^ 2) ≤
        ∑ k ∈ Finset.range K,
          (f (polyakIter γ f_star f G x₀ k) - f_star) ^ 2 /
            ‖G (polyakIter γ f_star f G x₀ k)‖ ^ 2 := by
      have hconst : ∑ _k ∈ Finset.range K, m ^ 2 / B ^ 2 = (K : ℝ) * (m ^ 2 / B ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← hconst]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < K := Finset.mem_range.1 hk
      have hgk_pos : 0 < ‖G (polyakIter γ f_star f G x₀ k)‖ := norm_pos_iff.2 (hzero k hk_lt)
      have hnum : m ^ 2 ≤ (f (polyakIter γ f_star f G x₀ k) - f_star) ^ 2 :=
        pow_le_pow_left₀ hm_nonneg (hkMin k hk) 2
      have hden : ‖G (polyakIter γ f_star f G x₀ k)‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ hgk_pos.le (hB k hk_lt) 2
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg B)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hgk_pos) hden)
    have htel := (sum_sub_sq_div_norm_sq_le hγ₀.le hG hz hfx).trans
      (sub_le_self _ (sq_nonneg _))
    have hcomb : γ * (2 - γ) * ((K : ℝ) * (m ^ 2 / B ^ 2)) ≤ ‖x₀ - z‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum_low (mul_nonneg hγ₀.le (sub_pos.2 hγ₂).le)).trans htel
    have hm_sq : m ^ 2 ≤ (B * ‖x₀ - z‖ / Real.sqrt (γ * (2 - γ) * K)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hden_pos.le, le_div_iff₀ hden_pos]
      have hmulB := mul_le_mul_of_nonneg_right hcomb (sq_nonneg B)
      have hsimp : γ * (2 - γ) * ((K : ℝ) * (m ^ 2 / B ^ 2)) * B ^ 2 =
          m ^ 2 * (γ * (2 - γ) * K) := by
        have hB_ne : B ^ 2 ≠ 0 := pow_ne_zero 2 hB_pos.ne'
        field_simp
      linarith
    by_contra! hgt
    nlinarith

/-- **Linear iterate contraction of Polyak's subgradient method under sharp error bound**
`τ * ‖G x‖ * ‖x - z‖ ≤ f x - f_star` (with `G x = 0 → x = z`, `0 ≤ γ ≤ 2`, `0 ≤ τ`). -/
theorem norm_polyakIter_sub_sq_le_of_error_bound {γ f_star τ : ℝ} {f : H → ℝ} {G : H → H}
    {z : H} (hγ₀ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hτ : 0 ≤ τ)
    (hG : ∀ x, G x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star) (hfx : ∀ x, f_star ≤ f x)
    (hzero : ∀ x, G x = 0 → x = z)
    (herr : ∀ x, τ * ‖G x‖ * ‖x - z‖ ≤ f x - f_star) (x₀ : H) (k : ℕ) :
    ‖polyakIter γ f_star f G x₀ k - z‖ ^ 2 ≤
      (1 - γ * (2 - γ) * τ ^ 2) ^ k * ‖x₀ - z‖ ^ 2 := by
  have hone : ∀ x, ‖polyakStep γ f_star f (G x) x - z‖ ^ 2 ≤
      (1 - γ * (2 - γ) * τ ^ 2) * ‖x - z‖ ^ 2 := fun x ↦ by
    rcases eq_or_ne (G x) 0 with hgx | hgx
    · rw [hzero x hgx, polyakStep_of_eq γ _ (le_antisymm hz (hfx z)), sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero]
    · have hgn : 0 < ‖G x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgx)
      have hsq : (τ * ‖G x‖ * ‖x - z‖) ^ 2 ≤ (f x - f_star) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (herr x) 2
      have hdiv : τ ^ 2 * ‖x - z‖ ^ 2 ≤ (f x - f_star) ^ 2 / ‖G x‖ ^ 2 := by
        rw [le_div_iff₀ hgn]; linarith [show (τ * ‖G x‖ * ‖x - z‖) ^ 2 =
          τ ^ 2 * ‖x - z‖ ^ 2 * ‖G x‖ ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hγ₀ (sub_nonneg.2 hγ₂))
      have hstep := norm_polyakStep_sub_sq_le hγ₀ (hG x) hz (hfx x)
      have hrw : γ * (2 - γ) * ((f x - f_star) ^ 2 / ‖G x‖ ^ 2) =
          γ * (2 - γ) * (f x - f_star) ^ 2 / ‖G x‖ ^ 2 := by ring
      linarith
  rcases eq_or_ne x₀ z with rfl | hx₀
  · have hfix : ∀ n, polyakIter γ f_star f G x₀ n = x₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [polyakIter_succ, ih, polyakStep_of_eq γ _ (le_antisymm hz (hfx x₀))]
    simp [hfix k]
  · have hx₀_pos : 0 < ‖x₀ - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx₀))
    have hfac_nonneg : 0 ≤ 1 - γ * (2 - γ) * τ ^ 2 :=
      nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hone x₀)) hx₀_pos
    induction k with
    | zero => simp
    | succ n ih =>
      rw [polyakIter_succ, pow_succ' _ n, mul_assoc]
      exact (hone _).trans (mul_le_mul_of_nonneg_left ih hfac_nonneg)

/-- **Linear iterate contraction under `(μ, L)` quadratic growth and linear subgradient growth:**
when `μ * ‖x - z‖ ^ 2 ≤ f x - f_star` and `‖G x‖ ≤ L * ‖x - z‖` (`0 < μ`, `0 < L`, `0 ≤ γ ≤ 2`),
stationarity `G x = 0 → x = z` holds automatically and contraction holds with `τ = μ / L`. -/
theorem norm_polyakIter_sub_sq_le_of_quad_growth {γ f_star μ L : ℝ} {f : H → ℝ} {G : H → H}
    {z : H} (hγ₀ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hμ : 0 < μ) (hL : 0 < L)
    (hG : ∀ x, G x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star)
    (hquad : ∀ x, μ * ‖x - z‖ ^ 2 ≤ f x - f_star)
    (hlip : ∀ x, ‖G x‖ ≤ L * ‖x - z‖) (x₀ : H) (k : ℕ) :
    ‖polyakIter γ f_star f G x₀ k - z‖ ^ 2 ≤
      (1 - γ * (2 - γ) * (μ / L) ^ 2) ^ k * ‖x₀ - z‖ ^ 2 := by
  refine norm_polyakIter_sub_sq_le_of_error_bound hγ₀ hγ₂ (div_nonneg hμ.le hL.le) hG hz
    (fun x ↦ by linarith [hquad x, mul_nonneg hμ.le (sq_nonneg ‖x - z‖)]) (fun x hgx ↦ ?_)
    (fun x ↦ ?_) x₀ k
  · have hle := sub_le_inner_of_mem_subdifferential (z := z) (hG x)
    rw [hgx, inner_zero_left] at hle
    have hsq_nonpos : ‖x - z‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right ((hquad x).trans (by linarith)) hμ
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - z)]))
  · calc (μ / L) * ‖G x‖ * ‖x - z‖
        ≤ (μ / L) * (L * ‖x - z‖) * ‖x - z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlip x) (div_nonneg hμ.le hL.le)) (norm_nonneg _)
      _ = μ * ‖x - z‖ ^ 2 := by have := hL.ne'; field_simp
      _ ≤ f x - f_star := hquad x

end PolyakFejer

/-! ### Smooth $L$-self-bounding inequality and gradient bridge -/

section SmoothSelfBounding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Self-bounding gradient inequality from quadratic upper bound:** if `0 < L`,
`∀ y, f y ≤ f x + ⟪g, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`, and `∀ y, f_star ≤ f y`, then
`‖g‖ ^ 2 ≤ 2 * L * (f x - f_star)`. -/
theorem norm_sq_le_two_mul_sub_of_quad_upper_bound {L f_star : ℝ} {f : H → ℝ} {g x : H}
    (hL : 0 < L)
    (hsmooth : ∀ y : H, f y ≤ f x + ⟪g, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hlow : ∀ y : H, f_star ≤ f y) :
    ‖g‖ ^ 2 ≤ 2 * L * (f x - f_star) := by
  have hy := (hlow (x - L⁻¹ • g)).trans (hsmooth (x - L⁻¹ • g))
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (mul_pos two_pos hL).le
  have hrhs : 2 * L * (f x + -(L⁻¹ * ‖g‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖g‖ ^ 2)) =
      2 * L * f x - ‖g‖ ^ 2 := by
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
    ring
  linarith

/-- Under the hypotheses of `norm_sq_le_two_mul_sub_of_quad_upper_bound` with `g ≠ 0`,
`(2 * L)⁻¹ ≤ (f x - f_star) / ‖g‖ ^ 2`. -/
theorem inv_two_mul_le_div_norm_sq_of_quad_upper_bound {L f_star : ℝ} {f : H → ℝ} {g x : H}
    (hL : 0 < L)
    (hsmooth : ∀ y : H, f y ≤ f x + ⟪g, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hlow : ∀ y : H, f_star ≤ f y) (hg : g ≠ 0) :
    (2 * L)⁻¹ ≤ (f x - f_star) / ‖g‖ ^ 2 := by
  have hself := norm_sq_le_two_mul_sub_of_quad_upper_bound hL hsmooth hlow
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
  rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos two_pos hL) hgn]
  linarith

/-- Under the hypotheses of `norm_sq_le_two_mul_sub_of_quad_upper_bound` with `0 ≤ γ` and `g ≠ 0`,
`γ / (2 * L) ≤ polyakStepsize γ f_star f g x`. -/
theorem div_two_mul_le_polyakStepsize_of_quad_upper_bound {γ L f_star : ℝ} {f : H → ℝ} {g x : H}
    (hγ : 0 ≤ γ) (hL : 0 < L)
    (hsmooth : ∀ y : H, f y ≤ f x + ⟪g, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hlow : ∀ y : H, f_star ≤ f y) (hg : g ≠ 0) :
    γ / (2 * L) ≤ polyakStepsize γ f_star f g x := by
  rw [div_eq_mul_inv, polyakStepsize_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (inv_two_mul_le_div_norm_sq_of_quad_upper_bound hL hsmooth hlow hg) hγ

variable [CompleteSpace H]

/-- **Quadratic upper bound from Lipschitz `HasGradientAt`:** on a Hilbert space `H`, if
`∀ y, HasGradientAt f (G y) y` and `LipschitzWith L G`, then
`f y ≤ f x + ⟪G x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2` for all `x y : H`. -/
theorem apply_le_add_inner_add_div_norm_sq_of_hasGradientAt {f : H → ℝ} {G : H → H} {L : ℝ≥0}
    (hf : ∀ y, HasGradientAt f (G y) y) (hG : LipschitzWith L G) (x y : H) :
    f y ≤ f x + ⟪G x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪G x, y - x⟫ + (L : ℝ) * ‖y - x‖ ^ 2 * (t * t / 2)
  have hφ : ∀ t : ℝ, HasDerivAt φ ⟪G (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t := fun t ↦ by
    have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) t
      (hf (AffineMap.lineMap (k := ℝ) x y t)).hasFDerivAt AffineMap.hasDerivAt_lineMap
    rwa [InnerProductSpace.toDual_apply_apply] at hd
  have hB : ∀ t : ℝ, HasDerivAt B (⟪G x, y - x⟫ + (L : ℝ) * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪G x, y - x⟫; rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul ((L : ℝ) * ‖y - x‖ ^ 2)
    rw [show (L : ℝ) * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) =
      (L : ℝ) * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪G (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤
        ⟪G x, y - x⟫ + (L : ℝ) * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (G (AffineMap.lineMap (k := ℝ) x y t) - G x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip : ‖G (AffineMap.lineMap (k := ℝ) x y t) - G x‖ ≤
        (L : ℝ) * ‖AffineMap.lineMap (k := ℝ) x y t - x‖ := by
      simpa only [dist_eq_norm] using hG.dist_le_mul (AffineMap.lineMap (k := ℝ) x y t) x
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪G x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [hφ1, hB1] at hle

/-- **Smooth gradient self-bounding bridge:** if `0 < L`, `∀ y, HasGradientAt f (G y) y`,
`LipschitzWith L G`, and `∀ y, f_star ≤ f y`, then `‖G x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f_star)` and
(when `0 ≤ γ` and `G x ≠ 0`) `γ / (2 * (L : ℝ)) ≤ polyakStepsize γ f_star f (G x) x`. -/
theorem norm_sq_le_two_mul_sub_of_hasGradientAt {f : H → ℝ} {G : H → H} {L : ℝ≥0} {f_star : ℝ}
    (hL : 0 < L) (hf : ∀ y, HasGradientAt f (G y) y) (hG : LipschitzWith L G)
    (hlow : ∀ y, f_star ≤ f y) (x : H) :
    ‖G x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f_star) ∧
      (∀ γ : ℝ, 0 ≤ γ → G x ≠ 0 →
        γ / (2 * (L : ℝ)) ≤ polyakStepsize γ f_star f (G x) x) :=
  ⟨norm_sq_le_two_mul_sub_of_quad_upper_bound (NNReal.coe_pos.2 hL)
      (apply_le_add_inner_add_div_norm_sq_of_hasGradientAt hf hG x) hlow,
    fun _ hγ hgx ↦ div_two_mul_le_polyakStepsize_of_quad_upper_bound hγ (NNReal.coe_pos.2 hL)
      (apply_le_add_inner_add_div_norm_sq_of_hasGradientAt hf hG x) hlow hgx⟩

end SmoothSelfBounding

/-! ### Stochastic Polyak Step-Size (Loizou–Vaswani–Laradji–Lacoste-Julien) -/

section SPSDefs

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Uncapped Stochastic Polyak Step-Size `(f x - f_star) / (c * ‖g‖ ^ 2)`. -/
def spsUncappedStepsize (c f_star : ℝ) (f : H → ℝ) (g : H) (x : H) : ℝ :=
  (f x - f_star) / (c * ‖g‖ ^ 2)

/-- Defining formula for `TauCeti.spsUncappedStepsize`. -/
theorem spsUncappedStepsize_def (c f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    spsUncappedStepsize c f_star f g x = (f x - f_star) / (c * ‖g‖ ^ 2) := rfl

@[simp, grind =] theorem spsUncappedStepsize_zero_grad (c f_star : ℝ) (f : H → ℝ) (x : H) :
    spsUncappedStepsize c f_star f 0 x = 0 := by
  simp [spsUncappedStepsize_def]

@[simp, grind =] theorem spsUncappedStepsize_zero_scale (f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    spsUncappedStepsize 0 f_star f g x = 0 := by
  simp [spsUncappedStepsize_def]

/-- When `f x = f_star`, the uncapped SPS step-size vanishes. -/
theorem spsUncappedStepsize_of_eq (c : ℝ) {f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hx : f x = f_star) : spsUncappedStepsize c f_star f g x = 0 := by
  simp [spsUncappedStepsize_def, hx]

/-- Connection between `spsUncappedStepsize` and `polyakStepsize` with `γ = c⁻¹`. -/
theorem spsUncappedStepsize_eq_polyakStepsize (c f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    spsUncappedStepsize c f_star f g x = polyakStepsize c⁻¹ f_star f g x := by
  rw [spsUncappedStepsize_def, polyakStepsize_def, inv_mul_eq_div, div_div]

/-- Nonnegativity of `spsUncappedStepsize` when `0 ≤ c` and `f_star ≤ f x`. -/
theorem spsUncappedStepsize_nonneg {c f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hc : 0 ≤ c) (hfx : f_star ≤ f x) : 0 ≤ spsUncappedStepsize c f_star f g x :=
  div_nonneg (sub_nonneg.2 hfx) (mul_nonneg hc (sq_nonneg ‖g‖))

/-- Capped Stochastic Polyak Step-Size `min ((f x - f_star) / (c * ‖g‖ ^ 2)) γ_b`, guarded to equal
`0` whenever `g = 0`. -/
def spsStepsize (c γ_b f_star : ℝ) (f : H → ℝ) (g : H) (x : H) : ℝ := by
  classical
  exact if g = 0 then 0 else min (spsUncappedStepsize c f_star f g x) γ_b

/-- Defining formula for `TauCeti.spsStepsize`. -/
theorem spsStepsize_def (c γ_b f_star : ℝ) (f : H → ℝ) (g : H) [Decidable (g = 0)] (x : H) :
    spsStepsize c γ_b f_star f g x =
      if g = 0 then 0 else min (spsUncappedStepsize c f_star f g x) γ_b := by
  unfold spsStepsize
  congr

@[simp, grind =] theorem spsStepsize_zero_grad (c γ_b f_star : ℝ) (f : H → ℝ) (x : H) :
    spsStepsize c γ_b f_star f 0 x = 0 := by
  classical simp [spsStepsize_def]

/-- Evaluation of `spsStepsize` when `g ≠ 0`. -/
theorem spsStepsize_of_ne_zero (c γ_b f_star : ℝ) (f : H → ℝ) {g : H} (x : H) (hg : g ≠ 0) :
    spsStepsize c γ_b f_star f g x = min (spsUncappedStepsize c f_star f g x) γ_b := by
  classical simp [spsStepsize_def, hg]

/-- When `0 ≤ γ_b` and `f x = f_star`, the capped SPS step-size vanishes. -/
theorem spsStepsize_of_eq (c : ℝ) {γ_b f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hγb : 0 ≤ γ_b) (hx : f x = f_star) : spsStepsize c γ_b f_star f g x = 0 := by
  classical
  rw [spsStepsize_def]
  split_ifs
  · rfl
  · rw [spsUncappedStepsize_of_eq c g hx, min_eq_left hγb]

/-- When the scale parameter vanishes (`c = 0`) and `0 ≤ γ_b`, `spsStepsize` vanishes. -/
theorem spsStepsize_zero_scale {γ_b : ℝ} (f_star : ℝ) (f : H → ℝ) (g : H) (x : H)
    (hγb : 0 ≤ γ_b) : spsStepsize 0 γ_b f_star f g x = 0 := by
  classical
  rw [spsStepsize_def]
  split_ifs
  · rfl
  · rw [spsUncappedStepsize_zero_scale, min_eq_left hγb]

/-- When the cap vanishes (`γ_b = 0`), `0 ≤ c`, and `f_star ≤ f x`, `spsStepsize` vanishes. -/
theorem spsStepsize_zero_cap {c f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hc : 0 ≤ c) (hfx : f_star ≤ f x) : spsStepsize c 0 f_star f g x = 0 := by
  classical
  rw [spsStepsize_def]
  split_ifs
  · rfl
  · exact min_eq_right (spsUncappedStepsize_nonneg g hc hfx)

/-- Nonnegativity of `spsStepsize` when `0 ≤ c`, `0 ≤ γ_b`, and `f_star ≤ f x`. -/
theorem spsStepsize_nonneg {c γ_b f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hc : 0 ≤ c) (hγb : 0 ≤ γ_b) (hfx : f_star ≤ f x) :
    0 ≤ spsStepsize c γ_b f_star f g x := by
  classical
  rw [spsStepsize_def]
  split_ifs
  · exact le_rfl
  · exact le_min (spsUncappedStepsize_nonneg g hc hfx) hγb

/-- Upper bound `spsStepsize c γ_b f_star f g x ≤ γ_b` for `0 ≤ γ_b`. -/
theorem spsStepsize_le_cap (c : ℝ) {γ_b : ℝ} (f_star : ℝ) (f : H → ℝ) (g : H) (x : H)
    (hγb : 0 ≤ γ_b) : spsStepsize c γ_b f_star f g x ≤ γ_b := by
  classical
  rw [spsStepsize_def]
  split_ifs
  · exact hγb
  · exact min_le_right _ _

/-- Unconditional upper bound
`spsStepsize c γ_b f_star f g x ≤ spsUncappedStepsize c f_star f g x`. -/
theorem spsStepsize_le_uncapped (c γ_b f_star : ℝ) (f : H → ℝ) (g x : H) :
    spsStepsize c γ_b f_star f g x ≤ spsUncappedStepsize c f_star f g x := by
  classical
  rw [spsStepsize_def]
  split_ifs with hg
  · rw [hg, spsUncappedStepsize_zero_grad]
  · exact min_le_left _ _

/-- Key algebraic domination `spsStepsize c γ_b f_star f g x * ‖g‖ ^ 2 ≤ (f x - f_star) / c` on a
normed group when `0 < c` and `f_star ≤ f x`. -/
theorem spsStepsize_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E] {c : ℝ} (γ_b : ℝ)
    {f_star : ℝ} {f : E → ℝ} (g : E) {x : E} (hc : 0 < c) (hfx : f_star ≤ f x) :
    spsStepsize c γ_b f_star f g x * ‖g‖ ^ 2 ≤ (f x - f_star) / c := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp only [spsStepsize_zero_grad, norm_zero, zero_mul]
    exact div_nonneg (sub_nonneg.2 hfx) hc.le
  · have hle :=
      mul_le_mul_of_nonneg_right (spsStepsize_le_uncapped c γ_b f_star f g x) (sq_nonneg ‖g‖)
    refine hle.trans_eq ?_
    rw [spsUncappedStepsize_def]
    have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp

/-- When `g ≠ 0` and `‖g‖ ^ 2 ≤ 2 * L * (f x - f_star)` (`0 < L`, `0 < c`), the capped SPS step-size
is bounded below by `min (1 / (2 * c * L)) γ_b`. -/
theorem min_le_spsStepsize_of_ne_zero {E : Type*} [NormedAddCommGroup E] {c : ℝ} (γ_b : ℝ)
    {L f_star : ℝ} {f : E → ℝ} {g x : E}
    (hL : 0 < L) (hc : 0 < c) (hself : ‖g‖ ^ 2 ≤ 2 * L * (f x - f_star)) (hg : g ≠ 0) :
    min (1 / (2 * c * L)) γ_b ≤ spsStepsize c γ_b f_star f g x := by
  rw [spsStepsize_of_ne_zero c γ_b f_star f x hg]
  refine min_le_min_right γ_b ?_
  rw [spsUncappedStepsize_def, div_le_div_iff₀ (by positivity)
    (mul_pos hc (sq_pos_of_pos (norm_pos_iff.2 hg)))]
  nlinarith

variable [NormedSpace ℝ H]

/-- Single-step Stochastic Polyak Step-Size update `x - spsStepsize c γ_b f_star f g x • g`. -/
def spsStep (c γ_b f_star : ℝ) (f : H → ℝ) (g : H) (x : H) : H :=
  x - spsStepsize c γ_b f_star f g x • g

/-- Defining formula for `TauCeti.spsStep`. -/
theorem spsStep_def (c γ_b f_star : ℝ) (f : H → ℝ) (g : H) (x : H) :
    spsStep c γ_b f_star f g x = x - spsStepsize c γ_b f_star f g x • g := rfl

@[simp, grind =] theorem spsStep_zero_grad (c γ_b f_star : ℝ) (f : H → ℝ) (x : H) :
    spsStep c γ_b f_star f 0 x = x := by
  simp [spsStep_def]

/-- When `0 ≤ γ_b` and `f x = f_star`, `spsStep` leaves `x` fixed. -/
theorem spsStep_of_eq (c : ℝ) {γ_b f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hγb : 0 ≤ γ_b) (hx : f x = f_star) : spsStep c γ_b f_star f g x = x := by
  rw [spsStep_def, spsStepsize_of_eq c g hγb hx, zero_smul, sub_zero]

end SPSDefs

section SPSDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Loizou–Vaswani–Laradji–Lacoste-Julien one-step convex SPS inequality:** for `0 < c`,
`0 ≤ γ_b`, `g ∈ ∂f(x)`, and `f z ≤ f_star ≤ f x`,
`‖spsStep c γ_b f_star f g x - z‖ ^ 2 ≤
  ‖x - z‖ ^ 2 - (2 - 1 / c) * spsStepsize c γ_b f_star f g x * (f x - f_star)`. -/
theorem norm_spsStep_sub_sq_le {c γ_b f_star : ℝ} {f : H → ℝ} {g x z : H}
    (hc : 0 < c) (hγb : 0 ≤ γ_b)
    (hg : g ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star) (hfx : f_star ≤ f x) :
    ‖spsStep c γ_b f_star f g x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - (2 - 1 / c) * spsStepsize c γ_b f_star f g x * (f x - f_star) := by
  set α := spsStepsize c γ_b f_star f g x
  have hα : 0 ≤ α := spsStepsize_nonneg g hc.le hγb hfx
  rw [spsStep_def, norm_sub_smul_sub_sq]
  have hinner : f x - f_star ≤ ⟪g, x - z⟫ :=
    (by linarith : f x - f_star ≤ f x - f z).trans (sub_le_inner_of_mem_subdifferential hg)
  have h1 : 2 * α * (f x - f_star) ≤ 2 * α * ⟪g, x - z⟫ :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hα)
  have h2 : α ^ 2 * ‖g‖ ^ 2 ≤ α * ((f x - f_star) / c) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (spsStepsize_mul_norm_sq_le γ_b g hc hfx) hα
  have h3 : α * ((f x - f_star) / c) = (1 / c) * α * (f x - f_star) := by ring
  linarith

/-- Fejér monotonicity `‖spsStep c γ_b f_star f g x - z‖ ≤ ‖x - z‖` for `1 / 2 ≤ c` and
`0 ≤ γ_b`. -/
theorem norm_spsStep_sub_le {c γ_b f_star : ℝ} {f : H → ℝ} {g x z : H}
    (hc : 1 / 2 ≤ c) (hγb : 0 ≤ γ_b)
    (hg : g ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star) (hfx : f_star ≤ f x) :
    ‖spsStep c γ_b f_star f g x - z‖ ≤ ‖x - z‖ := by
  have hc_pos : 0 < c := by linarith
  have h2c : 0 ≤ 2 - 1 / c := by
    rw [sub_nonneg, div_le_iff₀ hc_pos]; linarith
  have hdrop : 0 ≤ (2 - 1 / c) * spsStepsize c γ_b f_star f g x * (f x - f_star) :=
    mul_nonneg (mul_nonneg h2c (spsStepsize_nonneg g hc_pos.le hγb hfx)) (sub_nonneg.2 hfx)
  have hsq : ‖spsStep c γ_b f_star f g x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
    (norm_spsStep_sub_sq_le hc_pos hγb hg hz hfx).trans (sub_le_self _ hdrop)
  by_contra! hlt
  nlinarith [norm_nonneg (spsStep c γ_b f_star f g x - z), norm_nonneg (x - z)]

/-- **Unconditional smooth SPS step-gap lower bound** for `g ∈ ∂f(x)` with `f z ≤ f_star ≤ f x` and
`‖g‖ ^ 2 ≤ 2 * L * (f x - f_star)` (`0 < L`, `0 < c`), covering both `g ≠ 0` and `g = 0`. -/
theorem min_mul_sub_le_spsStepsize_mul_sub {c : ℝ} (γ_b : ℝ) {L f_star : ℝ} {f : H → ℝ}
    {g x z : H} (hL : 0 < L) (hc : 0 < c)
    (hg : g ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star) (hfx : f_star ≤ f x)
    (hself : ‖g‖ ^ 2 ≤ 2 * L * (f x - f_star)) :
    min (1 / (2 * c * L)) γ_b * (f x - f_star) ≤
      spsStepsize c γ_b f_star f g x * (f x - f_star) := by
  rcases eq_or_ne g 0 with rfl | hg_ne
  · have hle := sub_le_inner_of_mem_subdifferential (z := z) hg
    rw [inner_zero_left] at hle
    have heq : f x - f_star = 0 := by linarith
    simp [heq]
  · exact mul_le_mul_of_nonneg_right (min_le_spsStepsize_of_ne_zero γ_b hL hc hself hg_ne)
      (sub_nonneg.2 hfx)

/-- **One-step smooth convex SPS Fejér decrease** (`1 / 2 ≤ c`, `0 ≤ γ_b`, `0 < L`):
`‖spsStep c γ_b f_star f g x - z‖ ^ 2 ≤
  ‖x - z‖ ^ 2 - (2 - 1 / c) * min (1 / (2 * c * L)) γ_b * (f x - f_star)`. -/
theorem norm_spsStep_sub_sq_le_of_smooth {c γ_b L f_star : ℝ} {f : H → ℝ} {g x z : H}
    (hL : 0 < L) (hc : 1 / 2 ≤ c) (hγb : 0 ≤ γ_b)
    (hg : g ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hz : f z ≤ f_star) (hfx : f_star ≤ f x)
    (hself : ‖g‖ ^ 2 ≤ 2 * L * (f x - f_star)) :
    ‖spsStep c γ_b f_star f g x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - (2 - 1 / c) * min (1 / (2 * c * L)) γ_b * (f x - f_star) := by
  have hc_pos : 0 < c := by linarith
  have h2c : 0 ≤ 2 - 1 / c := by rw [sub_nonneg, div_le_iff₀ hc_pos]; linarith
  have hlow := mul_le_mul_of_nonneg_left
    (min_mul_sub_le_spsStepsize_mul_sub γ_b hL hc_pos hg hz hfx hself) h2c
  linarith [norm_spsStep_sub_sq_le hc_pos hγb hg hz hfx]

/-- **Weighted `Finset` expected SPS Fejér decrease** for convex `L_max`-self-bounding components
with `∑ i ∈ s, w i = 1` (`0 ≤ w i`). -/
theorem sum_mul_norm_spsStep_sub_sq_le {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    {c γ_b L_max : ℝ} {f_star : ι → ℝ} {f : ι → H → ℝ} {g : ι → H} {x z : H}
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hL : 0 < L_max) (hc : 1 / 2 ≤ c) (hγb : 0 ≤ γ_b)
    (hg : ∀ i ∈ s, g i ∈ subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (hz : ∀ i ∈ s, f i z ≤ f_star i) (hfx : ∀ i ∈ s, f_star i ≤ f i x)
    (hself : ∀ i ∈ s, ‖g i‖ ^ 2 ≤ 2 * L_max * (f i x - f_star i)) :
    ∑ i ∈ s, w i * ‖spsStep c γ_b (f_star i) (f i) (g i) x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 -
        (2 - 1 / c) * min (1 / (2 * c * L_max)) γ_b *
          ∑ i ∈ s, w i * (f i x - f_star i) := by
  set C := (2 - 1 / c) * min (1 / (2 * c * L_max)) γ_b
  have hsum : ∑ i ∈ s, w i * ‖spsStep c γ_b (f_star i) (f i) (g i) x - z‖ ^ 2 ≤
      ∑ i ∈ s, (w i * ‖x - z‖ ^ 2 - C * (w i * (f i x - f_star i))) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le := mul_le_mul_of_nonneg_left
      (norm_spsStep_sub_sq_le_of_smooth hL hc hγb (hg i hi) (hz i hi) (hfx i hi) (hself i hi))
      (hw_nonneg i hi)
    linarith
  refine hsum.trans_eq ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, ← Finset.mul_sum]

/-- **`PMF` expected SPS Fejér decrease** over any finite-support probability mass function
`p : PMF ι` (`p.support ⊆ ↑s`) under componentwise interpolation / lower bounds. -/
theorem pmf_sum_norm_spsStep_sub_sq_le {ι : Type*} (p : PMF ι) (s : Finset ι)
    (hp : p.support ⊆ (s : Set ι)) {c γ_b L_max : ℝ} {f_star : ι → ℝ} {f : ι → H → ℝ}
    {g : ι → H} {x z : H} (hL : 0 < L_max) (hc : 1 / 2 ≤ c) (hγb : 0 ≤ γ_b)
    (hg : ∀ i ∈ s, g i ∈ subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (hz : ∀ i ∈ s, f i z ≤ f_star i) (hfx : ∀ i ∈ s, f_star i ≤ f i x)
    (hself : ∀ i ∈ s, ‖g i‖ ^ 2 ≤ 2 * L_max * (f i x - f_star i)) :
    ∑ i ∈ s, (p i).toReal * ‖spsStep c γ_b (f_star i) (f i) (g i) x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 -
        (2 - 1 / c) * min (1 / (2 * c * L_max)) γ_b *
          ∑ i ∈ s, (p i).toReal * (f i x - f_star i) := by
  have hp_one : ∑ i ∈ s, p i = 1 := by
    rw [← p.toOuterMeasure_apply_finset s]
    exact (p.toOuterMeasure_apply_eq_one_iff (s : Set ι)).2 hp
  have hw_sum : ∑ i ∈ s, (p i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), hp_one, ENNReal.toReal_one]
  exact sum_mul_norm_spsStep_sub_sq_le s (fun i _ ↦ ENNReal.toReal_nonneg) hw_sum
    hL hc hγb hg hz hfx hself

/-- **`PMF` expected SPS Fejér decrease on a `[Fintype ι]` index type.** -/
theorem pmf_fintype_sum_norm_spsStep_sub_sq_le {ι : Type*} [Fintype ι] (p : PMF ι)
    {c γ_b L_max : ℝ} {f_star : ι → ℝ} {f : ι → H → ℝ} {g : ι → H} {x z : H}
    (hL : 0 < L_max) (hc : 1 / 2 ≤ c) (hγb : 0 ≤ γ_b)
    (hg : ∀ i, g i ∈ subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (hz : ∀ i, f i z ≤ f_star i) (hfx : ∀ i, f_star i ≤ f i x)
    (hself : ∀ i, ‖g i‖ ^ 2 ≤ 2 * L_max * (f i x - f_star i)) :
    ∑ i, (p i).toReal * ‖spsStep c γ_b (f_star i) (f i) (g i) x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 -
        (2 - 1 / c) * min (1 / (2 * c * L_max)) γ_b *
          ∑ i, (p i).toReal * (f i x - f_star i) :=
  pmf_sum_norm_spsStep_sub_sq_le p Finset.univ (by simp) hL hc hγb
    (fun i _ ↦ hg i) (fun i _ ↦ hz i) (fun i _ ↦ hfx i) (fun i _ ↦ hself i)

end SPSDescent

/-! ### Concrete `[Nontrivial]` and `EuclideanSpace ℝ (Fin 2)` witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For the quadratic energy `f(x) = ‖x‖ ^ 2`, `(2 : ℝ) • x` belongs to
`subdifferential (innerₗ H) (fun y ↦ (‖y‖ ^ 2 : EReal)) x`. -/
theorem two_smul_mem_subdifferential_norm_sq (x : H) :
    (2 : ℝ) • x ∈ subdifferential (innerₗ H) (fun y ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) x := by
  rw [mem_subdifferential_coe_iff]
  intro y
  rw [innerₗ_apply_apply, real_inner_smul_right]
  have hexp : ‖y‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * ⟪y - x, x⟫ + ‖x‖ ^ 2 := by
    simpa only [sub_add_cancel] using norm_add_sq_real (y - x) x
  linarith [sq_nonneg ‖y - x‖]

/-- Exact closed-form Polyak step `(1 - γ / 2) • x` on `f(x) = ‖x‖ ^ 2` with `G(x) = (2 : ℝ) • x`
and `f_star = 0`. -/
theorem polyakStep_norm_sq_eq (γ : ℝ) (x : H) :
    polyakStep γ 0 (fun y : H ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x = (1 - γ / 2) • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h2x : ‖(2 : ℝ) • x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
    have hstep : polyakStepsize γ 0 (fun y : H ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x = γ / 4 := by
      rw [polyakStepsize_def, sub_zero, h2x]
      have hxn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
      field_simp
    rw [polyakStep_def, hstep]
    module

/-- **Exact 1-step convergence witness at `γ = 2`:** on `f(x) = ‖x‖ ^ 2` (`f_star = 0`), Polyak's
step from any `x : H` jumps directly to the minimizer `0` in one step. -/
theorem polyakStep_norm_sq_at_two (x : H) :
    polyakStep 2 0 (fun y : H ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x = 0 := by
  rw [polyakStep_norm_sq_eq]; norm_num

/-- **Geometric contraction witness at `γ = 1`:** on `f(x) = ‖x‖ ^ 2` (`f_star = 0`),
`polyakIter` satisfies `x_k = ((1 / 2) ^ k) • x₀`. -/
theorem polyakIter_norm_sq_at_one (x₀ : H) (k : ℕ) :
    polyakIter 1 0 (fun y : H ↦ ‖y‖ ^ 2) (fun y : H ↦ (2 : ℝ) • y) x₀ k =
      ((1 / 2 : ℝ) ^ k) • x₀ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [polyakIter_succ, ih, polyakStep_norm_sq_eq, smul_smul]
    congr 1
    ring

/-- Non-vacuity witness on any nontrivial real inner product space `H`: at `γ = 1` from a nonzero
`x₀`, `polyakStepsize > 0`, `polyakStep x₀ ≠ x₀`, and `‖x_k‖ ^ 2 = (1 / 4) ^ k * ‖x₀‖ ^ 2`. -/
theorem exists_nontrivial_polyakIter_contraction [Nontrivial H] :
    ∃ x₀ : H, x₀ ≠ 0 ∧
      0 < polyakStepsize 1 0 (fun y : H ↦ ‖y‖ ^ 2) ((2 : ℝ) • x₀) x₀ ∧
      polyakStep 1 0 (fun y : H ↦ ‖y‖ ^ 2) ((2 : ℝ) • x₀) x₀ ≠ x₀ ∧
      ∀ k : ℕ,
        ‖polyakIter 1 0 (fun y : H ↦ ‖y‖ ^ 2) (fun y : H ↦ (2 : ℝ) • y) x₀ k‖ ^ 2 =
          (1 / 4 : ℝ) ^ k * ‖x₀‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  refine ⟨x₀, hx₀, ?_, ?_, fun k ↦ ?_⟩
  · rw [polyakStepsize_pos_iff one_pos (smul_ne_zero two_ne_zero hx₀)]
    exact sq_pos_of_pos (norm_pos_iff.2 hx₀)
  · rw [polyakStep_norm_sq_eq]
    intro heq
    have hsmul : ((-1 / 2 : ℝ)) • x₀ = 0 :=
      (show (-1 / 2 : ℝ) • x₀ = (1 - (1 : ℝ) / 2) • x₀ - x₀ by module).trans (sub_eq_zero.2 heq)
    exact hx₀ ((smul_eq_zero.1 hsmul).resolve_left (by norm_num))
  · rw [polyakIter_norm_sq_at_one, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k), mul_pow, pow_right_comm]
    congr 1
    norm_num

/-- **Sharpness witness for the relaxation threshold `γ ≤ 2` in Fejér monotonicity:** on any
nontrivial real inner product space `H`, for `f(z) = ‖z‖ ^ 2` with `f_star = 0` and subgradient
`(2 : ℝ) • x ∈ ∂f(x)` at a nonzero point `x`, choosing `γ = 6 > 2` satisfies all remaining
hypotheses of `norm_polyakStep_sub_le` yet strictly increases distance to the minimizer `0`
(`‖polyakStep 6 0 f (2 • x) x - 0‖ = 2 * ‖x - 0‖ > ‖x - 0‖`). -/
theorem exists_nontrivial_polyakStep_fejer_failure [Nontrivial H] :
    ∃ x : H, x ≠ 0 ∧
      (2 : ℝ) • x ∈ subdifferential (innerₗ H) (fun y : H ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) x ∧
      ‖polyakStep 6 0 (fun z : H ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x - 0‖ = 2 * ‖x - 0‖ ∧
      ‖x - 0‖ < ‖polyakStep 6 0 (fun z : H ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x - 0‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hnorm : ‖polyakStep 6 0 (fun z : H ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x - 0‖ = 2 * ‖x - 0‖ := by
    rw [sub_zero, sub_zero, polyakStep_norm_sq_eq, show (1 - (6 : ℝ) / 2) = -2 by norm_num,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg zero_le_two]
  refine ⟨x, hx, two_smul_mem_subdifferential_norm_sq x, hnorm, ?_⟩
  rw [hnorm, sub_zero]
  linarith [norm_pos_iff.2 hx]

/-- **Exact sharpness of the relaxation threshold `γ ≤ 2` for Fejér monotonicity:** on any
nontrivial real inner product space `H` and for every `γ > 2`, the convex norm objective
`f(z) = ‖z‖` with target `f_star = 0`, minimizer `0`, nonzero point `x`, and unit subgradient
`g = ‖x‖⁻¹ • x ∈ ∂f(x)` satisfies `polyakStep γ 0 f g x = (1 - γ) • x` and
`‖polyakStep γ 0 f g x - 0‖ = (γ - 1) * ‖x - 0‖ > ‖x - 0‖`. -/
theorem exists_nontrivial_polyakStep_fejer_failure_of_two_lt [Nontrivial H] {γ : ℝ} (hγ : 2 < γ) :
    ∃ x : H, x ≠ 0 ∧
      (‖x‖⁻¹ • x) ∈ subdifferential (innerₗ H) (fun y : H ↦ ((‖y‖ : ℝ) : EReal)) x ∧
      polyakStep γ 0 (fun z : H ↦ ‖z‖) (‖x‖⁻¹ • x) x = (1 - γ) • x ∧
      ‖x - 0‖ < ‖polyakStep γ 0 (fun z : H ↦ ‖z‖) (‖x‖⁻¹ • x) x - 0‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
  have hsub : (‖x‖⁻¹ • x) ∈ subdifferential (innerₗ H) (fun y : H ↦ ((‖y‖ : ℝ) : EReal)) x := by
    rw [mem_subdifferential_coe_iff]
    intro y
    rw [innerₗ_apply_apply, real_inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq, mul_sub, show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp [hx_ne]]
    have hcs : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    have hmul : ‖x‖⁻¹ * ⟪y, x⟫ ≤ ‖y‖ := by
      calc ‖x‖⁻¹ * ⟪y, x⟫ ≤ ‖x‖⁻¹ * (‖y‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hx_pos.le)
        _ = ‖y‖ := by field_simp [hx_ne]
    linarith
  have hgnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_ne]
  have hstep : polyakStep γ 0 (fun z : H ↦ ‖z‖) (‖x‖⁻¹ • x) x = (1 - γ) • x := by
    rw [polyakStep_def, polyakStepsize_def, hgnorm]
    simp only [sub_zero, one_pow, div_one, smul_smul]
    rw [show γ * ‖x‖ * ‖x‖⁻¹ = γ by field_simp [hx_ne]]
    module
  refine ⟨x, hx, hsub, hstep, ?_⟩
  rw [hstep, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
  nlinarith

/-- Concrete two-component `spsStep` and `PMF` witness on `EuclideanSpace ℝ (Fin 2)` at cap
`γ_b = 1 / 5`, simultaneously exercising both the capped branch (`i = 0`, `spsStepsize = 1 / 5`)
and the uncapped branch (`i = 1`, `spsStepsize = 1 / 8`) with strict expected Fejér decrease. -/
theorem exists_euclidean_fin2_sps_witness :
    ∃ (p : PMF (Fin 2)) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      x₀ ≠ 0 ∧
      spsStepsize 1 (1 / 5) 0 (f 0) (g 0) x₀ = 1 / 5 ∧
      spsStepsize 1 (1 / 5) 0 (f 1) (g 1) x₀ = 1 / 8 ∧
      (∑ i : Fin 2, (p i).toReal * ‖spsStep 1 (1 / 5) 0 (f i) (g i) x₀ - 0‖ ^ 2) <
        ‖x₀ - 0‖ ^ 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀_norm : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [x₀]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hx₀_norm; norm_num at hx₀_norm
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    Fin.cases (fun y ↦ ‖y‖ ^ 2) (fun _ y ↦ 2 * ‖y‖ ^ 2)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    Fin.cases ((2 : ℝ) • x₀) (fun _ ↦ (4 : ℝ) • x₀)
  have hpmf_sum : ∑ _i : Fin 2, (1 / 2 : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ENNReal.div_add_div_same, one_add_one_eq_two,
      ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
  let p : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) hpmf_sum
  have hg0_ne : g 0 ≠ 0 := smul_ne_zero two_ne_zero hx₀_ne
  have hg1_ne : g 1 ≠ 0 := smul_ne_zero (by norm_num) hx₀_ne
  have hs0 : spsStepsize 1 (1 / 5) 0 (f 0) (g 0) x₀ = 1 / 5 := by
    rw [spsStepsize_of_ne_zero _ _ _ _ _ hg0_ne, spsUncappedStepsize_def]
    dsimp only [f, g, Fin.cases_zero]
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, hx₀_norm]
    norm_num
  have hs1 : spsStepsize 1 (1 / 5) 0 (f 1) (g 1) x₀ = 1 / 8 := by
    rw [spsStepsize_of_ne_zero _ _ _ _ _ hg1_ne, spsUncappedStepsize_def]
    change (2 * ‖x₀‖ ^ 2 - 0) / (1 * ‖(4 : ℝ) • x₀‖ ^ 2) ⊓ (1 / 5) = 1 / 8
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_pow, hx₀_norm]
    norm_num
  refine ⟨p, f, g, x₀, hx₀_ne, hs0, hs1, ?_⟩
  rw [Fin.sum_univ_two]
  have hp_real : ∀ i : Fin 2, (p i).toReal = 1 / 2 := fun i ↦ by
    change ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hstep0 : ‖spsStep 1 (1 / 5) 0 (f 0) (g 0) x₀ - 0‖ ^ 2 = 9 / 25 := by
    rw [sub_zero, spsStep_def, hs0]
    change ‖x₀ - (1 / 5 : ℝ) • ((2 : ℝ) • x₀)‖ ^ 2 = 9 / 25
    rw [show x₀ - (1 / 5 : ℝ) • ((2 : ℝ) • x₀) = (3 / 5 : ℝ) • x₀ by module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5), mul_pow, hx₀_norm]
    norm_num
  have hstep1 : ‖spsStep 1 (1 / 5) 0 (f 1) (g 1) x₀ - 0‖ ^ 2 = 1 / 4 := by
    rw [sub_zero, spsStep_def, hs1]
    change ‖x₀ - (1 / 8 : ℝ) • ((4 : ℝ) • x₀)‖ ^ 2 = 1 / 4
    rw [show x₀ - (1 / 8 : ℝ) • ((4 : ℝ) • x₀) = (1 / 2 : ℝ) • x₀ by module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, hx₀_norm]
    norm_num
  rw [hp_real 0, hp_real 1, hstep0, hstep1, sub_zero, hx₀_norm]
  norm_num

end Witnesses

end TauCeti

end

end
