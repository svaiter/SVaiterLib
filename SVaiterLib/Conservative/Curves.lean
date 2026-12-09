import Mathlib
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Curves absolutely continuous on `[0, 1]`: concatenation, reversal, affine reparametrisation

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §2. The proofs of Remark 1 (rem:min), Remark 3(a) and Lemma 2 (lem:chainRuleAC)
use the reversed path `t ↦ γ (1 - t)`, the concatenation of two paths, and the affine reparametrisations
`t ↦ γ (c * t + d)`. This file collects the corresponding facts on absolute continuity and derivatives; the
absolute continuity of affine reparametrisations and of glued curves comes from TauCeti
(`AbsolutelyContinuousOnInterval.comp_mul_add`, `AbsolutelyContinuousOnInterval.trans`).

## Main definitions

* `SVaiterLib.Conservative.curveConcat γ₁ γ₂`: `γ₁ (2 t)` for `t ≤ 1/2`, `γ₂ (2 t - 1)` for `t > 1/2`.
* `SVaiterLib.Conservative.curveReverse γ`: `t ↦ γ (1 - t)`.

## Main results

* `AbsolutelyContinuousOnInterval.curveConcat`, `AbsolutelyContinuousOnInterval.curveReverse`: both operations
  preserve absolute continuity on `[0, 1]`.
* `deriv_comp_mul_add`: `(γ (c t + d))' = c • γ' (c t + d)` at every `t`.
* `deriv_curveConcat_of_lt`, `deriv_curveConcat_of_gt`, `deriv_curveReverse`: derivatives of the operations.
-/

open Set Filter Topology

namespace SVaiterLib.Conservative

section Metric

variable {X : Type*}

/-- Concatenation of two curves parametrised by `[0, 1]`: `γ₁ (2 t)` for `t ≤ 1/2` and `γ₂ (2 t - 1)` otherwise
(the paper's concatenation in Remark 3(a) of arXiv:1909.10300v4). -/
noncomputable def curveConcat (γ₁ γ₂ : ℝ → X) : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

/-- The reversed curve `t ↦ γ (1 - t)` (Remark 1 (rem:min) of arXiv:1909.10300v4). -/
def curveReverse (γ : ℝ → X) : ℝ → X := fun t ↦ γ (1 - t)

@[simp] theorem curveConcat_zero (γ₁ γ₂ : ℝ → X) : curveConcat γ₁ γ₂ 0 = γ₁ 0 := by
  simp [curveConcat]

@[simp] theorem curveConcat_one (γ₁ γ₂ : ℝ → X) : curveConcat γ₁ γ₂ 1 = γ₂ 1 := by
  norm_num [curveConcat]

@[simp] theorem curveReverse_zero (γ : ℝ → X) : curveReverse γ 0 = γ 1 := by simp [curveReverse]

@[simp] theorem curveReverse_one (γ : ℝ → X) : curveReverse γ 1 = γ 0 := by simp [curveReverse]

theorem curveConcat_of_le (γ₁ γ₂ : ℝ → X) {t : ℝ} (ht : t ≤ 1 / 2) :
    curveConcat γ₁ γ₂ t = γ₁ (2 * t + 0) := by
  simp only [curveConcat, ht, ↓reduceIte, add_zero]

theorem curveConcat_of_gt (γ₁ γ₂ : ℝ → X) {t : ℝ} (ht : 1 / 2 < t) :
    curveConcat γ₁ γ₂ t = γ₂ (2 * t + -1) := by
  simp only [curveConcat, not_le.2 ht, ↓reduceIte, sub_eq_add_neg]

variable [PseudoMetricSpace X]

/-- The reversed curve is absolutely continuous on `[0, 1]`. -/
theorem _root_.AbsolutelyContinuousOnInterval.curveReverse {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    AbsolutelyContinuousOnInterval (curveReverse γ) 0 1 := by
  have h : AbsolutelyContinuousOnInterval γ ((-1) * 0 + 1) ((-1) * 1 + 1) := by
    norm_num; exact hγ.symm
  convert h.comp_mul_add using 2 with t
  simp only [SVaiterLib.Conservative.curveReverse]
  ring_nf

/-- The concatenation of two curves absolutely continuous on `[0, 1]`, with `γ₁ 1 = γ₂ 0`, is absolutely
continuous on `[0, 1]`. -/
theorem _root_.AbsolutelyContinuousOnInterval.curveConcat {γ₁ γ₂ : ℝ → X}
    (h₁ : AbsolutelyContinuousOnInterval γ₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval γ₂ 0 1)
    (h : γ₁ 1 = γ₂ 0) : AbsolutelyContinuousOnInterval (curveConcat γ₁ γ₂) 0 1 := by
  have h₁' : AbsolutelyContinuousOnInterval γ₁ (2 * 0 + 0) (2 * (1 / 2) + 0) := by norm_num; exact h₁
  have h₂' : AbsolutelyContinuousOnInterval γ₂ (2 * (1 / 2) + -1) (2 * 1 + -1) := by
    norm_num; exact h₂
  refine AbsolutelyContinuousOnInterval.trans (c := 1 / 2) ?_ ?_
  · refine h₁'.comp_mul_add.congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    exact (curveConcat_of_le γ₁ γ₂ ht.2).symm
  · refine h₂'.comp_mul_add.congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [curveConcat_of_le γ₁ γ₂ le_rfl]; norm_num [h]
    · exact (curveConcat_of_gt γ₁ γ₂ hlt).symm

end Metric

section Deriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of an affine reparametrisation, at every point (no differentiability needed). -/
theorem deriv_comp_mul_add (γ : ℝ → F) (c d t : ℝ) :
    deriv (fun s ↦ γ (c * s + d)) t = c • deriv γ (c * t + d) := by
  have h := deriv_comp_mul_left (f := fun s ↦ γ (s + d)) (c := c) (x := t)
  rw [h, deriv_comp_add_const]

/-- Derivative of the reversed curve, at every point. -/
theorem deriv_curveReverse (γ : ℝ → F) (t : ℝ) :
    deriv (curveReverse γ) t = -deriv γ (1 - t) :=
  deriv_comp_const_sub γ 1 t

theorem deriv_curveConcat_of_lt (γ₁ γ₂ : ℝ → F) {t : ℝ} (ht : t < 1 / 2) :
    deriv (curveConcat γ₁ γ₂) t = deriv (fun s ↦ γ₁ (2 * s + 0)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs using curveConcat_of_le γ₁ γ₂ (le_of_lt hs)

theorem deriv_curveConcat_of_gt (γ₁ γ₂ : ℝ → F) {t : ℝ} (ht : 1 / 2 < t) :
    deriv (curveConcat γ₁ γ₂) t = deriv (fun s ↦ γ₂ (2 * s + -1)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using curveConcat_of_gt γ₁ γ₂ hs

end Deriv

/-- A segment `t ↦ x + t • (y - x)` is absolutely continuous on every interval. -/
theorem absolutelyContinuousOnInterval_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ x + t • (y - x)) a b :=
  ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)

theorem deriv_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x y : F) (t : ℝ) :
    deriv (fun t : ℝ ↦ x + t • (y - x)) t = y - x := by
  simpa using (((hasDerivAt_id t).smul_const (y - x)).const_add x).deriv

end SVaiterLib.Conservative
