/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/FirstOrder/ProximalGradient.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/FirstOrder/ProximalGradient.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.Variational.MoreauDecomposition

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Forward–Backward Proximal-Gradient Splitting and Polyak–Łojasiewicz Convergence

Given a smooth cost `f : H → ℝ` with gradient field `g : H → H` and an extended-real nonsmooth
regularizer `ψ : H → EReal` on a real inner product space `H` (complete whenever Hilbert proximal
operators of general lower semicontinuous convex functionals are invoked), this module develops
forward–backward proximal-gradient splitting for minimizing `f + ψ` together with global linear
gradient-descent convergence under the nonconvex Polyak–Łojasiewicz inequality.

## Main declarations

* `TauCeti.erealCompositeObj`, `TauCeti.compositeObj`, `TauCeti.convexOn_compositeObj`:
  extended-real and real composite objectives `(f x : EReal) + ψ x` and `f x + (ψ x).toReal`.
* `TauCeti.proxGradStep`, `TauCeti.gradMapping`, `TauCeti.proxGradIter`,
  `TauCeti.IsPolyakLojasiewicz`: proximal-gradient operator, gradient mapping, iterates, and the
  Polyak–Łojasiewicz gradient dominance condition.
* `TauCeti.gradMapping_sub_mem_subdifferential`, `TauCeti.proxGradStep_fixedPoint_tfae`,
  `TauCeti.compositeObj_proxGradStep_sub_le`, `TauCeti.two_mul_compositeObj_proxGradStep_sub_le`,
  `TauCeti.compositeObj_proxGradStep_le`: subdifferential optimality, fixed-point equivalence, and
  Beck–Teboulle three-point and sufficient-descent inequalities.
* `TauCeti.compositeObj_proxGradIter_sub_le`, `TauCeti.norm_proxGradIter_sub_sq_le`,
  `TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz`, `TauCeti.plNonconvexWitness`: sublinear
  `O(1 / k)`, strongly convex linear, and nonconvex Polyak–Łojasiewicz convergence rates.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Composite objectives, proximal-gradient operators, and the Polyak–Łojasiewicz property -/

section CompositeDefs

variable {H : Type*}

/-- Extended-real composite objective `F_ext(x) = (f x : EReal) + ψ x`. -/
def erealCompositeObj (f : H → ℝ) (ψ : H → EReal) (x : H) : EReal := (f x : EReal) + ψ x

/-- Defining formula for `TauCeti.erealCompositeObj`. -/
theorem erealCompositeObj_def (f : H → ℝ) (ψ : H → EReal) (x : H) :
    erealCompositeObj f ψ x = (f x : EReal) + ψ x := rfl

/-- With zero smooth term, `erealCompositeObj 0 ψ x` simplifies to `ψ x`. -/
@[simp, grind =] theorem erealCompositeObj_zero_left (ψ : H → EReal) (x : H) :
    erealCompositeObj 0 ψ x = ψ x := by simp [erealCompositeObj_def]

/-- With zero regularizer, `erealCompositeObj f 0 x` simplifies to `(f x : EReal)`. -/
@[simp, grind =] theorem erealCompositeObj_zero_right (f : H → ℝ) (x : H) :
    erealCompositeObj f 0 x = (f x : EReal) := by simp [erealCompositeObj_def]

/-- For a real-valued regularizer `g`, `erealCompositeObj f (fun y ↦ (g y : EReal)) x` is
`((f x + g x : ℝ) : EReal)`. -/
@[simp] theorem erealCompositeObj_coe (f g : H → ℝ) (x : H) :
    erealCompositeObj f (fun y ↦ (g y : EReal)) x = ((f x + g x : ℝ) : EReal) := by
  rw [erealCompositeObj_def, EReal.coe_add]

/-- When `ψ` never takes the value `⊥`, neither does `erealCompositeObj f ψ`. -/
theorem erealCompositeObj_ne_bot {f : H → ℝ} {ψ : H → EReal} (hbot : ∀ y, ψ y ≠ ⊥) (x : H) :
    erealCompositeObj f ψ x ≠ ⊥ :=
  fun h ↦ (EReal.add_eq_bot_iff.1 h).elim (EReal.coe_ne_bot _) (hbot x)

/-- `erealCompositeObj f ψ x = ⊥` iff `ψ x = ⊥`. -/
@[simp, grind =] theorem erealCompositeObj_eq_bot_iff {f : H → ℝ} {ψ : H → EReal} {x : H} :
    erealCompositeObj f ψ x = ⊥ ↔ ψ x = ⊥ := by
  rw [erealCompositeObj_def, EReal.add_eq_bot_iff]
  simp [EReal.coe_ne_bot]

/-- `erealCompositeObj f ψ x = ⊤` iff `ψ x = ⊤`. -/
@[simp, grind =] theorem erealCompositeObj_eq_top_iff {f : H → ℝ} {ψ : H → EReal} {x : H} :
    erealCompositeObj f ψ x = ⊤ ↔ ψ x = ⊤ := by
  rw [erealCompositeObj_def]
  refine ⟨fun h ↦ ?_, fun hx ↦ by rw [hx, EReal.coe_add_top]⟩
  rcases eq_or_ne (ψ x) ⊤ with hx | hx
  · exact hx
  · rcases eq_or_ne (ψ x) ⊥ with hb | hb
    · rw [hb, EReal.add_bot] at h; exact absurd h (by simp)
    · rw [← EReal.coe_toReal hx hb, ← EReal.coe_add] at h; exact absurd h (EReal.coe_ne_top _)

/-- Real-valued composite objective `F(x) = f x + (ψ x).toReal` on `dom(ψ)`. -/
def compositeObj (f : H → ℝ) (ψ : H → EReal) (x : H) : ℝ := f x + (ψ x).toReal

/-- Defining formula for `TauCeti.compositeObj`. -/
theorem compositeObj_def (f : H → ℝ) (ψ : H → EReal) (x : H) :
    compositeObj f ψ x = f x + (ψ x).toReal := rfl

/-- With zero smooth term, `compositeObj 0 ψ x` simplifies to `(ψ x).toReal`. -/
@[simp, grind =] theorem compositeObj_zero_left (ψ : H → EReal) (x : H) :
    compositeObj 0 ψ x = (ψ x).toReal := by simp [compositeObj_def]

/-- With zero regularizer, `compositeObj f 0 x` simplifies to `f x`. -/
@[simp, grind =] theorem compositeObj_zero_right (f : H → ℝ) (x : H) :
    compositeObj f 0 x = f x := by simp [compositeObj_def]

/-- For a real-valued regularizer `g`, `compositeObj f (fun y ↦ (g y : EReal)) x = f x + g x`. -/
@[simp] theorem compositeObj_coe (f g : H → ℝ) (x : H) :
    compositeObj f (fun y ↦ (g y : EReal)) x = f x + g x := by simp [compositeObj_def]

/-- When `ψ x ≠ ⊥` and `ψ x ≠ ⊤`, `erealCompositeObj f ψ x = (compositeObj f ψ x : EReal)`. -/
theorem erealCompositeObj_eq_coe_compositeObj {f : H → ℝ} {ψ : H → EReal} {x : H}
    (hbot : ψ x ≠ ⊥) (htop : ψ x ≠ ⊤) :
    erealCompositeObj f ψ x = ((compositeObj f ψ x : ℝ) : EReal) := by
  rw [erealCompositeObj_def, compositeObj_def, EReal.coe_add, EReal.coe_toReal htop hbot]

/-- Convexity of `compositeObj f ψ` on `{x | ψ x ≠ ⊤}` when `f` and `ψ` are convex (`ψ ≠ ⊥`). -/
theorem convexOn_compositeObj [AddCommMonoid H] [Module ℝ H] {f : H → ℝ} {ψ : H → EReal}
    (hf : ConvexOn ℝ univ f) (hψ : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥) :
    ConvexOn ℝ {x | ψ x ≠ ⊤} (compositeObj f ψ) :=
  (hf.subset (subset_univ _) (convex_setOf_ne_top hψ)).add (convexOn_toReal hψ hbot)

end CompositeDefs

section ProxGradDefs

variable {H : Type*} [NormedAddCommGroup H]

private lemma proximalMap_zero_fun (γ : ℝ≥0) (x : H) : proximalMap (0 : H → EReal) γ x = x := by
  have hmem : moreauYosidaResolvent (0 : H → EReal) γ x = {x} := by
    ext y; rw [mem_moreauYosidaResolvent_iff]
    simp only [Pi.zero_apply, zero_add, ne_eq, edist_ne_top, not_false_eq_true, forall_const,
      true_and, EReal.coe_ennreal_le_coe_ennreal_iff, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, by rintro rfl z; simp⟩
    have hle := h x
    rw [edist_self, zero_pow two_ne_zero, ENNReal.zero_div, nonpos_iff_eq_zero] at hle
    have hed : edist x y ^ 2 = 0 := (ENNReal.div_eq_zero_iff.1 hle).resolve_right (by finiteness)
    have hmul : edist x y * edist x y = 0 := by rwa [sq] at hed
    exact (edist_eq_zero.1 ((mul_eq_zero.1 hmul).elim id id)).symm
  have hp := proximalMap_mem_of_nonempty (hmem ▸ singleton_nonempty x)
  rwa [hmem, mem_singleton_iff] at hp

variable [NormedSpace ℝ H]

/-- Forward–backward proximal-gradient step `prox_{γ ψ}(x - γ • g x)`. -/
def proxGradStep (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x : H) : H :=
  proximalMap ψ γ (x - (γ : ℝ) • g x)

/-- Defining formula for `TauCeti.proxGradStep`. -/
theorem proxGradStep_def (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x : H) :
    proxGradStep g ψ γ x = proximalMap ψ γ (x - (γ : ℝ) • g x) := rfl

/-- With zero regularizer `ψ = 0`, `proxGradStep g 0 γ x` reduces to explicit gradient descent. -/
@[simp, grind =] theorem proxGradStep_zero_regularizer (g : H → H) (γ : ℝ≥0) (x : H) :
    proxGradStep g 0 γ x = x - (γ : ℝ) • g x := by rw [proxGradStep_def, proximalMap_zero_fun]

/-- With zero gradient field, `proxGradStep 0 ψ γ x` reduces to `proximalMap ψ γ x`. -/
theorem proxGradStep_zero_grad (ψ : H → EReal) (γ : ℝ≥0) (x : H) :
    proxGradStep 0 ψ γ x = proximalMap ψ γ x := by
  simp [proxGradStep_def]

/-- When `∀ y, ψ y ≠ ⊥` and `ψ x ≠ ⊤`, `proxGradStep g ψ 0 x = x`. -/
theorem proxGradStep_zero_step (g : H → H) {ψ : H → EReal} {x : H}
    (hbot : ∀ y, ψ y ≠ ⊥) (hx : ψ x ≠ ⊤) : proxGradStep g ψ 0 x = x := by
  rw [proxGradStep_def, NNReal.coe_zero, zero_smul, sub_zero]
  have hmem : moreauYosidaResolvent ψ 0 x = {x} := by
    ext y; rw [mem_moreauYosidaResolvent_iff]
    simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra hyx
      have h0 : edist x y ≠ 0 := by simpa [eq_comm] using hyx
      have hle := h x
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 h0), EReal.coe_ennreal_top,
        EReal.add_top_of_ne_bot (hbot y), edist_self, zero_pow two_ne_zero, ENNReal.zero_div,
        EReal.coe_ennreal_zero, add_zero, top_le_iff] at hle
      exact hx hle
    · rintro rfl z
      rw [edist_self, zero_pow two_ne_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero]
      by_cases hzx : z = y
      · rw [hzx]; simp
      · have h0 : edist y z ≠ 0 := by simpa [eq_comm] using hzx
        rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 h0), EReal.coe_ennreal_top,
          EReal.add_top_of_ne_bot (hbot z)]
        exact le_top
  have hp := proximalMap_mem_of_nonempty (hmem ▸ singleton_nonempty x)
  rwa [hmem, mem_singleton_iff] at hp

/-- Gradient mapping `G_γ(x) = γ⁻¹ • (x - proxGradStep g ψ γ x)` (or `0` when `γ = 0`). -/
def gradMapping (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x : H) : H :=
  if γ = 0 then 0 else (γ : ℝ)⁻¹ • (x - proxGradStep g ψ γ x)

/-- Defining formula for `TauCeti.gradMapping`. -/
theorem gradMapping_def (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x : H) :
    gradMapping g ψ γ x = if γ = 0 then 0 else (γ : ℝ)⁻¹ • (x - proxGradStep g ψ γ x) := rfl

/-- At zero stepsize, `gradMapping g ψ 0 x = 0`. -/
@[simp, grind =] theorem gradMapping_zero (g : H → H) (ψ : H → EReal) (x : H) :
    gradMapping g ψ 0 x = 0 := by simp [gradMapping_def]

/-- Formula `gradMapping g ψ γ x = (γ : ℝ)⁻¹ • (x - proxGradStep g ψ γ x)` for `0 < γ`. -/
theorem gradMapping_of_pos (g : H → H) (ψ : H → EReal) {γ : ℝ≥0} (hγ : 0 < γ) (x : H) :
    gradMapping g ψ γ x = (γ : ℝ)⁻¹ • (x - proxGradStep g ψ γ x) := by
  rw [gradMapping_def, ite_eq_right_iff.2 fun h0 ↦ absurd h0 hγ.ne']

/-- For zero regularizer `ψ = 0` and `0 < γ`, the gradient mapping coincides with `g x`. -/
theorem gradMapping_zero_regularizer (g : H → H) {γ : ℝ≥0} (hγ : 0 < γ) (x : H) :
    gradMapping g 0 γ x = g x := by
  rw [gradMapping_of_pos g 0 hγ x, proxGradStep_zero_regularizer, sub_sub_cancel,
    inv_smul_smul₀ (NNReal.coe_pos.2 hγ).ne']

/-- Identity `proxGradStep g ψ γ x = x - (γ : ℝ) • gradMapping g ψ γ x` for `0 < γ`. -/
theorem proxGradStep_eq_sub_smul_gradMapping (g : H → H) (ψ : H → EReal) {γ : ℝ≥0} (hγ : 0 < γ)
    (x : H) : proxGradStep g ψ γ x = x - (γ : ℝ) • gradMapping g ψ γ x := by
  rw [gradMapping_of_pos g ψ hγ x, smul_inv_smul₀ (NNReal.coe_pos.2 hγ).ne', sub_sub_cancel]

/-- Displacement norm `‖proxGradStep g ψ γ x - x‖ = (γ : ℝ) * ‖gradMapping g ψ γ x‖` (`0 < γ`). -/
theorem norm_proxGradStep_sub_eq (g : H → H) (ψ : H → EReal) {γ : ℝ≥0} (hγ : 0 < γ) (x : H) :
    ‖proxGradStep g ψ γ x - x‖ = (γ : ℝ) * ‖gradMapping g ψ γ x‖ := by
  rw [proxGradStep_eq_sub_smul_gradMapping g ψ hγ x, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (NNReal.coe_nonneg γ)]

/-- For `0 < γ`, `proxGradStep g ψ γ xBar = xBar ↔ gradMapping g ψ γ xBar = 0`. -/
theorem proxGradStep_eq_self_iff_gradMapping_eq_zero (g : H → H) (ψ : H → EReal) {γ : ℝ≥0}
    (hγ : 0 < γ) (xBar : H) :
    proxGradStep g ψ γ xBar = xBar ↔ gradMapping g ψ γ xBar = 0 := by
  rw [gradMapping_of_pos g ψ hγ xBar, smul_eq_zero, inv_eq_zero,
    or_iff_right (NNReal.coe_pos.2 hγ).ne', sub_eq_zero, eq_comm]

/-- For proper `ψ`, `ψ (proxGradStep g ψ γ x)` is never `⊥`. -/
theorem apply_proxGradStep_ne_bot (g : H → H) {ψ : H → EReal} {γ : ℝ≥0}
    (hψ : IsProper ψ) (x : H) : ψ (proxGradStep g ψ γ x) ≠ ⊥ := hψ.ne_bot _

/-- Proximal-gradient iterate sequence `x_{k + 1} = proxGradStep g ψ γ x_k` from `x₀`. -/
def proxGradIter (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => proxGradStep g ψ γ (proxGradIter g ψ γ x₀ k)

/-- Initial iterate `proxGradIter g ψ γ x₀ 0 = x₀`. -/
@[simp, grind =] theorem proxGradIter_zero (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x₀ : H) :
    proxGradIter g ψ γ x₀ 0 = x₀ := rfl

/-- Successor step `proxGradIter g ψ γ x₀ (k + 1) = proxGradStep g ψ γ (proxGradIter ... k)`. -/
@[simp, grind =] theorem proxGradIter_succ (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x₀ : H) (k : ℕ) :
    proxGradIter g ψ γ x₀ (k + 1) = proxGradStep g ψ γ (proxGradIter g ψ γ x₀ k) := rfl

/-- Recursive characterization of `TauCeti.proxGradIter`. -/
theorem proxGradIter_def (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x₀ : H) (k : ℕ) :
    proxGradIter g ψ γ x₀ k =
      Nat.casesOn k x₀ (fun m ↦ proxGradStep g ψ γ (proxGradIter g ψ γ x₀ m)) := by
  cases k <;> rfl

/-- Connection between `proxGradIter` and `Function.iterate` of `proxGradStep`. -/
theorem proxGradIter_eq_iterate (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x₀ : H) (k : ℕ) :
    proxGradIter g ψ γ x₀ k = (proxGradStep g ψ γ)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [proxGradIter_succ, Function.iterate_succ_apply', ih]

/-- For zero regularizer `ψ = 0`, `proxGradIter` performs standard explicit gradient descent. -/
theorem proxGradIter_zero_regularizer_succ (g : H → H) (γ : ℝ≥0) (x₀ : H) (k : ℕ) :
    proxGradIter g 0 γ x₀ (k + 1) =
      proxGradIter g 0 γ x₀ k - (γ : ℝ) • g (proxGradIter g 0 γ x₀ k) := by
  rw [proxGradIter_succ, proxGradStep_zero_regularizer]

end ProxGradDefs

section PolyakLojasiewiczDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Polyak–Łojasiewicz condition `0 < μ ∧ ∀ x, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2`. -/
def IsPolyakLojasiewicz (μ fStar : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 < μ ∧ ∀ x : E, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2

/-- Defining formula for `TauCeti.IsPolyakLojasiewicz`. -/
theorem isPolyakLojasiewicz_def (μ fStar : ℝ) (f : E → ℝ) (g : E → E) :
    IsPolyakLojasiewicz μ fStar f g =
      (0 < μ ∧ ∀ x, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2) := rfl

/-- Unfolding equivalence for `TauCeti.IsPolyakLojasiewicz`. -/
@[simp, grind =] theorem isPolyakLojasiewicz_iff {μ fStar : ℝ} {f : E → ℝ} {g : E → E} :
    IsPolyakLojasiewicz μ fStar f g ↔
      0 < μ ∧ ∀ x, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := Iff.rfl

namespace IsPolyakLojasiewicz

/-- The Polyak–Łojasiewicz parameter `μ` is strictly positive. -/
theorem pos {μ fStar : ℝ} {f : E → ℝ} {g : E → E} (h : IsPolyakLojasiewicz μ fStar f g) : 0 < μ :=
  h.1

/-- Every value `f x` is bounded below by `fStar`. -/
theorem le_apply {μ fStar : ℝ} {f : E → ℝ} {g : E → E} (h : IsPolyakLojasiewicz μ fStar f g)
    (x : E) : fStar ≤ f x := (h.2 x).1

/-- Suboptimality `f x - fStar` is nonnegative at every point `x : E`. -/
theorem sub_nonneg {μ fStar : ℝ} {f : E → ℝ} {g : E → E} (h : IsPolyakLojasiewicz μ fStar f g)
    (x : E) : 0 ≤ f x - fStar := _root_.sub_nonneg.2 (h.le_apply x)

/-- Gradient dominance inequality `2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2`. -/
theorem two_mul_sub_le_norm_sq {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewicz μ fStar f g) (x : E) : 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := (h.2 x).2

/-- Under `IsPolyakLojasiewicz μ fStar f g`, `g x = 0` implies `f x = fStar`. -/
theorem apply_eq_of_eq_zero {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewicz μ fStar f g) {x : E} (hg : g x = 0) : f x = fStar := by
  have hle := h.two_mul_sub_le_norm_sq x
  rw [hg, norm_zero, zero_pow two_ne_zero] at hle
  linarith [h.le_apply x, nonpos_of_mul_nonpos_right hle (mul_pos two_pos h.pos)]

/-- Monotonicity of `IsPolyakLojasiewicz` for `0 < μ'` and `μ' ≤ μ`. -/
theorem mono {μ μ' fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewicz μ fStar f g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    IsPolyakLojasiewicz μ' fStar f g :=
  ⟨hμ', fun x ↦ ⟨h.le_apply x, (mul_le_mul_of_nonneg_right (by linarith) (h.sub_nonneg x)).trans
    (h.two_mul_sub_le_norm_sq x)⟩⟩

end IsPolyakLojasiewicz

end PolyakLojasiewiczDefs

/-! ### Quadratic smoothness helper and Beck–Teboulle three-point descent theory -/

section SmoothnessAndFermat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Descent lemma from Lipschitz gradients:** `HasFDerivAt f (innerSL ℝ (g x)) x` and
`‖g x - g y‖ ≤ L * ‖x - y‖` imply `f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_div_norm_sq {f : H → ℝ} {g : H → H} {L : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : H) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hφ : ∀ t : ℝ, HasDerivAt φ ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t := fun t ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) t
      (hf (AffineMap.lineMap (k := ℝ) x y t)) AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪g x, y - x⟫; rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤ ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (g (AffineMap.lineMap (k := ℝ) x y t) - g x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip := hg (AffineMap.lineMap (k := ℝ) x y t) x
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    have hmul : ‖g (AffineMap.lineMap (k := ℝ) x y t) - g x‖ * ‖y - x‖ ≤
        L * ‖y - x‖ ^ 2 * t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [hφ1, hB1] at hle

/-- First-order Fermat characterization: for convex `f` with derivative `innerSL ℝ (g x)` and
proper convex `ψ`, `-g xBar ∈ ∂ψ(xBar)` iff `xBar` globally minimizes `erealCompositeObj f ψ`. -/
theorem neg_mem_subdifferential_iff_forall_erealCompositeObj_le {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} (hψ : IsProper ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (xBar : H) :
    -g xBar ∈ subdifferential (innerₗ H) ψ xBar ↔
      ∀ z : H, erealCompositeObj f ψ xBar ≤ erealCompositeObj f ψ z := by
  simp only [erealCompositeObj_def]
  constructor
  · intro hsub z
    rcases eq_or_ne (ψ z) ⊤ with hz_top | hz_top
    · rw [hz_top, EReal.coe_add_top]; exact le_top
    have hx_bot := ne_bot_of_mem_subdifferential (innerₗ H) hsub
    have hx_top := ne_top_of_mem_subdifferential (innerₗ H) hsub
    have hpsi_le := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hz_top
    rw [innerₗ_apply_apply, inner_neg_right] at hpsi_le
    have hcomm : ⟪z - xBar, g xBar⟫ = ⟪g xBar, z - xBar⟫ := real_inner_comm _ _
    rw [hcomm] at hpsi_le
    have hf_le := (strongConvexOn_zero.2 hf_conv).add_add_le_of_hasFDerivWithinAt
      (mem_univ xBar) (mem_univ z) (hf_deriv xBar).hasFDerivWithinAt
    simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at hf_le
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top (hψ.ne_bot z),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · intro hmin
    obtain ⟨z₀, hz₀⟩ := hψ.exists_ne_top
    have hx_top : ψ xBar ≠ ⊤ := fun htop ↦ by
      have hle := hmin z₀; rw [htop, EReal.coe_add_top, top_le_iff] at hle
      exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hle
    refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hψ.ne_bot hx_top).2
      fun z hz ↦ ?_
    rw [innerₗ_apply_apply, inner_neg_right]
    have hcomm : ⟪z - xBar, g xBar⟫ = ⟪g xBar, z - xBar⟫ := real_inner_comm _ _
    rw [hcomm]
    let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) xBar z
    have hderiv : HasDerivAt φ ⟪g xBar, z - xBar⟫ 0 := by
      have hd : HasFDerivAt f (innerSL ℝ (g xBar)) (AffineMap.lineMap (k := ℝ) xBar z (0 : ℝ)) := by
        rw [AffineMap.lineMap_apply_zero]; exact hf_deriv xBar
      exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) (0 : ℝ)
        hd AffineMap.hasDerivAt_lineMap
    have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g xBar, z - xBar⟫) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
    have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (ψ xBar).toReal - (ψ z).toReal ≤ slope φ 0 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set w := AffineMap.lineMap (k := ℝ) xBar z t
      have hw_epi := le_coe_of_convex_epigraph hconv hx_top hz
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← AffineMap.lineMap_apply_module (k := ℝ) xBar z t] at hw_epi
      have hw_top : ψ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
      have hw_real := EReal.toReal_le_toReal hw_epi (hψ.ne_bot w) (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at hw_real
      have hmin_w := hmin w
      rw [← EReal.coe_toReal hx_top (hψ.ne_bot xBar), ← EReal.coe_toReal hw_top (hψ.ne_bot w),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_w
      simp only [slope_def_field, φ, Function.comp_apply, AffineMap.lineMap_apply_zero, sub_zero]
      rw [le_div_iff₀ ht.1]
      change ((ψ xBar).toReal - (ψ z).toReal) * t ≤ f w - f xBar
      nlinarith
    linarith [ge_of_tendsto hslope_lim hslope_ge]

end SmoothnessAndFermat

section ProxGradDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under Hilbert proximal hypotheses and `0 < γ`, `ψ (proxGradStep g ψ γ x) ≠ ⊤`. -/
theorem apply_proxGradStep_ne_top (g : H → H) {ψ : H → EReal} {γ : ℝ≥0}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ) (x : H) :
    ψ (proxGradStep g ψ γ x) ≠ ⊤ :=
  apply_proximalMap_ne_top hψ hconv hlsc hγ (x - (γ : ℝ) • g x)

/-- **Subdifferential optimality of the proximal-gradient step:**
`gradMapping g ψ γ x - g x ∈ subdifferential (innerₗ H) ψ (proxGradStep g ψ γ x)`. -/
theorem gradMapping_sub_mem_subdifferential (g : H → H) {ψ : H → EReal} {γ : ℝ≥0}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ) (x : H) :
    gradMapping g ψ γ x - g x ∈ subdifferential (innerₗ H) ψ (proxGradStep g ψ γ x) := by
  have hsub := smul_sub_proximalMap_mem_subdifferential hψ hconv hlsc hγ (x - (γ : ℝ) • g x)
  rw [← proxGradStep_def g ψ γ x] at hsub
  have heq : (γ : ℝ)⁻¹ • (x - (γ : ℝ) • g x - proxGradStep g ψ γ x) =
      gradMapping g ψ γ x - g x := by
    rw [gradMapping_of_pos g ψ hγ x,
      show x - (γ : ℝ) • g x - proxGradStep g ψ γ x =
        (x - proxGradStep g ψ γ x) - (γ : ℝ) • g x by abel,
      smul_sub, inv_smul_smul₀ (NNReal.coe_pos.2 hγ).ne']
  rwa [heq] at hsub

/-- Fixed-point equivalence `proxGradStep g ψ γ xBar = xBar ↔ -g xBar ∈ ∂ψ(xBar)`. -/
theorem proxGradStep_eq_self_iff_neg_mem_subdifferential (g : H → H) {ψ : H → EReal} {γ : ℝ≥0}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ) (xBar : H) :
    proxGradStep g ψ γ xBar = xBar ↔ -g xBar ∈ subdifferential (innerₗ H) ψ xBar := by
  rw [proxGradStep_def, eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent hψ hconv hlsc hγ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hψ hconv hγ,
    show xBar - (γ : ℝ) • g xBar - xBar = -((γ : ℝ) • g xBar) by abel, smul_neg,
    inv_smul_smul₀ (NNReal.coe_pos.2 hγ).ne']

/-- Fixed-point global optimality equivalence for `erealCompositeObj f ψ`. -/
theorem proxGradStep_eq_self_iff_forall_erealCompositeObj_le {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {γ : ℝ≥0} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (xBar : H) :
    proxGradStep g ψ γ xBar = xBar ↔
      ∀ z : H, erealCompositeObj f ψ xBar ≤ erealCompositeObj f ψ z :=
  (proxGradStep_eq_self_iff_neg_mem_subdifferential g hψ hlsc hconv hγ xBar).trans
    (neg_mem_subdifferential_iff_forall_erealCompositeObj_le hψ hconv hf_conv hf_deriv xBar)

/-- **Four-way fixed-point optimality equivalence (`List.TFAE`)** for `proxGradStep`,
`gradMapping`, `-g xBar ∈ subdifferential (innerₗ H) ψ xBar`, and `erealCompositeObj` minimality. -/
theorem proxGradStep_fixedPoint_tfae {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (xBar : H) :
    List.TFAE [
      proxGradStep g ψ γ xBar = xBar,
      gradMapping g ψ γ xBar = 0,
      -g xBar ∈ subdifferential (innerₗ H) ψ xBar,
      ∀ z : H, erealCompositeObj f ψ xBar ≤ erealCompositeObj f ψ z] := by
  tfae_have 1 ↔ 2 := proxGradStep_eq_self_iff_gradMapping_eq_zero g ψ hγ xBar
  tfae_have 1 ↔ 3 := proxGradStep_eq_self_iff_neg_mem_subdifferential g hψ hlsc hconv hγ xBar
  tfae_have 3 ↔ 4 :=
    neg_mem_subdifferential_iff_forall_erealCompositeObj_le hψ hconv hf_conv hf_deriv xBar
  tfae_finish

/-- **Fundamental Beck–Teboulle proximal-gradient three-point inequality** for `L`-smooth
`μ`-convex `(f, g)` (`L μ : ℝ`) against any `z` with `ψ z ≠ ⊤`. -/
theorem compositeObj_proxGradStep_sub_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {L μ : ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hstrong : ∀ x z : H, f x + ⟪g x, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤ f z)
    (x : H) {z : H} (hz : ψ z ≠ ⊤) :
    compositeObj f ψ (proxGradStep g ψ γ x) - compositeObj f ψ z ≤
      (1 / (2 * (γ : ℝ))) * ((1 - (γ : ℝ) * μ) * ‖x - z‖ ^ 2 -
        ‖proxGradStep g ψ γ x - z‖ ^ 2 -
        (1 - (γ : ℝ) * L) * ‖proxGradStep g ψ γ x - x‖ ^ 2) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set xPlus := proxGradStep g ψ γ x
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (gradMapping_sub_mem_subdifferential g hψ hlsc hconv hγ x) hz
  rw [innerₗ_apply_apply, gradMapping_of_pos g ψ hγ x, inner_sub_right, real_inner_smul_right]
    at hsub
  change (ψ xPlus).toReal + ((γ : ℝ)⁻¹ * ⟪z - xPlus, x - xPlus⟫ - ⟪z - xPlus, g x⟫) ≤
    (ψ z).toReal at hsub
  have hcomm1 : ⟪z - xPlus, x - xPlus⟫ = ⟪x - xPlus, z - xPlus⟫ := real_inner_comm _ _
  have hcomm2 : ⟪z - xPlus, g x⟫ = ⟪g x, z - xPlus⟫ := real_inner_comm _ _
  rw [hcomm1, hcomm2] at hsub
  have hsm := hsmooth x xPlus; have hst := hstrong x z; rw [norm_sub_rev z x] at hst
  have hinner_g : ⟪g x, xPlus - x⟫ - ⟪g x, z - x⟫ + ⟪g x, z - xPlus⟫ = 0 := by
    rw [← inner_sub_right, ← inner_add_right,
      show (xPlus - x) - (z - x) + (z - xPlus) = (0 : H) by abel, inner_zero_right]
  have hthree : 2 * ⟪x - xPlus, z - xPlus⟫ =
      ‖xPlus - x‖ ^ 2 + ‖xPlus - z‖ ^ 2 - ‖x - z‖ ^ 2 := by
    have h1 : x - z = (x - xPlus) - (z - xPlus) := by abel
    have hexp := norm_sub_sq_real (x - xPlus) (z - xPlus)
    rw [← h1, norm_sub_rev x xPlus, norm_sub_rev z xPlus] at hexp; linarith
  have hsum : compositeObj f ψ xPlus - compositeObj f ψ z ≤
      -(γ : ℝ)⁻¹ * ⟪x - xPlus, z - xPlus⟫ + L / 2 * ‖xPlus - x‖ ^ 2 - μ / 2 * ‖x - z‖ ^ 2 := by
    simp only [compositeObj_def]; linarith
  refine hsum.trans_eq ?_
  have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
  rw [show ⟪x - xPlus, z - xPlus⟫ =
    (‖xPlus - x‖ ^ 2 + ‖xPlus - z‖ ^ 2 - ‖x - z‖ ^ 2) / 2 by linarith]
  field_simp; ring

/-- **Convex three-point inequality (`μ = 0`, `γ * L ≤ 1`).** For `z` with `ψ z ≠ ⊤`,
`2 * γ * (compositeObj f ψ (proxGradStep g ψ γ x) - compositeObj f ψ z) ≤
  ‖x - z‖ ^ 2 - ‖proxGradStep g ψ γ x - z‖ ^ 2`. -/
theorem two_mul_compositeObj_proxGradStep_sub_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (x : H) {z : H} (hz : ψ z ≠ ⊤) :
    2 * (γ : ℝ) * (compositeObj f ψ (proxGradStep g ψ γ x) - compositeObj f ψ z) ≤
      ‖x - z‖ ^ 2 - ‖proxGradStep g ψ γ x - z‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hmul := mul_le_mul_of_nonneg_left (compositeObj_proxGradStep_sub_le (μ := 0) hψ hlsc hconv
    hγ hsmooth (fun u v ↦ by simpa using hf_conv u v) x hz) (by positivity : (0 : ℝ) ≤ 2 * γ)
  have hrhs : 2 * (γ : ℝ) * ((1 / (2 * (γ : ℝ))) * ((1 - (γ : ℝ) * 0) * ‖x - z‖ ^ 2 -
      ‖proxGradStep g ψ γ x - z‖ ^ 2 -
      (1 - (γ : ℝ) * L) * ‖proxGradStep g ψ γ x - x‖ ^ 2)) =
      ‖x - z‖ ^ 2 - ‖proxGradStep g ψ γ x - z‖ ^ 2 -
        (1 - (γ : ℝ) * L) * ‖proxGradStep g ψ γ x - x‖ ^ 2 := by
    have h2γ : 2 * (γ : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hrhs] at hmul
  linarith [mul_nonneg (sub_nonneg.2 hγL) (sq_nonneg ‖proxGradStep g ψ γ x - x‖)]

/-- **Sufficient descent without convexity of `f`.** For `x : H` with `ψ x ≠ ⊤`,
`compositeObj f ψ (proxGradStep g ψ γ x) ≤
  compositeObj f ψ x - γ * (1 - γ * L / 2) * ‖gradMapping g ψ γ x‖ ^ 2`. -/
theorem compositeObj_proxGradStep_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {L : ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {x : H} (hx : ψ x ≠ ⊤) :
    compositeObj f ψ (proxGradStep g ψ γ x) ≤
      compositeObj f ψ x - (γ : ℝ) * (1 - (γ : ℝ) * L / 2) * ‖gradMapping g ψ γ x‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set xPlus := proxGradStep g ψ γ x
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (gradMapping_sub_mem_subdifferential g hψ hlsc hconv hγ x) hx
  rw [innerₗ_apply_apply, gradMapping_of_pos g ψ hγ x, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hsub
  change (ψ xPlus).toReal + ((γ : ℝ)⁻¹ * ‖x - xPlus‖ ^ 2 - ⟪x - xPlus, g x⟫) ≤
    (ψ x).toReal at hsub
  have hg_inner : ⟪x - xPlus, g x⟫ = -⟪g x, xPlus - x⟫ := by
    rw [show x - xPlus = -(xPlus - x) by abel, inner_neg_left, real_inner_comm]
  rw [hg_inner] at hsub
  have hsm := hsmooth x xPlus
  have hdisp : ‖xPlus - x‖ = (γ : ℝ) * ‖gradMapping g ψ γ x‖ := norm_proxGradStep_sub_eq g ψ hγ x
  have h1 : (γ : ℝ)⁻¹ * ‖x - xPlus‖ ^ 2 = (γ : ℝ) * ‖gradMapping g ψ γ x‖ ^ 2 := by
    have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
    rw [norm_sub_rev, hdisp, mul_pow]; field_simp
  have h2 : L / 2 * ‖xPlus - x‖ ^ 2 =
      (γ : ℝ) * ((γ : ℝ) * L / 2) * ‖gradMapping g ψ γ x‖ ^ 2 := by rw [hdisp]; ring
  simp only [compositeObj_def]; linarith

end ProxGradDescent

/-! ### Sublinear $O(1/k)$, strongly convex linear, and Polyak–Łojasiewicz convergence rates -/

section ProxGradRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every iterate `proxGradIter g ψ γ x₀ k` with `1 ≤ k` lies in `{y | ψ y ≠ ⊤}`. -/
theorem apply_proxGradIter_ne_top (g : H → H) {ψ : H → EReal} {γ : ℝ≥0}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ) (x₀ : H)
    {k : ℕ} (hk : 1 ≤ k) : ψ (proxGradIter g ψ γ x₀ k) ≠ ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact apply_proxGradStep_ne_top g hψ hlsc hconv hγ _

/-- **Monotonicity of proximal-gradient objective values (`1 ≤ k`).** When `(γ : ℝ) * L ≤ 1`,
`compositeObj f ψ (proxGradIter g ψ γ x₀ (k + 1)) ≤ compositeObj f ψ (proxGradIter g ψ γ x₀ k)`. -/
theorem compositeObj_proxGradIter_succ_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {L : ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hγL : (γ : ℝ) * L ≤ 1) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj f ψ (proxGradIter g ψ γ x₀ (k + 1)) ≤
      compositeObj f ψ (proxGradIter g ψ γ x₀ k) := by
  have hdesc := compositeObj_proxGradStep_le hψ hlsc hconv hγ hsmooth
    (apply_proxGradIter_ne_top g hψ hlsc hconv hγ x₀ hk)
  rw [← proxGradIter_succ] at hdesc
  linarith [mul_nonneg (mul_nonneg (NNReal.coe_nonneg γ) (by linarith : 0 ≤ 1 - (γ : ℝ) * L / 2))
    (sq_nonneg ‖gradMapping g ψ γ (proxGradIter g ψ γ x₀ k)‖)]

/-- **Refined `O(1 / k)` proximal-gradient rate.** For `z` with `ψ z ≠ ⊤` and `1 ≤ k`,
`compositeObj f ψ (proxGradIter g ψ γ x₀ k) - compositeObj f ψ z ≤
  (‖x₀ - z‖ ^ 2 - ‖proxGradIter g ψ γ x₀ k - z‖ ^ 2) / (2 * γ * k)`. -/
theorem compositeObj_proxGradIter_sub_le_sub_div {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (x₀ : H) {z : H} (hz : ψ z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj f ψ (proxGradIter g ψ γ x₀ k) - compositeObj f ψ z ≤
      (‖x₀ - z‖ ^ 2 - ‖proxGradIter g ψ γ x₀ k - z‖ ^ 2) / (2 * (γ : ℝ) * k) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hmono_iter : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j →
      compositeObj f ψ (proxGradIter g ψ γ x₀ j) ≤
        compositeObj f ψ (proxGradIter g ψ γ x₀ i) := fun hi hij ↦ by
    induction hij with
    | refl => exact le_rfl
    | @step m him ih =>
      exact (compositeObj_proxGradIter_succ_le hψ hlsc hconv hγ hsmooth hγL x₀
        (hi.trans him)).trans ih
  have htel : ∀ n : ℕ,
      (∑ j ∈ Finset.range n,
        2 * (γ : ℝ) * (compositeObj f ψ (proxGradIter g ψ γ x₀ (j + 1)) - compositeObj f ψ z)) ≤
      ‖x₀ - z‖ ^ 2 - ‖proxGradIter g ψ γ x₀ n - z‖ ^ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, proxGradIter_succ]
      linarith [two_mul_compositeObj_proxGradStep_sub_le hψ hlsc hconv hγ hsmooth hf_conv
        hγL (proxGradIter g ψ γ x₀ n) hz]
  have hlow : (k : ℝ) * (2 * (γ : ℝ) *
      (compositeObj f ψ (proxGradIter g ψ γ x₀ k) - compositeObj f ψ z)) ≤
      ∑ j ∈ Finset.range k,
        2 * (γ : ℝ) * (compositeObj f ψ (proxGradIter g ψ γ x₀ (j + 1)) - compositeObj f ψ z) := by
    have hconst : ∑ _j ∈ Finset.range k,
        2 * (γ : ℝ) * (compositeObj f ψ (proxGradIter g ψ γ x₀ k) - compositeObj f ψ z) =
        (k : ℝ) * (2 * (γ : ℝ) *
          (compositeObj f ψ (proxGradIter g ψ γ x₀ k) - compositeObj f ψ z)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hfj := hmono_iter (Nat.le_add_left 1 j) (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith [htel k]

/-- **Sublinear `O(1 / k)` proximal-gradient convergence rate.** For `ψ z ≠ ⊤` and `1 ≤ k`,
`compositeObj f ψ (proxGradIter g ψ γ x₀ k) - compositeObj f ψ z ≤ ‖x₀ - z‖ ^ 2 / (2 * γ * k)`. -/
theorem compositeObj_proxGradIter_sub_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hf_conv : ∀ x z : H, f x + ⟪g x, z - x⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (x₀ : H) {z : H} (hz : ψ z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj f ψ (proxGradIter g ψ γ x₀ k) - compositeObj f ψ z ≤
      ‖x₀ - z‖ ^ 2 / (2 * (γ : ℝ) * k) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  exact (compositeObj_proxGradIter_sub_le_sub_div hψ hlsc hconv hγ hsmooth hf_conv hγL x₀ hz
    hk).trans (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity))

/-- **Linear iterate contraction under `μ`-strong convexity.** When `γ * μ ≤ 1`, `γ * L ≤ 1`, and
`xStar` minimizes `compositeObj f ψ` on `{y | ψ y ≠ ⊤}`,
`‖proxGradIter g ψ γ x₀ k - xStar‖ ^ 2 ≤ (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2`. -/
theorem norm_proxGradIter_sub_sq_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {L μ : ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hstrong : ∀ x z : H, f x + ⟪g x, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤ f z)
    (hγμ : (γ : ℝ) * μ ≤ 1) (hγL : (γ : ℝ) * L ≤ 1)
    {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ y : H, ψ y ≠ ⊤ → compositeObj f ψ xStar ≤ compositeObj f ψ y)
    (x₀ : H) (k : ℕ) :
    ‖proxGradIter g ψ γ x₀ k - xStar‖ ^ 2 ≤ (1 - (γ : ℝ) * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have h1γμ : 0 ≤ 1 - (γ : ℝ) * μ := sub_nonneg.2 hγμ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [proxGradIter_succ]
    set xk := proxGradIter g ψ γ x₀ k
    have hmul := mul_le_mul_of_nonneg_left
      (compositeObj_proxGradStep_sub_le hψ hlsc hconv hγ hsmooth hstrong xk hxStar_dom)
      (by positivity : (0 : ℝ) ≤ 2 * γ)
    have hrhs : 2 * (γ : ℝ) * ((1 / (2 * (γ : ℝ))) * ((1 - (γ : ℝ) * μ) * ‖xk - xStar‖ ^ 2 -
        ‖proxGradStep g ψ γ xk - xStar‖ ^ 2 -
        (1 - (γ : ℝ) * L) * ‖proxGradStep g ψ γ xk - xk‖ ^ 2)) =
        (1 - (γ : ℝ) * μ) * ‖xk - xStar‖ ^ 2 - ‖proxGradStep g ψ γ xk - xStar‖ ^ 2 -
          (1 - (γ : ℝ) * L) * ‖proxGradStep g ψ γ xk - xk‖ ^ 2 := by
      have h2γ : 2 * (γ : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrhs] at hmul
    have hf_nonneg : 0 ≤ 2 * (γ : ℝ) *
        (compositeObj f ψ (proxGradStep g ψ γ xk) - compositeObj f ψ xStar) :=
      mul_nonneg (by positivity) (sub_nonneg.2
        (hxStar_min _ (apply_proxGradStep_ne_top g hψ hlsc hconv hγ xk)))
    have hdrop := mul_nonneg (sub_nonneg.2 hγL) (sq_nonneg ‖proxGradStep g ψ γ xk - xk‖)
    calc ‖proxGradStep g ψ γ xk - xStar‖ ^ 2
        ≤ (1 - (γ : ℝ) * μ) * ‖xk - xStar‖ ^ 2 := by linarith
      _ ≤ (1 - (γ : ℝ) * μ) * ((1 - (γ : ℝ) * μ) ^ k * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih h1γμ
      _ = (1 - (γ : ℝ) * μ) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by ring

/-- **Linear objective suboptimality decay under `μ`-strong convexity (`0 < μ`).** For all `k : ℕ`,
`compositeObj f ψ (proxGradIter g ψ γ x₀ (k + 1)) - compositeObj f ψ xStar ≤
  (1 - γ * μ) ^ k / (2 * γ) * ‖x₀ - xStar‖ ^ 2`. -/
theorem compositeObj_proxGradIter_succ_sub_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {L μ : ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hstrong : ∀ x z : H, f x + ⟪g x, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤ f z)
    (hμ : 0 < μ) (hγμ : (γ : ℝ) * μ ≤ 1) (hγL : (γ : ℝ) * L ≤ 1)
    {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ y : H, ψ y ≠ ⊤ → compositeObj f ψ xStar ≤ compositeObj f ψ y)
    (x₀ : H) (k : ℕ) :
    compositeObj f ψ (proxGradIter g ψ γ x₀ (k + 1)) - compositeObj f ψ xStar ≤
      (1 - (γ : ℝ) * μ) ^ k / (2 * (γ : ℝ)) * ‖x₀ - xStar‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have h1γμ_lt : 1 - (γ : ℝ) * μ ≤ 1 := by nlinarith [mul_pos hγ' hμ]
  set xk := proxGradIter g ψ γ x₀ k; rw [proxGradIter_succ]
  have h3 := compositeObj_proxGradStep_sub_le hψ hlsc hconv hγ hsmooth hstrong xk hxStar_dom
  have hdrop1 : 0 ≤ ‖proxGradStep g ψ γ xk - xStar‖ ^ 2 := sq_nonneg _
  have hdrop2 := mul_nonneg (sub_nonneg.2 hγL) (sq_nonneg ‖proxGradStep g ψ γ xk - xk‖)
  have hstep : compositeObj f ψ (proxGradStep g ψ γ xk) - compositeObj f ψ xStar ≤
      (1 / (2 * (γ : ℝ))) * ((1 - (γ : ℝ) * μ) * ‖xk - xStar‖ ^ 2) :=
    h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hxk_le : (1 - (γ : ℝ) * μ) * ‖xk - xStar‖ ^ 2 ≤
      (1 - (γ : ℝ) * μ) ^ k * ‖x₀ - xStar‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right h1γμ_lt (sq_nonneg _)).trans
      ((one_mul _).le.trans (norm_proxGradIter_sub_sq_le hψ hlsc hconv hγ hsmooth hstrong
        hγμ hγL hxStar_dom hxStar_min x₀ k))
  exact (hstep.trans (mul_le_mul_of_nonneg_left hxk_le (by positivity))).trans_eq (by ring)

end ProxGradRates

section PolyakLojasiewiczRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Global linear convergence of gradient descent under Polyak–Łojasiewicz** without convexity or
completeness (`0 < L`, `η ∈ Ioo 0 (2 / L)`). -/
theorem sub_le_pow_mul_of_isPolyakLojasiewicz {f : E → ℝ} {g : E → E} {L μ fStar η : ℝ}
    (hL : 0 < L) (hsmooth : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hpl : IsPolyakLojasiewicz μ fStar f g) (hη : η ∈ Ioo 0 (2 / L)) (u₀ : E) (k : ℕ) :
    0 < 2 * μ * η * (1 - η * L / 2) ∧
      0 ≤ f ((fun u ↦ u - η • g u)^[k] u₀) - fStar ∧
      f ((fun u ↦ u - η • g u)^[k] u₀) - fStar ≤
        (1 - 2 * μ * η * (1 - η * L / 2)) ^ k * (f u₀ - fStar) := by
  set c := 2 * μ * η * (1 - η * L / 2)
  have hη_pos : 0 < η := hη.1
  have hηL : η * L < 2 := (lt_div_iff₀ hL).1 hη.2
  have hfac : 0 < 1 - η * L / 2 := by linarith
  have hc_pos : 0 < c := mul_pos (mul_pos (mul_pos two_pos hpl.pos) hη_pos) hfac
  have hone_step : ∀ u : E, f (u - η • g u) - fStar ≤ (1 - c) * (f u - fStar) := fun u ↦ by
    have hsm := hsmooth u (u - η • g u)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hsm
    have hgd : f (u - η • g u) ≤ f u - η * (1 - η * L / 2) * ‖g u‖ ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq u)
      (mul_nonneg hη_pos.le hfac.le)
    simp only [c]; linarith
  refine ⟨hc_pos, hpl.sub_nonneg _, ?_⟩
  rcases (hpl.sub_nonneg u₀).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    induction k with
    | zero => simp [← h0]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep := hone_step ((fun u ↦ u - η • g u)^[n] u₀)
      rwa [le_antisymm ih (hpl.sub_nonneg _), mul_zero] at hstep
  · have h1c_nonneg : 0 ≤ 1 - c :=
      nonneg_of_mul_nonneg_left ((hpl.sub_nonneg (u₀ - η • g u₀)).trans (hone_step u₀)) hpos
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hone_step _).trans (mul_le_mul_of_nonneg_left ih h1c_nonneg)

/-- **Polyak–Łojasiewicz linear convergence at `η = 1 / L`.** For all `k : ℕ`,
`0 ≤ f u_k - fStar` and `f u_k - fStar ≤ (1 - μ / L) ^ k * (f u₀ - fStar)`. -/
theorem sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz {f : E → ℝ} {g : E → E} {L μ fStar : ℝ}
    (hL : 0 < L) (hsmooth : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hpl : IsPolyakLojasiewicz μ fStar f g) (u₀ : E) (k : ℕ) :
    0 ≤ f ((fun u ↦ u - (1 / L) • g u)^[k] u₀) - fStar ∧
      f ((fun u ↦ u - (1 / L) • g u)^[k] u₀) - fStar ≤
        (1 - μ / L) ^ k * (f u₀ - fStar) := by
  have hη : 1 / L ∈ Ioo 0 (2 / L) := ⟨by positivity, div_lt_div_of_pos_right one_lt_two hL⟩
  obtain ⟨_, hnonneg, hrate⟩ := sub_le_pow_mul_of_isPolyakLojasiewicz hL hsmooth hpl hη u₀ k
  have hc : 2 * μ * (1 / L) * (1 - 1 / L * L / 2) = μ / L := by
    have hL_ne : L ≠ 0 := hL.ne'; field_simp; ring
  rw [hc] at hrate; exact ⟨hnonneg, hrate⟩

end PolyakLojasiewiczRates

/-! ### Nonconvex Polyak–Łojasiewicz potential and `[Nontrivial]` witnesses -/

section Witnesses

/-- Smooth nonconvex Polyak–Łojasiewicz scalar potential `t ↦ t ^ 2 + 3 * Real.sin t ^ 2`. -/
def plNonconvexWitness (t : ℝ) : ℝ := t ^ 2 + 3 * Real.sin t ^ 2

/-- Defining formula for `TauCeti.plNonconvexWitness`. -/
theorem plNonconvexWitness_def (t : ℝ) :
    plNonconvexWitness t = t ^ 2 + 3 * Real.sin t ^ 2 := rfl

/-- Value of `plNonconvexWitness` at `0` is `0`. -/
@[simp, grind =] theorem plNonconvexWitness_zero : plNonconvexWitness 0 = 0 := by
  simp [plNonconvexWitness_def]

/-- `plNonconvexWitness` is an even function: `plNonconvexWitness (-t) = plNonconvexWitness t`. -/
@[simp, grind =] theorem plNonconvexWitness_neg (t : ℝ) :
    plNonconvexWitness (-t) = plNonconvexWitness t := by
  rw [plNonconvexWitness_def, plNonconvexWitness_def, neg_sq, Real.sin_neg, neg_sq]

/-- `plNonconvexWitness` is everywhere nonnegative. -/
theorem plNonconvexWitness_nonneg (t : ℝ) : 0 ≤ plNonconvexWitness t := by
  rw [plNonconvexWitness_def]; positivity

/-- Exact derivative of `plNonconvexWitness`: `h'(t) = 2 * t + 3 * sin(2 * t)`. -/
theorem hasDerivAt_plNonconvexWitness (t : ℝ) :
    HasDerivAt plNonconvexWitness (2 * t + 3 * Real.sin (2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    have h := HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    have hfn : ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) = (fun s : ℝ ↦ s ^ 2) := by ext s; simp [sq]
    rwa [hfn, show 1 * t + t * 1 = 2 * t by ring] at h
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * Real.sin s ^ 2) (3 * Real.sin (2 * t)) t := by
    have h := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)
    have hfn : (Real.sin * Real.sin) = (fun s : ℝ ↦ Real.sin s ^ 2) := by ext s; simp [sq]
    rw [hfn, show Real.cos t * Real.sin t + Real.sin t * Real.cos t = Real.sin (2 * t) by
      rw [Real.sin_two_mul]; ring] at h
    exact h.const_mul (3 : ℝ)
  exact h1.add h2

/-- **Nonconvexity of `plNonconvexWitness` on `ℝ`** via midpoint `π / 2` of `π / 4, 3 * π / 4`. -/
theorem not_convexOn_plNonconvexWitness : ¬ ConvexOn ℝ univ plNonconvexWitness := by
  intro hconv
  have hmid := hconv.2 (mem_univ (Real.pi / 4)) (mem_univ (3 * Real.pi / 4))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, plNonconvexWitness_def] at hmid
  have harg : (1 / 2 : ℝ) * (Real.pi / 4) + (1 / 2) * (3 * Real.pi / 4) = Real.pi / 2 := by ring
  have h34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [harg, Real.sin_pi_div_two, Real.sin_pi_div_four, h34, hsq2] at hmid
  nlinarith [Real.pi_lt_four, Real.pi_pos]

/-- **Global Polyak–Łojasiewicz property of `plNonconvexWitness`** with parameter `1 / 32`. -/
theorem isPolyakLojasiewicz_plNonconvexWitness :
    IsPolyakLojasiewicz (1 / 32) 0 plNonconvexWitness (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) := by
  refine ⟨by norm_num, fun t ↦ ⟨by rw [plNonconvexWitness_def]; positivity, ?_⟩⟩
  rw [sub_zero, Real.norm_eq_abs, sq_abs, plNonconvexWitness_def]
  suffices hpos : ∀ s : ℝ, 0 ≤ s →
      2 * (1 / 32 : ℝ) * (s ^ 2 + 3 * Real.sin s ^ 2) ≤ (2 * s + 3 * Real.sin (2 * s)) ^ 2 by
    rcases le_total 0 t with ht | ht
    · exact hpos t ht
    · have hp := hpos (-t) (neg_nonneg.2 ht)
      have h1 : (-t) ^ 2 + 3 * Real.sin (-t) ^ 2 = t ^ 2 + 3 * Real.sin t ^ 2 := by
        rw [Real.sin_neg]; ring
      have h2 : (2 * (-t) + 3 * Real.sin (2 * (-t))) ^ 2 = (2 * t + 3 * Real.sin (2 * t)) ^ 2 := by
        rw [show 2 * (-t) = -(2 * t) by ring, Real.sin_neg]; ring
      rwa [h1, h2] at hp
  intro s hs
  by_cases h1 : s ≤ Real.pi / 2
  · have hsin2s : 0 ≤ Real.sin (2 * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith [Real.sin_sq_le_sq (x := s), sq_nonneg (Real.sin (2 * s))]
  · push Not at h1
    by_cases h2 : s ≤ 2
    · have hdiff : |Real.sin (2 * s) - Real.sin Real.pi| ≤ |2 * s - Real.pi| :=
        Real.abs_sin_sub_sin_le (2 * s) Real.pi
      rw [Real.sin_pi, sub_zero, abs_of_nonneg (by linarith : 0 ≤ 2 * s - Real.pi)] at hdiff
      nlinarith [(abs_le.1 hdiff).1, Real.pi_gt_d2, Real.sin_sq_le_one s]
    · push Not at h2
      nlinarith [Real.neg_one_le_sin (2 * s), Real.sin_sq_le_one s]

/-- Non-tautology witness for `IsPolyakLojasiewicz` on any nontrivial normed additive commutative
group `E`. -/
theorem exists_isPolyakLojasiewicz_and_not_isPolyakLojasiewicz
    {E : Type*} [NormedAddCommGroup E] [Nontrivial E] :
    (∃ (f : E → ℝ) (g : E → E), IsPolyakLojasiewicz 1 0 f g) ∧
      (∃ (f : E → ℝ) (g : E → E), ∀ μ fStar : ℝ, ¬ IsPolyakLojasiewicz μ fStar f g) := by
  refine ⟨⟨fun x ↦ ‖x‖ ^ 2 / 2, id, ⟨one_pos, fun x ↦ ⟨by positivity, by simp; linarith⟩⟩⟩,
    ⟨fun x ↦ ‖x‖ ^ 2 / 2, 0, fun μ fStar hpl ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h0 := hpl.apply_eq_of_eq_zero (x := 0) rfl
  have hv0 := hpl.apply_eq_of_eq_zero (x := v) rfl
  simp only [norm_zero, zero_pow two_ne_zero, zero_div] at h0
  rw [← h0] at hv0
  exact hv (norm_eq_zero.1 (by nlinarith [norm_nonneg v]))

/-- Active non-vacuity witness for `proxGradStep` on any nontrivial real inner product space `H`. -/
theorem exists_nontrivial_proxGradStep_descent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x₀ : H),
      IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} ∧ 0 < γ ∧
        proxGradStep g ψ γ x₀ ≠ x₀ ∧ gradMapping g ψ γ x₀ ≠ 0 ∧
        compositeObj f ψ (proxGradStep g ψ γ x₀) < compositeObj f ψ x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let ψ : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  let γ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hγ : 0 < γ := by change (0 : ℝ) < 1 / 2; norm_num
  have hstep : proxGradStep id ψ γ x₀ = (1 / 3 : ℝ) • x₀ := by
    rw [proxGradStep_def, show (γ : ℝ) = 1 / 2 from rfl, id_eq,
      show x₀ - (1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀ by module,
      proximalMap_half_norm_sq, show (γ : ℝ) = 1 / 2 from rfl, smul_smul]; norm_num
  refine ⟨f, id, ψ, γ, x₀, isProper_half_norm_sq, lowerSemicontinuous_half_norm_sq,
    convex_epigraph_half_norm_sq, hγ, ?_, ?_, ?_⟩
  · rw [hstep]; intro heq
    have hsmul : ((-2 / 3 : ℝ)) • x₀ = 0 :=
      (show (-2 / 3 : ℝ) • x₀ = (1 / 3 : ℝ) • x₀ - x₀ by module).trans (sub_eq_zero.2 heq)
    exact hx₀ ((smul_eq_zero.1 hsmul).resolve_left (by norm_num))
  · rw [gradMapping_of_pos id ψ hγ x₀, hstep, show (γ : ℝ) = 1 / 2 from rfl,
      show x₀ - (1 / 3 : ℝ) • x₀ = (2 / 3 : ℝ) • x₀ by module, smul_smul]
    exact smul_ne_zero (by norm_num) hx₀
  · rw [hstep]
    have hval1 : compositeObj f ψ ((1 / 3 : ℝ) • x₀) = ‖x₀‖ ^ 2 / 9 := by
      rw [compositeObj_coe f f]; dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; ring
    have hval0 : compositeObj f ψ x₀ = ‖x₀‖ ^ 2 := by
      rw [compositeObj_coe f f]; dsimp only [f]; ring
    rw [hval1, hval0]; linarith [sq_pos_of_pos (norm_pos_iff.2 hx₀)]

end Witnesses

end TauCeti

end

end
