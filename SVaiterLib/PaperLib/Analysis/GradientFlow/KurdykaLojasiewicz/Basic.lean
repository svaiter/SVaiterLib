/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/GradientFlow/KurdykaLojasiewicz/Basic.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/GradientFlow/KurdykaLojasiewicz/Basic.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.GradientFlow.Slope

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Desingularizing Functions, Metric KL Predicates, and Global Error Bounds

This module defines concave desingularizing functions on `[0, η)`, power Łojasiewicz profiles,
metric, local, and power Kurdyka–Łojasiewicz (`KL`) slope inequalities, and establishes their
basic calculus and global error bounds on complete metric spaces via Ekeland's variational
principle.

## Main declarations

* `TauCeti.IsDesingularizingOn`: concave desingularizing functions on `[0, η)` together with
  strict monotonicity, positivity, antitone derivative, and concave tangent inequalities.
* `TauCeti.lojasiewiczProfile`: power desingularizing profile `(c / (1 - θ)) * r ^ (1 - θ)` for
  `r > 0` and `0` for `r ≤ 0`, with derivative and concavity API.
* `TauCeti.SatisfiesMetricKLOn`, `TauCeti.HasLocalMetricKLAt`, `TauCeti.SatisfiesLojasiewiczOn`:
  metric `KL`, local `KL`, and power Łojasiewicz slope inequalities.
* `TauCeti.isDesingularizingOn_lojasiewiczProfile` and
  `TauCeti.satisfiesMetricKLOn_lojasiewiczProfile_iff`: power profile regularity and equivalence
  between metric `KL` and Łojasiewicz slope inequalities.
* `TauCeti.nonempty_and_infDist_le_of_desingularizing_kl` and
  `TauCeti.nonempty_and_infDist_le_of_lojasiewicz`: desingularized and Hölder–Łojasiewicz global
  error bounds on complete metric spaces.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Concave desingularizing functions and power profiles -/

section DesingularizingDefs

/-- A function `ψ : ℝ → ℝ` is a *concave desingularizing function on `[0, η)`* if `0 < η`,
`ψ 0 = 0`, `ψ` is continuous and concave on `Set.Ico 0 η`, and `ψ` is differentiable with strictly
positive derivative at every point of `Set.Ioo 0 η`. -/
def IsDesingularizingOn (η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  0 < η ∧ ψ 0 = 0 ∧ ContinuousOn ψ (Ico 0 η) ∧ ConcaveOn ℝ (Ico 0 η) ψ ∧
    ∀ r ∈ Ioo 0 η, DifferentiableAt ℝ ψ r ∧ 0 < deriv ψ r

/-- Defining formula of `TauCeti.IsDesingularizingOn`. -/
theorem isDesingularizingOn_def (η : ℝ) (ψ : ℝ → ℝ) :
    IsDesingularizingOn η ψ =
      (0 < η ∧ ψ 0 = 0 ∧ ContinuousOn ψ (Ico 0 η) ∧ ConcaveOn ℝ (Ico 0 η) ψ ∧
        ∀ r ∈ Ioo 0 η, DifferentiableAt ℝ ψ r ∧ 0 < deriv ψ r) := rfl

/-- Simplification equivalence for `TauCeti.IsDesingularizingOn`. -/
@[simp, grind =] theorem isDesingularizingOn_iff {η : ℝ} {ψ : ℝ → ℝ} :
    IsDesingularizingOn η ψ ↔
      0 < η ∧ ψ 0 = 0 ∧ ContinuousOn ψ (Ico 0 η) ∧ ConcaveOn ℝ (Ico 0 η) ψ ∧
        ∀ r ∈ Ioo 0 η, DifferentiableAt ℝ ψ r ∧ 0 < deriv ψ r := Iff.rfl

namespace IsDesingularizingOn

/-- The horizon `η` of a desingularizing function is strictly positive. -/
theorem eta_pos {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) : 0 < η := h.1

/-- A desingularizing function vanishes at `0`. -/
theorem map_zero {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) : ψ 0 = 0 := h.2.1

/-- A desingularizing function is continuous on `Set.Ico 0 η`. -/
theorem continuousOn {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    ContinuousOn ψ (Ico 0 η) := h.2.2.1

/-- A desingularizing function is concave on `Set.Ico 0 η`. -/
theorem concaveOn {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    ConcaveOn ℝ (Ico 0 η) ψ := h.2.2.2.1

/-- A desingularizing function is differentiable at every point of `Set.Ioo 0 η`. -/
theorem differentiableAt {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ}
    (hr : r ∈ Ioo 0 η) : DifferentiableAt ℝ ψ r := (h.2.2.2.2 r hr).1

/-- A desingularizing function has strictly positive derivative on `Set.Ioo 0 η`. -/
theorem deriv_pos {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ}
    (hr : r ∈ Ioo 0 η) : 0 < deriv ψ r := (h.2.2.2.2 r hr).2

/-- Restriction of a desingularizing function to a smaller positive horizon `0 < η' ≤ η`. -/
theorem mono {η η' : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) (hη' : 0 < η')
    (hle : η' ≤ η) : IsDesingularizingOn η' ψ :=
  ⟨hη', h.map_zero, h.continuousOn.mono (Ico_subset_Ico_right hle),
    h.concaveOn.subset (Ico_subset_Ico_right hle) (convex_Ico 0 η'),
    fun r hr ↦ h.2.2.2.2 r (Ioo_subset_Ioo_right hle hr)⟩

/-- Every concave desingularizing function on `[0, η)` is strictly increasing on `[0, η)`. -/
theorem strictMonoOn {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    StrictMonoOn ψ (Ico 0 η) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 η) h.continuousOn ?_
  rw [interior_Ico]
  exact fun _ hr ↦ h.deriv_pos hr

/-- Every concave desingularizing function on `[0, η)` is strictly positive on `(0, η)`. -/
theorem pos {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ} (hr : r ∈ Ioo 0 η) :
    0 < ψ r := by
  rw [← h.map_zero]
  exact h.strictMonoOn ⟨le_rfl, h.eta_pos⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- Every concave desingularizing function on `[0, η)` is nonnegative on `[0, η)`. -/
theorem nonneg {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {r : ℝ} (hr : r ∈ Ico 0 η) :
    0 ≤ ψ r := by
  rw [← h.map_zero]
  exact h.strictMonoOn.monotoneOn ⟨le_rfl, h.eta_pos⟩ hr hr.1

/-- The derivative of a concave desingularizing function on `[0, η)` is antitone on `(0, η)`. -/
theorem antitoneOn_deriv {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) :
    AntitoneOn (deriv ψ) (Ioo 0 η) :=
  (h.concaveOn.subset Ioo_subset_Ico_self (convex_Ioo 0 η)).antitoneOn_deriv
    fun _ hr ↦ h.differentiableAt hr

/-- **Concave tangent inequality** for a desingularizing function: for `0 ≤ a ≤ b < η` with
`0 < b`, `deriv ψ b * (b - a) ≤ ψ b - ψ a`. -/
theorem mul_sub_le_sub {η : ℝ} {ψ : ℝ → ℝ} (h : IsDesingularizingOn η ψ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < η) (hb0 : 0 < b) :
    deriv ψ b * (b - a) ≤ ψ b - ψ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hslope := h.concaveOn.deriv_le_slope ⟨ha, hlt.trans hb⟩ ⟨hb0.le, hb⟩ hlt
    (h.differentiableAt ⟨hb0, hb⟩)
  rwa [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hslope

end IsDesingularizingOn

/-- The *power desingularizing profile* `ψ_{c, θ}(r) = (c / (1 - θ)) * r ^ (1 - θ)` for `r > 0`,
extended by `0` on `(-∞, 0]`. -/
def lojasiewiczProfile (c θ r : ℝ) : ℝ :=
  if 0 < r then c / (1 - θ) * r ^ (1 - θ) else 0

/-- Defining formula of `TauCeti.lojasiewiczProfile`. -/
theorem lojasiewiczProfile_def (c θ r : ℝ) :
    lojasiewiczProfile c θ r = if 0 < r then c / (1 - θ) * r ^ (1 - θ) else 0 := rfl

/-- Evaluation of `TauCeti.lojasiewiczProfile` on strictly positive arguments `0 < r`. -/
@[grind =] theorem lojasiewiczProfile_of_pos {c θ r : ℝ} (hr : 0 < r) :
    lojasiewiczProfile c θ r = c / (1 - θ) * r ^ (1 - θ) := by
  rw [lojasiewiczProfile_def, ite_eq_left_iff]
  exact fun h ↦ absurd hr h

/-- Evaluation of `TauCeti.lojasiewiczProfile` on nonpositive arguments `r ≤ 0`. -/
@[grind =] theorem lojasiewiczProfile_of_nonpos {c θ r : ℝ} (hr : r ≤ 0) :
    lojasiewiczProfile c θ r = 0 := by
  rw [lojasiewiczProfile_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hr.not_gt

/-- `TauCeti.lojasiewiczProfile` vanishes at `0`. -/
@[simp, grind =] theorem lojasiewiczProfile_zero (c θ : ℝ) :
    lojasiewiczProfile c θ 0 = 0 :=
  lojasiewiczProfile_of_nonpos le_rfl

/-- For `θ < 1` and `0 ≤ r`, `lojasiewiczProfile c θ r` agrees with
`c / (1 - θ) * r ^ (1 - θ)`. -/
theorem lojasiewiczProfile_eq_mul_rpow_of_nonneg {c θ r : ℝ} (hθ : θ < 1) (hr : 0 ≤ r) :
    lojasiewiczProfile c θ r = c / (1 - θ) * r ^ (1 - θ) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [Real.zero_rpow (sub_ne_zero.2 hθ.ne')]
  · exact lojasiewiczProfile_of_pos hpos

/-- For `θ < 1` and `0 < r`, `lojasiewiczProfile c θ` has derivative `c * r ^ (-θ)` at `r`. -/
theorem hasDerivAt_lojasiewiczProfile {c θ r : ℝ} (hθ : θ < 1) (hr : 0 < r) :
    HasDerivAt (lojasiewiczProfile c θ) (c * r ^ (-θ)) r := by
  have hp : 1 - θ ≠ 0 := sub_ne_zero.2 hθ.ne'
  have hd : HasDerivAt (fun s : ℝ ↦ c / (1 - θ) * s ^ (1 - θ))
      (c / (1 - θ) * ((1 - θ) * r ^ (1 - θ - 1))) r := by
    simpa [mul_assoc] using
      (Real.hasDerivAt_rpow_const (x := r) (p := 1 - θ) (Or.inl hr.ne')).const_mul (c / (1 - θ))
  have heq : c / (1 - θ) * ((1 - θ) * r ^ (1 - θ - 1)) = c * r ^ (-θ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hp]
    congr 2
    ring
  rw [heq] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with _ hs
  exact lojasiewiczProfile_of_pos hs

/-- Derivative formula `deriv (lojasiewiczProfile c θ) r = c * r ^ (-θ)` for `θ < 1` and `0 < r`. -/
theorem deriv_lojasiewiczProfile {c θ r : ℝ} (hθ : θ < 1) (hr : 0 < r) :
    deriv (lojasiewiczProfile c θ) r = c * r ^ (-θ) :=
  (hasDerivAt_lojasiewiczProfile hθ hr).deriv

/-- For `0 < η`, `0 < c`, and `θ ∈ Set.Ico 0 1`, `lojasiewiczProfile c θ` is a concave
desingularizing function on `[0, η)`. -/
theorem isDesingularizingOn_lojasiewiczProfile {η c θ : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hθ : θ ∈ Ico 0 1) : IsDesingularizingOn η (lojasiewiczProfile c θ) := by
  have hp_pos : 0 < 1 - θ := sub_pos.2 hθ.2
  have hp_le : 1 - θ ≤ 1 := by linarith [hθ.1]
  have hscale_nn : 0 ≤ c / (1 - θ) := div_nonneg hc.le hp_pos.le
  have heq_Ici : EqOn (lojasiewiczProfile c θ) (fun r ↦ c / (1 - θ) * r ^ (1 - θ)) (Ici 0) :=
    fun _ hr ↦ lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 hr
  have hcont : ContinuousOn (lojasiewiczProfile c θ) (Ico 0 η) := by
    refine ContinuousOn.congr ?_ (heq_Ici.mono Ico_subset_Ici_self)
    exact continuousOn_const.mul (Real.continuous_rpow_const hp_pos.le).continuousOn
  have hconc : ConcaveOn ℝ (Ico 0 η) (lojasiewiczProfile c θ) := by
    have h1 : ConcaveOn ℝ (Ico 0 η) (fun r : ℝ ↦ c / (1 - θ) * r ^ (1 - θ)) :=
      ((Real.concaveOn_rpow hp_pos.le hp_le).smul hscale_nn).subset
        Ico_subset_Ici_self (convex_Ico 0 η)
    exact h1.congr (heq_Ici.mono Ico_subset_Ici_self).symm
  refine ⟨hη, lojasiewiczProfile_zero c θ, hcont, hconc, fun r hr ↦ ?_⟩
  have hd := hasDerivAt_lojasiewiczProfile (c := c) hθ.2 hr.1
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos hc (Real.rpow_pos_of_pos hr.1 _)⟩

end DesingularizingDefs

/-! ### Metric Kurdyka--Łojasiewicz and power Łojasiewicz slope inequalities -/

section MetricKLPredicates

variable {X : Type*} [EMetricSpace X]

/-- An extended-real energy `φ : X → EReal` satisfies the *metric Kurdyka--Łojasiewicz inequality*
on `U ⊆ X` at critical level `c_star` over `[0, η)` with desingularizing function `ψ` if
`IsDesingularizingOn η ψ` holds and every `x ∈ U` with finite energy
`(φ x).toReal ∈ Set.Ioo c_star (c_star + η)` satisfies
`1 ≤ ENNReal.ofReal (deriv ψ ((φ x).toReal - c_star)) * descendingSlope φ x`. -/
def SatisfiesMetricKLOn (φ : X → EReal) (U : Set X) (c_star η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  IsDesingularizingOn η ψ ∧
    ∀ x ∈ U, φ x ≠ ⊤ → φ x ≠ ⊥ → (φ x).toReal ∈ Ioo c_star (c_star + η) →
      1 ≤ ENNReal.ofReal (deriv ψ ((φ x).toReal - c_star)) * descendingSlope φ x

/-- Defining formula of `TauCeti.SatisfiesMetricKLOn`. -/
theorem satisfiesMetricKLOn_def (φ : X → EReal) (U : Set X) (c_star η : ℝ) (ψ : ℝ → ℝ) :
    SatisfiesMetricKLOn φ U c_star η ψ =
      (IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊤ → φ x ≠ ⊥ → (φ x).toReal ∈ Ioo c_star (c_star + η) →
          1 ≤ ENNReal.ofReal (deriv ψ ((φ x).toReal - c_star)) * descendingSlope φ x) := rfl

/-- Simplification equivalence for `TauCeti.SatisfiesMetricKLOn`. -/
@[simp, grind =] theorem satisfiesMetricKLOn_iff {φ : X → EReal} {U : Set X} {c_star η : ℝ}
    {ψ : ℝ → ℝ} :
    SatisfiesMetricKLOn φ U c_star η ψ ↔
      IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊤ → φ x ≠ ⊥ → (φ x).toReal ∈ Ioo c_star (c_star + η) →
          1 ≤ ENNReal.ofReal (deriv ψ ((φ x).toReal - c_star)) * descendingSlope φ x := Iff.rfl

namespace SatisfiesMetricKLOn

/-- The profile `ψ` in `SatisfiesMetricKLOn φ U c_star η ψ` is desingularizing on `[0, η)`. -/
theorem isDesingularizingOn {φ : X → EReal} {U : Set X} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesMetricKLOn φ U c_star η ψ) : IsDesingularizingOn η ψ := h.1

/-- Pointwise slope lower bound from `SatisfiesMetricKLOn`. -/
theorem one_le_mul_descendingSlope {φ : X → EReal} {U : Set X} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesMetricKLOn φ U c_star η ψ) {x : X} (hx : x ∈ U) (htop : φ x ≠ ⊤)
    (hbot : φ x ≠ ⊥) (hmem : (φ x).toReal ∈ Ioo c_star (c_star + η)) :
    1 ≤ ENNReal.ofReal (deriv ψ ((φ x).toReal - c_star)) * descendingSlope φ x :=
  h.2 x hx htop hbot hmem

/-- Subset monotonicity of `SatisfiesMetricKLOn`. -/
theorem mono_set {φ : X → EReal} {U V : Set X} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesMetricKLOn φ U c_star η ψ) (hVU : V ⊆ U) :
    SatisfiesMetricKLOn φ V c_star η ψ :=
  ⟨h.1, fun x hx ↦ h.2 x (hVU hx)⟩

end SatisfiesMetricKLOn

/-- An extended-real energy `φ : X → EReal` satisfies the *local metric Kurdyka--Łojasiewicz
property at `x_star`* if `φ x_star` is finite and there exist a neighborhood `U ∈ 𝓝 x_star`, a
horizon `η > 0`, and a desingularizing function `ψ` such that `SatisfiesMetricKLOn` holds on `U` at
level `(φ x_star).toReal`. -/
def HasLocalMetricKLAt (φ : X → EReal) (x_star : X) : Prop :=
  φ x_star ≠ ⊤ ∧ φ x_star ≠ ⊥ ∧
    ∃ U ∈ 𝓝 x_star, ∃ η ψ, SatisfiesMetricKLOn φ U (φ x_star).toReal η ψ

/-- Defining formula of `TauCeti.HasLocalMetricKLAt`. -/
theorem hasLocalMetricKLAt_def (φ : X → EReal) (x_star : X) :
    HasLocalMetricKLAt φ x_star =
      (φ x_star ≠ ⊤ ∧ φ x_star ≠ ⊥ ∧
        ∃ U ∈ 𝓝 x_star, ∃ η ψ, SatisfiesMetricKLOn φ U (φ x_star).toReal η ψ) := rfl

/-- Simplification equivalence for `TauCeti.HasLocalMetricKLAt`. -/
@[simp, grind =] theorem hasLocalMetricKLAt_iff {φ : X → EReal} {x_star : X} :
    HasLocalMetricKLAt φ x_star ↔
      φ x_star ≠ ⊤ ∧ φ x_star ≠ ⊥ ∧
        ∃ U ∈ 𝓝 x_star, ∃ η ψ, SatisfiesMetricKLOn φ U (φ x_star).toReal η ψ := Iff.rfl

/-- An extended-real energy `φ : X → EReal` satisfies the *Łojasiewicz slope inequality* of
exponent `θ ∈ Set.Ico 0 1` and constant `c > 0` on `U` at level `c_star` over
`(c_star, c_star + η)` (`0 < η`) if every `x ∈ U` with finite energy in `(c_star, c_star + η)`
satisfies `ENNReal.ofReal (((φ x).toReal - c_star) ^ θ) ≤ ENNReal.ofReal c * descendingSlope φ x`.
-/
def SatisfiesLojasiewiczOn (φ : X → EReal) (U : Set X) (c_star η c θ : ℝ) : Prop :=
  0 < η ∧ 0 < c ∧ θ ∈ Ico 0 1 ∧
    ∀ x ∈ U, φ x ≠ ⊤ → φ x ≠ ⊥ → (φ x).toReal ∈ Ioo c_star (c_star + η) →
      ENNReal.ofReal (((φ x).toReal - c_star) ^ θ) ≤ ENNReal.ofReal c * descendingSlope φ x

/-- Defining formula of `TauCeti.SatisfiesLojasiewiczOn`. -/
theorem satisfiesLojasiewiczOn_def (φ : X → EReal) (U : Set X) (c_star η c θ : ℝ) :
    SatisfiesLojasiewiczOn φ U c_star η c θ =
      (0 < η ∧ 0 < c ∧ θ ∈ Ico 0 1 ∧
        ∀ x ∈ U, φ x ≠ ⊤ → φ x ≠ ⊥ → (φ x).toReal ∈ Ioo c_star (c_star + η) →
          ENNReal.ofReal (((φ x).toReal - c_star) ^ θ) ≤
            ENNReal.ofReal c * descendingSlope φ x) := rfl

/-- Simplification equivalence for `TauCeti.SatisfiesLojasiewiczOn`. -/
@[simp, grind =] theorem satisfiesLojasiewiczOn_iff {φ : X → EReal} {U : Set X}
    {c_star η c θ : ℝ} :
    SatisfiesLojasiewiczOn φ U c_star η c θ ↔
      0 < η ∧ 0 < c ∧ θ ∈ Ico 0 1 ∧
        ∀ x ∈ U, φ x ≠ ⊤ → φ x ≠ ⊥ → (φ x).toReal ∈ Ioo c_star (c_star + η) →
          ENNReal.ofReal (((φ x).toReal - c_star) ^ θ) ≤
            ENNReal.ofReal c * descendingSlope φ x := Iff.rfl

/-- Subset monotonicity of `SatisfiesLojasiewiczOn`. -/
theorem SatisfiesLojasiewiczOn.mono_set {φ : X → EReal} {U V : Set X} {c_star η c θ : ℝ}
    (h : SatisfiesLojasiewiczOn φ U c_star η c θ) (hVU : V ⊆ U) :
    SatisfiesLojasiewiczOn φ V c_star η c θ :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ h.2.2.2 x (hVU hx)⟩

/-- **Equivalence between metric $\mathrm{KL}$ with power profile and the Łojasiewicz slope
inequality.** For `0 < η`, `0 < c`, and `θ ∈ Set.Ico 0 1`, `φ` satisfies `SatisfiesMetricKLOn` on
`U` with `lojasiewiczProfile c θ` if and only if `φ` satisfies `SatisfiesLojasiewiczOn` on `U` with
constant `c` and exponent `θ`. -/
theorem satisfiesMetricKLOn_lojasiewiczProfile_iff {φ : X → EReal} {U : Set X}
    {c_star η c θ : ℝ} (hη : 0 < η) (hc : 0 < c) (hθ : θ ∈ Ico 0 1) :
    SatisfiesMetricKLOn φ U c_star η (lojasiewiczProfile c θ) ↔
      SatisfiesLojasiewiczOn φ U c_star η c θ := by
  rw [satisfiesMetricKLOn_iff, satisfiesLojasiewiczOn_iff]
  refine ⟨fun ⟨_, hkl⟩ ↦ ⟨hη, hc, hθ, fun x hx htop hbot hmem ↦ ?_⟩,
    fun ⟨_, _, _, hloj⟩ ↦ ⟨isDesingularizingOn_lojasiewiczProfile hη hc hθ,
      fun x hx htop hbot hmem ↦ ?_⟩⟩
  · set r := (φ x).toReal - c_star
    have hr : 0 < r := sub_pos.2 hmem.1
    have hineq := hkl x hx htop hbot hmem
    rw [deriv_lojasiewiczProfile hθ.2 hr, ENNReal.ofReal_mul hc.le, mul_assoc] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq (bot_le : 0 ≤ ENNReal.ofReal (r ^ θ))
    have hcancel : ENNReal.ofReal (r ^ θ) * ENNReal.ofReal (r ^ (-θ)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr,
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    have hlhs : ENNReal.ofReal (r ^ θ) * 1 = ENNReal.ofReal (r ^ θ) := mul_one _
    have hrhs : ENNReal.ofReal (r ^ θ) *
        (ENNReal.ofReal c * (ENNReal.ofReal (r ^ (-θ)) * descendingSlope φ x)) =
          ENNReal.ofReal c * descendingSlope φ x := by
      calc ENNReal.ofReal (r ^ θ) *
            (ENNReal.ofReal c * (ENNReal.ofReal (r ^ (-θ)) * descendingSlope φ x))
          = ENNReal.ofReal c * ((ENNReal.ofReal (r ^ θ) * ENNReal.ofReal (r ^ (-θ))) *
              descendingSlope φ x) := by ring
        _ = ENNReal.ofReal c * descendingSlope φ x := by rw [hcancel, one_mul]
    rwa [hlhs, hrhs] at hmul
  · set r := (φ x).toReal - c_star
    have hr : 0 < r := sub_pos.2 hmem.1
    have hineq := hloj x hx htop hbot hmem
    rw [deriv_lojasiewiczProfile hθ.2 hr, ENNReal.ofReal_mul hc.le]
    have hmul := mul_le_mul_of_nonneg_left hineq (bot_le : 0 ≤ ENNReal.ofReal (r ^ (-θ)))
    have hcancel : ENNReal.ofReal (r ^ (-θ)) * ENNReal.ofReal (r ^ θ) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    have hrhs : ENNReal.ofReal (r ^ (-θ)) * (ENNReal.ofReal c * descendingSlope φ x) =
        ENNReal.ofReal c * ENNReal.ofReal (r ^ (-θ)) * descendingSlope φ x := by ring
    rwa [hcancel, hrhs] at hmul

/-- Every energy satisfying `SatisfiesLojasiewiczOn` satisfies `SatisfiesMetricKLOn` with
`lojasiewiczProfile c θ`. -/
theorem SatisfiesLojasiewiczOn.satisfiesMetricKLOn {φ : X → EReal} {U : Set X}
    {c_star η c θ : ℝ} (h : SatisfiesLojasiewiczOn φ U c_star η c θ) :
    SatisfiesMetricKLOn φ U c_star η (lojasiewiczProfile c θ) :=
  (satisfiesMetricKLOn_lojasiewiczProfile_iff h.1 h.2.1 h.2.2.1).2 h

end MetricKLPredicates

/-! ### Desingularized Kurdyka--Łojasiewicz global error bound -/

section GlobalErrorBound

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Desingularized Kurdyka--Łojasiewicz global error bound.** Let `φ : X → ℝ` be lower
semicontinuous on a complete metric space `X`, and suppose `ψ` is a concave desingularizing
function on `[0, η)` such that `1 ≤ ENNReal.ofReal (deriv ψ (φ x - c_star)) * |∂φ|(x)` whenever
`c_star < φ x < c_star + η`. If there exists `x₀ : X` with `φ x₀ < c_star + η`, then the sublevel
set `{z : X | φ z ≤ c_star}` is nonempty and every `x : X` with `φ x < c_star + η` satisfies
`Metric.infDist x {z : X | φ z ≤ c_star} ≤ ψ (max (φ x - c_star) 0)`. -/
theorem nonempty_and_infDist_le_of_desingularizing_kl {φ : X → ℝ} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (hφ : LowerSemicontinuous φ) (hψ : IsDesingularizingOn η ψ)
    (hkl : ∀ x, c_star < φ x → φ x < c_star + η →
      1 ≤ ENNReal.ofReal (deriv ψ (φ x - c_star)) *
        descendingSlope (fun z ↦ (φ z : EReal)) x)
    (hex : ∃ x₀, φ x₀ < c_star + η) :
    {z : X | φ z ≤ c_star}.Nonempty ∧
      ∀ x, φ x < c_star + η →
        Metric.infDist x {z : X | φ z ≤ c_star} ≤ ψ (max (φ x - c_star) 0) := by
  have hstep : ∀ x, φ x < c_star + η → ∀ γ ∈ Ioo (0 : ℝ) 1,
      ∃ y ∈ {z : X | φ z ≤ c_star}, γ * dist y x ≤ ψ (max (φ x - c_star) 0) := by
    intro x hx γ hγ
    rcases le_or_gt (φ x) c_star with hle | hgt
    · refine ⟨x, hle, ?_⟩
      rw [dist_self, mul_zero, max_eq_right (sub_nonpos.2 hle), hψ.map_zero]
    have hx_sub : φ x - c_star < η := by linarith
    have hx_pos : 0 < φ x - c_star := sub_pos.2 hgt
    set r₁ := (φ x - c_star + η) / 2 with hr₁_def
    have hr₁_gt : φ x - c_star < r₁ := by rw [hr₁_def]; linarith
    have hr₁_lt : r₁ < η := by rw [hr₁_def]; linarith
    have hr₁_pos : 0 < r₁ := hx_pos.trans hr₁_gt
    let F : ℝ → ℝ := fun s ↦ ψ (min (max (s - c_star) 0) r₁)
    let Φ : X → ℝ := fun z ↦ F (φ z)
    have hclamp_mem : ∀ s : ℝ, min (max (s - c_star) 0) r₁ ∈ Icc 0 r₁ := fun _ ↦
      ⟨le_min (le_max_right _ _) hr₁_pos.le, min_le_right _ _⟩
    have hF_cont : Continuous F :=
      (hψ.continuousOn.mono (Icc_subset_Ico_right hr₁_lt)).comp_continuous
        (((continuous_id.sub continuous_const).max continuous_const).min continuous_const)
        hclamp_mem
    have hF_mono : Monotone F := fun a b hab ↦
      hψ.strictMonoOn.monotoneOn (Icc_subset_Ico_right hr₁_lt (hclamp_mem a))
        (Icc_subset_Ico_right hr₁_lt (hclamp_mem b))
        (min_le_min_right r₁ (max_le_max_right 0 (sub_le_sub_right hab c_star)))
    have hΦ_lsc : LowerSemicontinuous Φ := hF_cont.comp_lowerSemicontinuous hφ hF_mono
    have hΦ_bdd : BddBelow (range Φ) := ⟨0, by
      rintro _ ⟨z, rfl⟩
      exact hψ.nonneg (Icc_subset_Ico_right hr₁_lt (hclamp_mem (φ z)))⟩
    obtain ⟨y, hy_le, hy_min⟩ :=
      hΦ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hΦ_bdd hγ.1 x
    have hΦx : Φ x = ψ (max (φ x - c_star) 0) := by
      simp only [Φ, F, max_eq_left hx_pos.le, min_eq_left hr₁_gt.le]
    have hy_mem : φ y ≤ c_star := by
      by_contra! hy_gt
      have hy_pos : 0 < φ y - c_star := sub_pos.2 hy_gt
      have hnn_mul : 0 ≤ γ * dist y x := mul_nonneg hγ.1.le dist_nonneg
      have hΦy_le : Φ y ≤ ψ (φ x - c_star) := by
        have h1 : Φ y ≤ Φ x := by linarith
        rwa [hΦx, max_eq_left hx_pos.le] at h1
      have hΦy_lt : Φ y < ψ r₁ :=
        hΦy_le.trans_lt (hψ.strictMonoOn ⟨hx_pos.le, hx_sub⟩ ⟨hr₁_pos.le, hr₁_lt⟩ hr₁_gt)
      have hy_lt_r₁ : φ y - c_star < r₁ := by
        by_contra! hge
        have heq_r₁ : Φ y = ψ r₁ := by simp only [Φ, F, max_eq_left hy_pos.le, min_eq_right hge]
        exact hΦy_lt.ne heq_r₁
      have hy_lt_η : φ y < c_star + η := by linarith
      have hΦy_eq : Φ y = ψ (φ y - c_star) := by
        simp only [Φ, F, max_eq_left hy_pos.le, min_eq_left hy_lt_r₁.le]
      have hslope_Φ : descendingSlope (fun z ↦ (Φ z : EReal)) y ≤ ENNReal.ofReal γ := by
        refine descendingSlope_le_of_eventually_le ?_
        filter_upwards [self_mem_nhdsWithin] with z hzy
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
          ← ENNReal.ofReal_mul hγ.1.le, dist_comm y z]
        exact ENNReal.ofReal_le_ofReal (by linarith [hy_min z hzy])
      have hopen : {z : X | c_star < φ z} ∈ 𝓝 y := (hφ.isOpen_preimage c_star).mem_nhds hy_gt
      have hchain : ENNReal.ofReal (deriv ψ (φ y - c_star)) *
          descendingSlope (fun z ↦ (φ z : EReal)) y ≤
            descendingSlope (fun z ↦ (Φ z : EReal)) y := by
        rw [descendingSlope_coe, descendingSlope_coe,
          ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        refine limsup_le_limsup ?_
        filter_upwards [nhdsWithin_le_nhds hopen] with z (hz : c_star < φ z)
        rw [← mul_div_assoc]
        refine ENNReal.div_le_div_right ?_ _
        have hd_pos : 0 < deriv ψ (φ y - c_star) := hψ.deriv_pos ⟨hy_pos, by linarith⟩
        rw [← ENNReal.ofReal_mul hd_pos.le]
        rcases le_or_gt (φ z) (φ y) with hzy | hyz
        · refine ENNReal.ofReal_le_ofReal ?_
          have hz_pos : 0 < φ z - c_star := sub_pos.2 hz
          have hz_lt_r₁ : φ z - c_star < r₁ := (sub_le_sub_right hzy c_star).trans_lt hy_lt_r₁
          have hΦz_eq : Φ z = ψ (φ z - c_star) := by
            simp only [Φ, F, max_eq_left hz_pos.le, min_eq_left hz_lt_r₁.le]
          rw [hΦy_eq, hΦz_eq]
          have htan := hψ.mul_sub_le_sub hz_pos.le (sub_le_sub_right hzy c_star)
            (hy_lt_r₁.trans hr₁_lt) hy_pos
          linarith
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd_pos.le (by linarith))]
          exact bot_le
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ :=
        ((hkl y hy_gt hy_lt_η).trans hchain).trans hslope_Φ
      have hγ_ge : 1 ≤ γ := by
        rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hγ.1.le] at h1_le
      exact hγ.2.not_ge hγ_ge
    have hΦy_zero : Φ y = 0 := by
      simp only [Φ, F, max_eq_right (sub_nonpos.2 hy_mem), min_eq_left hr₁_pos.le, hψ.map_zero]
    exact ⟨y, hy_mem, by linarith⟩
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨y₀, hy₀, -⟩ := hstep x₀ hx₀ (1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨⟨y₀, hy₀⟩, fun x hx ↦ ?_⟩
  have hlim : Tendsto (fun γ : ℝ ↦ γ * Metric.infDist x {z : X | φ z ≤ c_star})
      (𝓝[<] 1) (𝓝 (Metric.infDist x {z : X | φ z ≤ c_star})) := by
    have hc : Continuous (fun γ : ℝ ↦ γ * Metric.infDist x {z : X | φ z ≤ c_star}) :=
      continuous_id.mul continuous_const
    exact (hc.tendsto' 1 _ (one_mul _)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ hγ
  obtain ⟨y, hy, hydist⟩ := hstep x hx γ hγ
  calc γ * Metric.infDist x {z : X | φ z ≤ c_star}
      ≤ γ * dist x y := mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) hγ.1.le
    _ = γ * dist y x := by rw [dist_comm]
    _ ≤ ψ (max (φ x - c_star) 0) := hydist

/-- **Hölder--Łojasiewicz global error bound.** Power specialization of
`TauCeti.nonempty_and_infDist_le_of_desingularizing_kl` under the Łojasiewicz slope inequality
`ENNReal.ofReal ((φ x - c_star) ^ θ) ≤ ENNReal.ofReal c * |∂φ|(x)` (`0 < η`, `0 < c`,
`θ ∈ Set.Ico 0 1`). -/
theorem nonempty_and_infDist_le_of_lojasiewicz {φ : X → ℝ} {c_star η c θ : ℝ}
    (hφ : LowerSemicontinuous φ) (hη : 0 < η) (hc : 0 < c) (hθ : θ ∈ Ico 0 1)
    (hloj : ∀ x, c_star < φ x → φ x < c_star + η →
      ENNReal.ofReal ((φ x - c_star) ^ θ) ≤
        ENNReal.ofReal c * descendingSlope (fun z ↦ (φ z : EReal)) x)
    (hex : ∃ x₀, φ x₀ < c_star + η) :
    {z : X | φ z ≤ c_star}.Nonempty ∧
      ∀ x, φ x < c_star + η →
        Metric.infDist x {z : X | φ z ≤ c_star} ≤
          c / (1 - θ) * max (φ x - c_star) 0 ^ (1 - θ) := by
  have hkl_univ : SatisfiesLojasiewiczOn (fun z ↦ (φ z : EReal)) univ c_star η c θ := by
    refine ⟨hη, hc, hθ, fun x _ _ _ hmem ↦ ?_⟩
    rw [EReal.toReal_coe] at hmem
    exact hloj x hmem.1 hmem.2
  have hmkl := hkl_univ.satisfiesMetricKLOn
  obtain ⟨hne, hbd⟩ := nonempty_and_infDist_le_of_desingularizing_kl hφ hmkl.1
    (fun x hgt hlt ↦ by
      simpa using hmkl.2 x (mem_univ x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ⟨hgt, hlt⟩) hex
  refine ⟨hne, fun x hx ↦ ?_⟩
  rw [← lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 (le_max_right _ _)]
  exact hbd x hx

end GlobalErrorBound

end TauCeti

end

end
