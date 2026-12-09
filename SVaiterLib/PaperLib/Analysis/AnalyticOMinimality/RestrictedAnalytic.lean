/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/RestrictedAnalytic.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/RestrictedAnalytic.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Geometry.RealAnalytic.SemianalyticMap
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import SVaiterLib.PaperLib.Geometry.RealAnalytic.OneDim
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Restricted Real-Analytic Functions and Compact Semianalytic O-Minimality

Unrestricted entire functions such as $\sin \colon \mathbb{R} \to \mathbb{R}$ exhibit infinitely
many isolated zeros and destroy one-dimensional o-minimality, whereas restricting real-analytic
functions to compact intervals $[a, b] \subseteq \mathbb{R}$ and extending them by zero outside
$[a, b]$ eliminates infinite oscillation while preserving rich local analyticity and global
semianalyticity. This module develops the algebraic, differential, and semianalytic theory of
compact-interval restricted real-analytic functions on $\mathbb{R}$, proves the exact
finite-frontier and finite-component characterizations of finite unions of points and open
intervals on $\mathbb{R}$, establishes bounded and cobounded semianalytic o-minimality, and deduces
uniform compact fiber finiteness together with the dichotomy between $\mathcal{R}_{[a,b]}(\sin)$
and global $\sin$.

## Main declarations

- `Real.restrictIcc`, `Real.IsRestrictedAnalyticIcc`,
  `Real.restrictedAnalyticNonUnitalSubalgebra`: compact-interval zero-extension
  $\mathcal{R}_{[a,b]}(f)$, the restricted real-analytic predicate on $[a, b]$, and its bundled
  `NonUnitalSubalgebra ℝ (ℝ → ℝ)`.
- `Real.IsRestrictedAnalyticIcc.isSemianalyticMap`,
  `Real.IsRestrictedAnalyticIcc.isSemianalytic_preimage`,
  `Real.IsRestrictedAnalyticIcc.isFiniteUnionOfPointsAndIntervals_preimage`: global graph
  semianalyticity and o-minimal preimage stability of restricted real-analytic maps.
- `Set.isFiniteUnionOfPointsAndIntervals_iff_finite_frontier`,
  `Set.isFiniteUnionOfPointsAndIntervals_iff_finite_connectedComponentIn`,
  `TauCeti.IsSemianalytic.isFiniteUnionOfPointsAndIntervals_iff_isBounded_frontier`: exact
  topological frontier and connected-component characterizations of finite unions of points and
  open intervals on $\mathbb{R}$.
- `Bornology.IsBounded.isFiniteUnionOfPointsAndIntervals_of_isSemianalytic`,
  `TauCeti.IsSemianalytic.isFiniteUnionOfPointsAndIntervals_of_isBounded_compl`: bounded and
  cobounded semianalytic o-minimality on $\mathbb{R}$.
- `AnalyticOnNhd.finite_fiber_of_isCompact_of_not_const`,
  `AnalyticOnNhd.isFiniteUnionOfPointsAndIntervals_inter_preimage`: uniform compact fiber
  finiteness and bounded semianalytic preimage o-minimality for real-analytic functions.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### Zero-extension and restricted real-analytic functions on compact intervals -/

/-- The compact-interval restriction (zero-extension outside `[a, b]`) of a real function
`f : ℝ → ℝ`, taking the value `f x` for `x ∈ Set.Icc a b` and `0` for `x ∉ Set.Icc a b`. -/
noncomputable def restrictIcc (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Icc a b then f x else 0

/-- Function-level definitional equality for `Real.restrictIcc`. -/
lemma restrictIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    restrictIcc a b f = fun x ↦ if x ∈ Icc a b then f x else 0 := rfl

/-- Pointwise evaluation formula for `Real.restrictIcc`. -/
lemma restrictIcc_apply (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    restrictIcc a b f x = if x ∈ Icc a b then f x else 0 := rfl

/-- On `[a, b]`, `Real.restrictIcc a b f` agrees with `f`. -/
@[simp, grind =]
theorem restrictIcc_apply_of_mem {a b : ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    restrictIcc a b f x = f x :=
  ite_eq_left hx

/-- Outside `[a, b]`, `Real.restrictIcc a b f` vanishes. -/
@[simp, grind =]
theorem restrictIcc_apply_of_notMem {a b : ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∉ Icc a b) :
    restrictIcc a b f x = 0 :=
  ite_eq_right hx

/-- `Real.restrictIcc a b f` coincides with Mathlib's set indicator `(Set.Icc a b).indicator f`. -/
theorem restrictIcc_eq_indicator (a b : ℝ) (f : ℝ → ℝ) :
    restrictIcc a b f = (Icc a b).indicator f := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Compact-interval zero-extension is idempotent. -/
@[simp, grind =]
theorem restrictIcc_idem (a b : ℝ) (f : ℝ → ℝ) :
    restrictIcc a b (restrictIcc a b f) = restrictIcc a b f := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- When `b < a`, the interval `[a, b]` is empty and `Real.restrictIcc a b f` is identically `0`. -/
theorem restrictIcc_of_lt {a b : ℝ} (hab : b < a) (f : ℝ → ℝ) :
    restrictIcc a b f = 0 := by
  ext x
  have hx : x ∉ Icc a b := by
    rw [Icc_eq_empty_of_lt hab]
    exact notMem_empty x
  simp [hx]

/-- Restricting the zero function to `[a, b]` yields the zero function. -/
@[simp]
theorem restrictIcc_zero (a b : ℝ) : restrictIcc a b (0 : ℝ → ℝ) = 0 := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- `Real.restrictIcc a b f` depends only on the values of `f` on `Set.Icc a b`. -/
theorem restrictIcc_congr {a b : ℝ} {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ (Icc a b)) :
    restrictIcc a b f₁ = restrictIcc a b f₂ := by
  ext x
  by_cases hx : x ∈ Icc a b
  · simp [hx, h hx]
  · simp [hx]

/-- `Real.restrictIcc a b f` agrees with `f` on `Set.Icc a b`. -/
theorem eqOn_restrictIcc (a b : ℝ) (f : ℝ → ℝ) :
    EqOn (restrictIcc a b f) f (Icc a b) :=
  fun _ hx ↦ restrictIcc_apply_of_mem f hx

/-- Restricting successively to a subinterval `[a', b'] ⊆ [a, b]` absorbs the outer restriction. -/
theorem restrictIcc_restrictIcc_of_subset {a b a' b' : ℝ} (hsub : Icc a' b' ⊆ Icc a b)
    (f : ℝ → ℝ) : restrictIcc a' b' (restrictIcc a b f) = restrictIcc a' b' f := by
  ext x
  by_cases hx : x ∈ Icc a' b'
  · simp [hx, hsub hx]
  · simp [hx]

/-- A function `g : ℝ → ℝ` is a *restricted real-analytic function on `[a, b]`* if there exists a
function `f : ℝ → ℝ` real-analytic on an open neighborhood of `[a, b]` (that is, analytic at every
point of `[a, b]`) such that `g = Real.restrictIcc a b f`. -/
def IsRestrictedAnalyticIcc (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Icc a b) ∧ g = restrictIcc a b f

/-- Propositional definitional equality for `Real.IsRestrictedAnalyticIcc`. -/
lemma isRestrictedAnalyticIcc_def (a b : ℝ) (g : ℝ → ℝ) :
    IsRestrictedAnalyticIcc a b g =
      (∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Icc a b) ∧ g = restrictIcc a b f) := rfl

/-- Unfolding characterization of `Real.IsRestrictedAnalyticIcc`. -/
@[simp, grind =]
theorem isRestrictedAnalyticIcc_iff {a b : ℝ} {g : ℝ → ℝ} :
    IsRestrictedAnalyticIcc a b g ↔
      ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Icc a b) ∧ g = restrictIcc a b f := Iff.rfl

/-- If `f : ℝ → ℝ` is real-analytic at every point of `[a, b]`, then `Real.restrictIcc a b f` is
restricted real-analytic on `[a, b]`. -/
theorem _root_.AnalyticOnNhd.isRestrictedAnalyticIcc {a b : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc a b)) : IsRestrictedAnalyticIcc a b (restrictIcc a b f) :=
  ⟨f, hf, rfl⟩

/-- Every restricted real-analytic function on `[a, b]` vanishes outside `[a, b]`. -/
theorem IsRestrictedAnalyticIcc.apply_eq_zero_of_notMem {a b : ℝ} {g : ℝ → ℝ}
    (hg : IsRestrictedAnalyticIcc a b g) {x : ℝ} (hx : x ∉ Icc a b) : g x = 0 := by
  obtain ⟨f, -, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  exact restrictIcc_apply_of_notMem f hx

/-- Every restricted real-analytic function on `[a, b]` is real-analytic on the open interior
`(a, b)`. -/
theorem IsRestrictedAnalyticIcc.analyticOnNhd_Ioo {a b : ℝ} {g : ℝ → ℝ}
    (hg : IsRestrictedAnalyticIcc a b g) : AnalyticOnNhd ℝ g (Ioo a b) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  intro x hx
  refine (hf x (Ioo_subset_Icc_self hx)).congr ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (restrictIcc_apply_of_mem f (Ioo_subset_Icc_self hy)).symm

/-- For every `a, b : ℝ`, the restricted sine function `Real.restrictIcc a b Real.sin` is
restricted real-analytic on `[a, b]`. -/
theorem isRestrictedAnalyticIcc_sin (a b : ℝ) :
    IsRestrictedAnalyticIcc a b (restrictIcc a b Real.sin) :=
  Real.analyticOnNhd_sin.isRestrictedAnalyticIcc

/-- Non-vacuity witness: there exists a nonzero function `g : ℝ → ℝ` that is restricted
real-analytic on `[0, 1]`. -/
theorem exists_ne_zero_and_isRestrictedAnalyticIcc :
    ∃ g : ℝ → ℝ, g ≠ 0 ∧ IsRestrictedAnalyticIcc 0 1 g := by
  refine ⟨restrictIcc 0 1 Real.sin, fun h0 ↦ ?_, isRestrictedAnalyticIcc_sin 0 1⟩
  have hval : restrictIcc 0 1 Real.sin 1 = 0 := congrFun h0 1
  rw [restrictIcc_apply_of_mem Real.sin ⟨zero_le_one, le_rfl⟩] at hval
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' hval

/-- The global constant function `1 : ℝ → ℝ` is never restricted real-analytic on `[a, b]` because
it does not vanish outside `[a, b]`. -/
theorem not_isRestrictedAnalyticIcc_one (a b : ℝ) :
    ¬ IsRestrictedAnalyticIcc a b (1 : ℝ → ℝ) := by
  intro hg
  have hx : max a b + 1 ∉ Icc a b := fun hmem ↦ by
    linarith [le_max_right a b, hmem.2]
  have h0 := hg.apply_eq_zero_of_notMem hx
  norm_num at h0

/-- Although `Real.restrictIcc (-1) 1 abs` vanishes outside `[-1, 1]` and is globally semianalytic,
it is not restricted real-analytic on `[-1, 1]` because `abs` is not differentiable at `0`. -/
theorem not_isRestrictedAnalyticIcc_restrictIcc_abs :
    ¬ IsRestrictedAnalyticIcc (-1) 1 (restrictIcc (-1) 1 abs) := by
  rintro ⟨f, hf, hfg⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have heq : f =ᶠ[𝓝 (0 : ℝ)] abs := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    have hval := congrFun hfg x
    simpa only [restrictIcc_apply_of_mem _ hx] using hval.symm
  exact TauCeti.not_analyticAt_abs_zero ((hf 0 h0_mem).congr heq)

/-- Non-tautology witness: for every `a, b : ℝ`, there exists `g : ℝ → ℝ` that is not restricted
real-analytic on `[a, b]`. -/
theorem exists_not_isRestrictedAnalyticIcc (a b : ℝ) :
    ∃ g : ℝ → ℝ, ¬ IsRestrictedAnalyticIcc a b g :=
  ⟨1, not_isRestrictedAnalyticIcc_one a b⟩

/-! ### Algebraic, differential, and polynomial-composition closure -/

/-- Support-and-extension characterization: `g : ℝ → ℝ` is restricted real-analytic on `[a, b]` if
and only if `g` vanishes outside `[a, b]` and agrees on `[a, b]` with some function analytic at
every point of `[a, b]`. -/
theorem isRestrictedAnalyticIcc_iff_eqOn_and_support {a b : ℝ} {g : ℝ → ℝ} :
    IsRestrictedAnalyticIcc a b g ↔
      (∀ x ∉ Icc a b, g x = 0) ∧ ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Icc a b) ∧ EqOn g f (Icc a b) := by
  refine ⟨fun hg ↦ ?_, fun ⟨hsupp, f, hf, heq⟩ ↦ ⟨f, hf, ?_⟩⟩
  · obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
    exact ⟨fun _ hx ↦ restrictIcc_apply_of_notMem f hx, f, hf, eqOn_restrictIcc a b f⟩
  · ext x
    by_cases hx : x ∈ Icc a b
    · rw [restrictIcc_apply_of_mem f hx, heq hx]
    · rw [restrictIcc_apply_of_notMem f hx, hsupp x hx]

/-- On a degenerate empty interval (`b < a`), `g` is restricted real-analytic on `[a, b]` if and
only if `g = 0`. -/
theorem isRestrictedAnalyticIcc_of_lt {a b : ℝ} (hab : b < a) {g : ℝ → ℝ} :
    IsRestrictedAnalyticIcc a b g ↔ g = 0 := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨f, -, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
    exact restrictIcc_of_lt hab f
  · rintro rfl
    exact ⟨0, analyticOnNhd_const, (restrictIcc_zero a b).symm⟩

/-- Pointwise addition commutes with `Real.restrictIcc`. -/
theorem restrictIcc_add (a b : ℝ) (f₁ f₂ : ℝ → ℝ) :
    restrictIcc a b (f₁ + f₂) = restrictIcc a b f₁ + restrictIcc a b f₂ := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Pointwise negation commutes with `Real.restrictIcc`. -/
theorem restrictIcc_neg (a b : ℝ) (f : ℝ → ℝ) :
    restrictIcc a b (-f) = -restrictIcc a b f := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Pointwise subtraction commutes with `Real.restrictIcc`. -/
theorem restrictIcc_sub (a b : ℝ) (f₁ f₂ : ℝ → ℝ) :
    restrictIcc a b (f₁ - f₂) = restrictIcc a b f₁ - restrictIcc a b f₂ := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Real scalar multiplication commutes with `Real.restrictIcc`. -/
theorem restrictIcc_smul (a b c : ℝ) (f : ℝ → ℝ) :
    restrictIcc a b (c • f) = c • restrictIcc a b f := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Pointwise multiplication commutes with `Real.restrictIcc`. -/
theorem restrictIcc_mul (a b : ℝ) (f₁ f₂ : ℝ → ℝ) :
    restrictIcc a b (f₁ * f₂) = restrictIcc a b f₁ * restrictIcc a b f₂ := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Nonzero natural-number powers commute with `Real.restrictIcc`. -/
theorem restrictIcc_pow_of_ne_zero (a b : ℝ) (f : ℝ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    restrictIcc a b (f ^ n) = restrictIcc a b f ^ n := by
  ext x
  by_cases hx : x ∈ Icc a b
  · simp [hx]
  · simp [hx, zero_pow hn]

namespace IsRestrictedAnalyticIcc

/-- The zero function is restricted real-analytic on `[a, b]`. -/
theorem zero (a b : ℝ) : IsRestrictedAnalyticIcc a b 0 :=
  ⟨0, analyticOnNhd_const, (restrictIcc_zero a b).symm⟩

/-- The interval indicator `Real.restrictIcc a b 1` is restricted real-analytic on `[a, b]`. -/
theorem indicator_one (a b : ℝ) : IsRestrictedAnalyticIcc a b (restrictIcc a b 1) :=
  analyticOnNhd_const.isRestrictedAnalyticIcc

/-- Restricted real-analytic functions on `[a, b]` are closed under pointwise addition. -/
theorem add {a b : ℝ} {g₁ g₂ : ℝ → ℝ} (hg₁ : IsRestrictedAnalyticIcc a b g₁)
    (hg₂ : IsRestrictedAnalyticIcc a b g₂) : IsRestrictedAnalyticIcc a b (g₁ + g₂) := by
  obtain ⟨f₁, hf₁, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg₁
  obtain ⟨f₂, hf₂, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg₂
  exact ⟨f₁ + f₂, hf₁.add hf₂, (restrictIcc_add a b f₁ f₂).symm⟩

/-- Restricted real-analytic functions on `[a, b]` are closed under pointwise negation. -/
theorem neg {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g) :
    IsRestrictedAnalyticIcc a b (-g) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  exact ⟨-f, hf.neg, (restrictIcc_neg a b f).symm⟩

/-- Restricted real-analytic functions on `[a, b]` are closed under pointwise subtraction. -/
theorem sub {a b : ℝ} {g₁ g₂ : ℝ → ℝ} (hg₁ : IsRestrictedAnalyticIcc a b g₁)
    (hg₂ : IsRestrictedAnalyticIcc a b g₂) : IsRestrictedAnalyticIcc a b (g₁ - g₂) := by
  obtain ⟨f₁, hf₁, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg₁
  obtain ⟨f₂, hf₂, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg₂
  exact ⟨f₁ - f₂, hf₁.sub hf₂, (restrictIcc_sub a b f₁ f₂).symm⟩

/-- Restricted real-analytic functions on `[a, b]` are closed under real scalar multiplication. -/
theorem smul {a b : ℝ} (c : ℝ) {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g) :
    IsRestrictedAnalyticIcc a b (c • g) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  have hcf : AnalyticOnNhd ℝ (c • f) (Icc a b) :=
    (Pi.smul_def c f).symm ▸ (analyticOnNhd_const (v := c)).smul hf
  exact ⟨c • f, hcf, (restrictIcc_smul a b c f).symm⟩

/-- Restricted real-analytic functions on `[a, b]` are closed under pointwise multiplication. -/
theorem mul {a b : ℝ} {g₁ g₂ : ℝ → ℝ} (hg₁ : IsRestrictedAnalyticIcc a b g₁)
    (hg₂ : IsRestrictedAnalyticIcc a b g₂) : IsRestrictedAnalyticIcc a b (g₁ * g₂) := by
  obtain ⟨f₁, hf₁, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg₁
  obtain ⟨f₂, hf₂, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg₂
  exact ⟨f₁ * f₂, hf₁.mul hf₂, (restrictIcc_mul a b f₁ f₂).symm⟩

/-- Restricted real-analytic functions on `[a, b]` are closed under nonzero natural-number powers
`g ^ n` (`n ≠ 0`). -/
theorem pow_of_ne_zero {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g)
    {n : ℕ} (hn : n ≠ 0) : IsRestrictedAnalyticIcc a b (g ^ n) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  exact ⟨f ^ n, hf.pow n, (restrictIcc_pow_of_ne_zero a b f hn).symm⟩

/-- Right internal identity law: `Real.restrictIcc a b 1` acts as a multiplicative identity on
restricted real-analytic functions on `[a, b]`. -/
theorem mul_indicator_one {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g) :
    g * restrictIcc a b 1 = g := by
  ext x
  by_cases hx : x ∈ Icc a b
  · simp [hx]
  · simp [hx, hg.apply_eq_zero_of_notMem hx]

/-- Left internal identity law: `Real.restrictIcc a b 1` acts as a multiplicative identity on
restricted real-analytic functions on `[a, b]`. -/
theorem indicator_one_mul {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g) :
    restrictIcc a b 1 * g = g := by
  rw [mul_comm]
  exact hg.mul_indicator_one

end IsRestrictedAnalyticIcc

/-- Pointwise negation preserves and reflects `Real.IsRestrictedAnalyticIcc`. -/
theorem isRestrictedAnalyticIcc_neg_iff {a b : ℝ} {g : ℝ → ℝ} :
    IsRestrictedAnalyticIcc a b (-g) ↔ IsRestrictedAnalyticIcc a b g :=
  ⟨fun h ↦ neg_neg g ▸ h.neg, IsRestrictedAnalyticIcc.neg⟩

/-- Sharpness of `n ≠ 0` in `Real.IsRestrictedAnalyticIcc.pow_of_ne_zero`: the zeroth power
`g ^ 0 = 1` is never restricted real-analytic on `[a, b]`. -/
theorem not_isRestrictedAnalyticIcc_pow_zero (a b : ℝ) (g : ℝ → ℝ) :
    ¬ IsRestrictedAnalyticIcc a b (g ^ 0) := by
  rw [pow_zero]
  exact not_isRestrictedAnalyticIcc_one a b

/-- The non-unital commutative `ℝ`-subalgebra of `ℝ → ℝ` consisting of restricted real-analytic
functions on `[a, b]`. -/
noncomputable def restrictedAnalyticNonUnitalSubalgebra (a b : ℝ) :
    NonUnitalSubalgebra ℝ (ℝ → ℝ) where
  carrier := {g : ℝ → ℝ | IsRestrictedAnalyticIcc a b g}
  zero_mem' := .zero a b
  add_mem' hg₁ hg₂ := hg₁.add hg₂
  mul_mem' hg₁ hg₂ := hg₁.mul hg₂
  smul_mem' c _ hg := hg.smul c

/-- Membership characterization for `Real.restrictedAnalyticNonUnitalSubalgebra`. -/
@[simp, grind =]
theorem mem_restrictedAnalyticNonUnitalSubalgebra_iff {a b : ℝ} {g : ℝ → ℝ} :
    g ∈ restrictedAnalyticNonUnitalSubalgebra a b ↔ IsRestrictedAnalyticIcc a b g := Iff.rfl

/-- Coercion to `Set (ℝ → ℝ)` of `Real.restrictedAnalyticNonUnitalSubalgebra`. -/
@[simp]
theorem coe_restrictedAnalyticNonUnitalSubalgebra (a b : ℝ) :
    (restrictedAnalyticNonUnitalSubalgebra a b : Set (ℝ → ℝ)) =
      {g : ℝ → ℝ | IsRestrictedAnalyticIcc a b g} := rfl

/-- Differential closure: if `f : ℝ → ℝ` is real-analytic on a neighborhood of `[a, b]`, then the
restricted derivative `Real.restrictIcc a b (deriv f)` is restricted real-analytic on `[a, b]`. -/
theorem _root_.AnalyticOnNhd.isRestrictedAnalyticIcc_deriv {a b : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc a b)) :
    IsRestrictedAnalyticIcc a b (restrictIcc a b (deriv f)) :=
  hf.deriv.isRestrictedAnalyticIcc

/-- Iterated differential closure: if `f : ℝ → ℝ` is real-analytic on a neighborhood of `[a, b]`,
then `Real.restrictIcc a b (deriv^[n] f)` is restricted real-analytic on `[a, b]` for every
`n : ℕ`. -/
theorem _root_.AnalyticOnNhd.isRestrictedAnalyticIcc_iterated_deriv {a b : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc a b)) (n : ℕ) :
    IsRestrictedAnalyticIcc a b (restrictIcc a b (deriv^[n] f)) :=
  (hf.iterated_deriv n).isRestrictedAnalyticIcc

namespace IsRestrictedAnalyticIcc

/-- Subinterval restriction: if `[a', b'] ⊆ [a, b]` and `g` is restricted real-analytic on `[a, b]`,
then `Real.restrictIcc a' b' g` is restricted real-analytic on `[a', b']`. -/
theorem restrict_subset {a b a' b' : ℝ} (hsub : Icc a' b' ⊆ Icc a b) {g : ℝ → ℝ}
    (hg : IsRestrictedAnalyticIcc a b g) :
    IsRestrictedAnalyticIcc a' b' (restrictIcc a' b' g) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  rw [restrictIcc_restrictIcc_of_subset hsub f]
  exact (hf.mono hsub).isRestrictedAnalyticIcc

/-- Positive-slope affine pullback: if `0 < c` and `g` is restricted real-analytic on `[a, b]`,
then `x ↦ g (c * x + d)` is restricted real-analytic on `[(a - d) / c, (b - d) / c]`. -/
theorem comp_mul_add_of_pos {a b c d : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : IsRestrictedAnalyticIcc a b g) :
    IsRestrictedAnalyticIcc ((a - d) / c) ((b - d) / c) (fun x ↦ g (c * x + d)) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  have haff : AnalyticOnNhd ℝ (fun x : ℝ ↦ c * x + d) (Icc ((a - d) / c) ((b - d) / c)) :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
  have hmem : ∀ x : ℝ, x ∈ Icc ((a - d) / c) ((b - d) / c) ↔ c * x + d ∈ Icc a b := fun x ↦ by
    simp only [mem_Icc, div_le_iff₀ hc, le_div_iff₀ hc]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨fun x ↦ f (c * x + d), hf.comp haff fun x hx ↦ (hmem x).1 hx, ?_⟩
  ext x
  by_cases hx : x ∈ Icc ((a - d) / c) ((b - d) / c)
  · simp [hx, (hmem x).1 hx]
  · have hx' : c * x + d ∉ Icc a b := fun h ↦ hx ((hmem x).2 h)
    simp [hx, hx']

/-- Polynomial post-composition: for every polynomial `P : Polynomial ℝ` with `P.eval 0 = 0`, if
`g` is restricted real-analytic on `[a, b]`, then `x ↦ P.eval (g x)` is restricted real-analytic
on `[a, b]`. -/
theorem eval_comp {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g)
    {P : Polynomial ℝ} (hP : P.eval 0 = 0) :
    IsRestrictedAnalyticIcc a b (fun x ↦ P.eval (g x)) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  have hPf : AnalyticOnNhd ℝ (fun x ↦ P.eval (f x)) (Icc a b) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using hf.aeval_polynomial P
  refine ⟨fun x ↦ P.eval (f x), hPf, ?_⟩
  ext x
  by_cases hx : x ∈ Icc a b
  · simp [hx]
  · simp [hx, hP]

/-- Exact vanishing-at-zero criterion for polynomial post-composition: given a restricted
real-analytic function `g` on `[a, b]` and any polynomial `P : Polynomial ℝ`, the composite
`x ↦ P.eval (g x)` is restricted real-analytic on `[a, b]` if and only if `P.eval 0 = 0`. -/
theorem isRestrictedAnalyticIcc_eval_comp_iff {a b : ℝ} {g : ℝ → ℝ}
    (hg : IsRestrictedAnalyticIcc a b g) {P : Polynomial ℝ} :
    IsRestrictedAnalyticIcc a b (fun x ↦ P.eval (g x)) ↔ P.eval 0 = 0 := by
  refine ⟨fun hPg ↦ ?_, hg.eval_comp⟩
  have hx : max a b + 1 ∉ Icc a b := fun hmem ↦ by
    linarith [le_max_right a b, hmem.2]
  have hval := hPg.apply_eq_zero_of_notMem hx
  simpa only [hg.apply_eq_zero_of_notMem hx] using hval

/-! ### Semianalyticity of restricted real-analytic maps and preimages -/

/-- Every restricted real-analytic function `g` on `[a, b]` is semianalytic on `Set.Icc a b`. -/
theorem isSemianalyticOn_Icc {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g) :
    TauCeti.IsSemianalyticOn g (Icc a b) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  let U : Set ℝ := {x : ℝ | AnalyticAt ℝ f x}
  have hUo : IsOpen U := isOpen_analyticAt ℝ f
  have hfU : AnalyticOnNhd ℝ f U := fun _ hx ↦ hx
  have hcl : closure (Icc a b) ⊆ U := by
    rw [isClosed_Icc.closure_eq]
    exact fun x hx ↦ hf x hx
  exact (hfU.isSemianalyticOn hUo TauCeti.isSemianalytic_Icc hcl).congr
    (eqOn_restrictIcc a b f).symm

/-- Every restricted real-analytic function `g` on `[a, b]` is a global semianalytic map on `ℝ`
(that is, its graph in `ℝ × ℝ` is globally semianalytic). -/
theorem isSemianalyticMap {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g) :
    TauCeti.IsSemianalyticMap g := by
  rw [← TauCeti.isSemianalyticOn_univ]
  have hon := hg.isSemianalyticOn_Icc
  exact TauCeti.IsSemianalyticOn.glue (f := g) (g := 0) (t := Icc a b)
    ((univ_inter (Icc a b)).symm ▸ hon)
    (TauCeti.IsSemianalyticOn.const
      (TauCeti.isSemianalytic_univ.sdiff TauCeti.isSemianalytic_Icc) 0)
    (fun _ _ ↦ rfl)
    (fun _ ⟨_, hx⟩ ↦ hg.apply_eq_zero_of_notMem hx)

/-- For every restricted real-analytic function `g` on `[a, b]` and every semianalytic subset
`T ⊆ ℝ`, the preimage `g ⁻¹' T` is globally semianalytic in `ℝ`. -/
theorem isSemianalytic_preimage {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g)
    {T : Set ℝ} (hT : TauCeti.IsSemianalytic T) : TauCeti.IsSemianalytic (g ⁻¹' T) := by
  obtain ⟨f, hf, rfl⟩ := isRestrictedAnalyticIcc_iff.1 hg
  have hpull_Icc : TauCeti.IsSemianalytic (Icc a b ∩ f ⁻¹' T) := by
    refine TauCeti.isSemianalytic_iff.2 fun x ↦ ?_
    by_cases hx : x ∈ Icc a b
    · exact (TauCeti.isSemianalytic_Icc.semianalyticAt x).inter
        ((hT.semianalyticAt (f x)).preimage (hf x hx))
    · refine TauCeti.semianalyticAt_empty.congr ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with z hz
      simp only [mem_empty_iff_false, mem_inter_iff, false_iff, not_and]
      exact fun hzIcc _ ↦ hz hzIcc
  have hpull_compl : TauCeti.IsSemianalytic ((Icc a b)ᶜ ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' T) :=
    TauCeti.isSemianalytic_Icc.compl.inter (hT.preimage analyticOnNhd_const)
  have heq : restrictIcc a b f ⁻¹' T =
      (Icc a b ∩ f ⁻¹' T) ∪ ((Icc a b)ᶜ ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' T) := by
    ext x
    by_cases hx : x ∈ Icc a b <;> simp [hx]
  exact heq ▸ hpull_Icc.union hpull_compl

/-- Every level set `{x : ℝ | g x = y}` of a restricted real-analytic function `g` on `[a, b]` is
globally semianalytic. -/
theorem isSemianalytic_setOf_eq {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g)
    (y : ℝ) : TauCeti.IsSemianalytic {x : ℝ | g x = y} :=
  hg.isSemianalytic_preimage TauCeti.isSemianalytic_singleton_real

/-- Every strict superlevel set `{x : ℝ | y < g x}` of a restricted real-analytic function `g` on
`[a, b]` is globally semianalytic. -/
theorem isSemianalytic_setOf_gt {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g)
    (y : ℝ) : TauCeti.IsSemianalytic {x : ℝ | y < g x} :=
  hg.isSemianalytic_preimage TauCeti.isSemianalytic_Ioi

/-- Every closed sublevel set `{x : ℝ | g x ≤ y}` of a restricted real-analytic function `g` on
`[a, b]` is globally semianalytic. -/
theorem isSemianalytic_setOf_le {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g)
    (y : ℝ) : TauCeti.IsSemianalytic {x : ℝ | g x ≤ y} :=
  hg.isSemianalytic_preimage Set.ordConnected_Iic.isSemianalytic

/-- The preimage `g ⁻¹' Set.Icc c d` of any closed interval under a restricted real-analytic
function `g` on `[a, b]` is globally semianalytic. -/
theorem isSemianalytic_preimage_Icc {a b : ℝ} {g : ℝ → ℝ} (hg : IsRestrictedAnalyticIcc a b g)
    (c d : ℝ) : TauCeti.IsSemianalytic (g ⁻¹' Icc c d) :=
  hg.isSemianalytic_preimage TauCeti.isSemianalytic_Icc

end IsRestrictedAnalyticIcc

end Real

/-! ### Finite-frontier and connected-component characterizations on `ℝ` -/

namespace Set

/-- Every open interval or ray in `ℝ` has finite topological frontier (at most two endpoints). -/
theorem IsOpenIntervalOrRay.finite_frontier_real {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    (frontier I).Finite :=
  (IsFiniteUnionOfPointsAndIntervals.of_isOpenIntervalOrRay hI).finite_frontier

/-- Every order-connected subset of `ℝ` has finite topological frontier (at most two points). -/
theorem OrdConnected.finite_frontier_real {C : Set ℝ} (hC : C.OrdConnected) :
    (frontier C).Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := (Set.Infinite.exists_subset_card_eq hinf 3)
  let e : Fin 3 ≃o s := s.orderIsoOfFin hcard
  have hx : (e 0 : ℝ) ∈ frontier C := hs (e 0).2
  have hy : (e 1 : ℝ) ∈ frontier C := hs (e 1).2
  have hz : (e 2 : ℝ) ∈ frontier C := hs (e 2).2
  obtain ⟨u, huI, huC⟩ := mem_closure_iff.1 hx.1 (Iio (e 1 : ℝ)) isOpen_Iio
    (e.strictMono (by decide : (0 : Fin 3) < 1))
  obtain ⟨v, hvI, hvC⟩ := mem_closure_iff.1 hz.1 (Ioi (e 1 : ℝ)) isOpen_Ioi
    (e.strictMono (by decide : (1 : Fin 3) < 2))
  have hyIoo : (e 1 : ℝ) ∈ Ioo u v := ⟨mem_Iio.1 huI, mem_Ioi.1 hvI⟩
  have hsub : Ioo u v ⊆ C := fun w hw ↦ hC.out huC hvC ⟨hw.1.le, hw.2.le⟩
  exact hy.2 (mem_interior.2 ⟨Ioo u v, hsub, isOpen_Ioo, hyIoo⟩)

/-- Every finite union of points and open intervals or rays in `ℝ` has finite topological
frontier. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_frontier_real {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : (frontier S).Finite :=
  hS.finite_frontier

private lemma isFiniteUnionOfPointsAndIntervals_of_finite_frontier {S : Set ℝ}
    (hF : (frontier S).Finite) : S.IsFiniteUnionOfPointsAndIntervals := by
  obtain ⟨P, ℐ, hP, hℐ, hI, hFeq⟩ :=
    isFiniteUnionOfPointsAndIntervals_iff.1 (IsFiniteUnionOfPointsAndIntervals.of_finite hF).compl
  refine isFiniteUnionOfPointsAndIntervals_iff.2
    ⟨S ∩ (frontier S ∪ P), {J ∈ ℐ | (J ∩ interior S).Nonempty},
      (hF.union hP).inter_of_right S, hℐ.sep _, fun J hJ ↦ hI J hJ.1, ?_⟩
  have hJ_sub : ∀ J ∈ ℐ, (J ∩ interior S).Nonempty → J ⊆ interior S := by
    intro J hJ hJne
    have hJF : Disjoint J (frontier S) :=
      subset_compl_iff_disjoint_right.1
        (hFeq ▸ (subset_sUnion_of_mem hJ).trans subset_union_right)
    by_contra hnot
    obtain ⟨y₀, hy₀J, hy₀nint⟩ := not_subset.1 hnot
    have hy₀ncl : y₀ ∈ (closure S)ᶜ := fun hy₀cl ↦
      disjoint_left.1 hJF hy₀J ⟨hy₀cl, hy₀nint⟩
    have hcov : J ⊆ interior S ∪ (closure S)ᶜ := fun z hzJ ↦ by
      by_cases hz : z ∈ interior S
      · exact Or.inl hz
      · exact Or.inr fun hzcl ↦ disjoint_left.1 hJF hzJ ⟨hzcl, hz⟩
    obtain ⟨z, -, hzint, hzncl⟩ := (hI J hJ).ordConnected.isPreconnected (interior S) (closure S)ᶜ
      isOpen_interior isClosed_closure.isOpen_compl hcov hJne ⟨y₀, hy₀J, hy₀ncl⟩
    exact hzncl (subset_closure (interior_subset hzint))
  ext x
  simp only [mem_union, mem_inter_iff, mem_sUnion, mem_sep_iff]
  constructor
  · intro hxS
    by_cases hxF : x ∈ frontier S
    · exact Or.inl ⟨hxS, Or.inl hxF⟩
    · rcases (hFeq ▸ hxF : x ∈ P ∪ ⋃₀ ℐ) with hxP | ⟨J, hJ, hxJmem⟩
      · exact Or.inl ⟨hxS, Or.inr hxP⟩
      · have hxint : x ∈ interior S := by
          by_contra hxnint
          exact hxF ⟨subset_closure hxS, hxnint⟩
        exact Or.inr ⟨J, ⟨hJ, ⟨x, hxJmem, hxint⟩⟩, hxJmem⟩
  · rintro (⟨hxS, -⟩ | ⟨J, ⟨hJ, hJne⟩, hxJ⟩)
    · exact hxS
    · exact interior_subset (hJ_sub J hJ hJne hxJ)

/-- Exact finite-frontier characterization on `ℝ`: an arbitrary subset `S ⊆ ℝ` is a finite union of
points and open intervals or rays if and only if its topological frontier `frontier S` is finite. -/
theorem isFiniteUnionOfPointsAndIntervals_iff_finite_frontier {S : Set ℝ} :
    S.IsFiniteUnionOfPointsAndIntervals ↔ (frontier S).Finite :=
  ⟨IsFiniteUnionOfPointsAndIntervals.finite_frontier_real,
    isFiniteUnionOfPointsAndIntervals_of_finite_frontier⟩

/-- Exact connected-component characterization on `ℝ`: an arbitrary subset `S ⊆ ℝ` is a finite
union of points and open intervals or rays if and only if `S` has finitely many connected
components (`(connectedComponentIn S '' S).Finite`). -/
theorem isFiniteUnionOfPointsAndIntervals_iff_finite_connectedComponentIn {S : Set ℝ} :
    S.IsFiniteUnionOfPointsAndIntervals ↔ (connectedComponentIn S '' S).Finite := by
  refine ⟨fun hS ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨P, ℐ, hP, hℐ, hI, hSeq⟩ := isFiniteUnionOfPointsAndIntervals_iff.1 hS
    classical
    let ℐne : Set (Set ℝ) := {I ∈ ℐ | I.Nonempty}
    have hℐne_fin : ℐne.Finite := hℐ.sep _
    let pick : ℐne → ℝ := fun I ↦ I.property.2.choose
    have hpick : ∀ I : ℐne, pick I ∈ (I : Set ℝ) := fun I ↦ I.property.2.choose_spec
    refine ((hP.image (connectedComponentIn S)).union
      (hℐne_fin.image fun I ↦
        connectedComponentIn S (if h : I ∈ ℐne then pick ⟨I, h⟩ else 0))).subset ?_
    rintro _ ⟨x, hxS, rfl⟩
    rcases (hSeq ▸ hxS : x ∈ P ∪ ⋃₀ ℐ) with hxP | ⟨I, hImem, hxI⟩
    · exact Or.inl ⟨x, hxP, rfl⟩
    · have hIne : I ∈ ℐne := ⟨hImem, ⟨x, hxI⟩⟩
      refine Or.inr ⟨I, hIne, ?_⟩
      simp only [hIne, ↓reduceDIte]
      have hIS : I ⊆ S := hSeq.symm ▸ (subset_sUnion_of_mem hImem).trans subset_union_right
      exact connectedComponentIn_eq
        ((hI I hImem).ordConnected.isPreconnected.subset_connectedComponentIn
          (hpick ⟨I, hIne⟩) hIS hxI)
  · have hSeq : S = ⋃ C ∈ connectedComponentIn S '' S, C := by
      ext x
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun hxS ↦ ⟨connectedComponentIn S x, ⟨x, hxS, rfl⟩, mem_connectedComponentIn hxS⟩,
        fun ⟨_, ⟨y, _, rfl⟩, hxC⟩ ↦ connectedComponentIn_subset S y hxC⟩
    have hfr_fin : (frontier S).Finite := by
      rw [hSeq]
      refine (hfin.biUnion fun C hC ↦ ?_).subset (hfin.frontier_biUnion_subset id)
      obtain ⟨y, -, rfl⟩ := hC
      exact isPreconnected_connectedComponentIn.ordConnected.finite_frontier_real
    exact isFiniteUnionOfPointsAndIntervals_iff_finite_frontier.2 hfr_fin

end Set

/-! ### Bounded and cobounded semianalytic o-minimality on `ℝ` -/

/-- For a semianalytic subset `S ⊆ ℝ`, `S` is a finite union of points and open intervals or rays
if and only if its topological frontier `frontier S` is bounded in `ℝ`. -/
theorem TauCeti.IsSemianalytic.isFiniteUnionOfPointsAndIntervals_iff_isBounded_frontier
    {S : Set ℝ} (hS : TauCeti.IsSemianalytic S) :
    S.IsFiniteUnionOfPointsAndIntervals ↔ Bornology.IsBounded (frontier S) := by
  rw [Set.isFiniteUnionOfPointsAndIntervals_iff_finite_frontier]
  refine ⟨Set.Finite.isBounded, fun hb ↦ ?_⟩
  have hK : IsCompact (frontier S) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier hb
  simpa only [inter_self] using hS.finite_frontier_inter hK

/-- Every bounded semianalytic subset `S ⊆ ℝ` is a finite union of points and open intervals or
rays. -/
theorem Bornology.IsBounded.isFiniteUnionOfPointsAndIntervals_of_isSemianalytic
    {S : Set ℝ} (hb : Bornology.IsBounded S) (hS : TauCeti.IsSemianalytic S) :
    S.IsFiniteUnionOfPointsAndIntervals :=
  Set.isFiniteUnionOfPointsAndIntervals_iff_finite_connectedComponentIn.2
    (hb.finite_image_connectedComponentIn_of_isSemianalytic hS)

/-- Every semianalytic subset `S ⊆ ℝ` whose complement `Sᶜ` is bounded is a finite union of points
and open intervals or rays. -/
theorem TauCeti.IsSemianalytic.isFiniteUnionOfPointsAndIntervals_of_isBounded_compl
    {S : Set ℝ} (hS : TauCeti.IsSemianalytic S) (hb : Bornology.IsBounded Sᶜ) :
    S.IsFiniteUnionOfPointsAndIntervals :=
  Set.isFiniteUnionOfPointsAndIntervals_compl_iff.1
    (hb.isFiniteUnionOfPointsAndIntervals_of_isSemianalytic hS.compl)

namespace Real.IsRestrictedAnalyticIcc

/-- For every restricted real-analytic function `g` on `[a, b]` and every semianalytic subset
`T ⊆ ℝ`, the preimage `g ⁻¹' T` is a finite union of points and open intervals or rays in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_preimage {a b : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsRestrictedAnalyticIcc a b g) {T : Set ℝ} (hT : TauCeti.IsSemianalytic T) :
    (g ⁻¹' T).IsFiniteUnionOfPointsAndIntervals := by
  have hsemi : TauCeti.IsSemianalytic (g ⁻¹' T) := hg.isSemianalytic_preimage hT
  by_cases h0 : (0 : ℝ) ∈ T
  · refine hsemi.isFiniteUnionOfPointsAndIntervals_of_isBounded_compl
      ((Metric.isBounded_Icc a b).subset fun x hx ↦ ?_)
    by_contra hxIcc
    exact hx (by simpa only [mem_preimage, hg.apply_eq_zero_of_notMem hxIcc] using h0)
  · refine (Bornology.IsBounded.subset (Metric.isBounded_Icc a b) fun x hx ↦ ?_
      ).isFiniteUnionOfPointsAndIntervals_of_isSemianalytic hsemi
    by_contra hxIcc
    exact h0 (hg.apply_eq_zero_of_notMem hxIcc ▸ hx)

/-- Every level set `{x : ℝ | g x = y}` of a restricted real-analytic function `g` on `[a, b]` is a
finite union of points and open intervals or rays in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_eq {a b : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsRestrictedAnalyticIcc a b g) (y : ℝ) :
    {x : ℝ | g x = y}.IsFiniteUnionOfPointsAndIntervals :=
  hg.isFiniteUnionOfPointsAndIntervals_preimage TauCeti.isSemianalytic_singleton_real

/-- Every closed sublevel set `{x : ℝ | g x ≤ y}` of a restricted real-analytic function `g` on
`[a, b]` is a finite union of points and open intervals or rays in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_le {a b : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsRestrictedAnalyticIcc a b g) (y : ℝ) :
    {x : ℝ | g x ≤ y}.IsFiniteUnionOfPointsAndIntervals :=
  hg.isFiniteUnionOfPointsAndIntervals_preimage Set.ordConnected_Iic.isSemianalytic

/-- Every strict superlevel set `{x : ℝ | y < g x}` of a restricted real-analytic function `g` on
`[a, b]` is a finite union of points and open intervals or rays in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_gt {a b : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsRestrictedAnalyticIcc a b g) (y : ℝ) :
    {x : ℝ | y < g x}.IsFiniteUnionOfPointsAndIntervals :=
  hg.isFiniteUnionOfPointsAndIntervals_preimage TauCeti.isSemianalytic_Ioi

/-- The preimage `g ⁻¹' Set.Icc c d` of any closed interval under a restricted real-analytic
function `g` on `[a, b]` is a finite union of points and open intervals or rays in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_preimage_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsRestrictedAnalyticIcc a b g) (c d : ℝ) :
    (g ⁻¹' Icc c d).IsFiniteUnionOfPointsAndIntervals :=
  hg.isFiniteUnionOfPointsAndIntervals_preimage TauCeti.isSemianalytic_Icc

end Real.IsRestrictedAnalyticIcc

/-! ### Uniform compact fiber finiteness and restricted-versus-global sine dichotomy -/

/-- Uniform fiber finiteness on preconnected domains: if `U ⊆ ℝ` is preconnected, `f : ℝ → ℝ` is
real-analytic at every point of `U`, and `f` is not constant on `U`, then for every compact subset
`K ⊆ U` and every value `y : ℝ`, the restricted fiber `{x ∈ K | f x = y}` is finite. -/
theorem AnalyticOnNhd.finite_fiber_of_isCompact_of_not_const {U K : Set ℝ} {f : ℝ → ℝ}
    (hU : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (hnc : ¬ ∃ c : ℝ, EqOn f (fun _ ↦ c) U) (hK : IsCompact K) (hKU : K ⊆ U) (y : ℝ) :
    {x ∈ K | f x = y}.Finite := by
  have hny : ¬ EqOn f (fun _ ↦ y) U := fun hy ↦ hnc ⟨y, hy⟩
  obtain ⟨x₀, hx₀U, hfx₀⟩ : ∃ x₀ ∈ U, f x₀ ≠ y := by
    by_contra! hall
    exact hny hall
  have hshift : AnalyticOnNhd ℝ (fun x ↦ f x - y) U := hf.sub analyticOnNhd_const
  have hfin := hshift.finite_setOf_mem_and_eq_zero_of_isCompact hU hx₀U (sub_ne_zero.2 hfx₀) hK hKU
  exact hfin.subset fun x hx ↦ ⟨hx.1, sub_eq_zero.2 hx.2⟩

/-- If `f : ℝ → ℝ` is real-analytic at every point of `U`, `B ⊆ ℝ` is semianalytic with
`closure B ⊆ U`, and `T ⊆ ℝ` is semianalytic, then the restricted preimage `{x ∈ B | f x ∈ T}` is
globally semianalytic. -/
theorem AnalyticOnNhd.isSemianalytic_inter_preimage_of_closure_subset {U B T : Set ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hcl : closure B ⊆ U) (hB : TauCeti.IsSemianalytic B)
    (hT : TauCeti.IsSemianalytic T) : TauCeti.IsSemianalytic {x ∈ B | f x ∈ T} := by
  refine TauCeti.isSemianalytic_iff.2 fun x ↦ ?_
  by_cases hx : x ∈ closure B
  · exact (hB.semianalyticAt x).inter ((hT.semianalyticAt (f x)).preimage (hf x (hcl hx)))
  · refine TauCeti.semianalyticAt_empty.congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with z hz
    simp only [mem_empty_iff_false, false_iff]
    exact fun ⟨hzB, _⟩ ↦ hz (subset_closure hzB)

/-- If `f : ℝ → ℝ` is real-analytic at every point of `U`, `B ⊆ ℝ` is bounded and semianalytic with
`closure B ⊆ U`, and `T ⊆ ℝ` is semianalytic, then `{x ∈ B | f x ∈ T}` is a finite union of points
and open intervals or rays. -/
theorem AnalyticOnNhd.isFiniteUnionOfPointsAndIntervals_inter_preimage_of_isSemianalytic
    {U B T : Set ℝ} {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f U) (hb : Bornology.IsBounded B)
    (hcl : closure B ⊆ U) (hB : TauCeti.IsSemianalytic B) (hT : TauCeti.IsSemianalytic T) :
    {x ∈ B | f x ∈ T}.IsFiniteUnionOfPointsAndIntervals :=
  Bornology.IsBounded.isFiniteUnionOfPointsAndIntervals_of_isSemianalytic
    (hb.subset fun _ hx ↦ hx.1) (hf.isSemianalytic_inter_preimage_of_closure_subset hcl hB hT)

/-- If `f : ℝ → ℝ` is real-analytic at every point of `U` and `B ⊆ ℝ` is bounded and semianalytic
with `closure B ⊆ U`, then for every order-connected subset `T ⊆ ℝ`, `{x ∈ B | f x ∈ T}` is a
finite union of points and open intervals or rays. -/
theorem AnalyticOnNhd.isFiniteUnionOfPointsAndIntervals_inter_preimage {U B : Set ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hb : Bornology.IsBounded B) (hcl : closure B ⊆ U)
    (hB : TauCeti.IsSemianalytic B) (T : Set ℝ) [hT : T.OrdConnected] :
    {x ∈ B | f x ∈ T}.IsFiniteUnionOfPointsAndIntervals :=
  hf.isFiniteUnionOfPointsAndIntervals_inter_preimage_of_isSemianalytic hb hcl hB
    hT.isSemianalytic

namespace Real

/-- For every `a, b : ℝ`, the restricted sine function `Real.restrictIcc a b Real.sin` is a global
semianalytic map on `ℝ`. -/
theorem isSemianalyticMap_restrictIcc_sin (a b : ℝ) :
    TauCeti.IsSemianalyticMap (restrictIcc a b Real.sin) :=
  (isRestrictedAnalyticIcc_sin a b).isSemianalyticMap

/-- For every `a, b, y : ℝ`, the level set `{x : ℝ | Real.restrictIcc a b Real.sin x = y}` is a
finite union of points and open intervals or rays in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_restrictIcc_sin_eq (a b y : ℝ) :
    {x : ℝ | restrictIcc a b Real.sin x = y}.IsFiniteUnionOfPointsAndIntervals :=
  (isRestrictedAnalyticIcc_sin a b).isFiniteUnionOfPointsAndIntervals_setOf_eq y

/-- For every `a, b, y : ℝ`, the sublevel set `{x : ℝ | Real.restrictIcc a b Real.sin x ≤ y}` is a
finite union of points and open intervals or rays in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_setOf_restrictIcc_sin_le (a b y : ℝ) :
    {x : ℝ | restrictIcc a b Real.sin x ≤ y}.IsFiniteUnionOfPointsAndIntervals :=
  (isRestrictedAnalyticIcc_sin a b).isFiniteUnionOfPointsAndIntervals_setOf_le y

/-- The global zero locus `{x : ℝ | Real.sin x = 0}` of the unrestricted sine function is
semianalytic in `ℝ`. -/
theorem isSemianalytic_setOf_sin_eq_zero : TauCeti.IsSemianalytic {x : ℝ | Real.sin x = 0} :=
  Real.analyticOnNhd_sin.isSemianalytic_setOf_eq_zero

/-- Contrast between restricted sine (`Real.restrictIcc a b Real.sin`) and global `Real.sin`:
while `{x : ℝ | Real.sin x = 0}` is globally semianalytic, it is not a finite union of points and
open intervals or rays, whereas every level set and sublevel set of `Real.restrictIcc a b Real.sin`
is. -/
theorem isSemianalytic_and_not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero :
    TauCeti.IsSemianalytic {x : ℝ | Real.sin x = 0} ∧
      ¬ ({x : ℝ | Real.sin x = 0}).IsFiniteUnionOfPointsAndIntervals :=
  ⟨isSemianalytic_setOf_sin_eq_zero, not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero⟩

end Real
