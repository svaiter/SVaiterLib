/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/ClarkeRegularity.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/ClarkeRegularity.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Strong Differentiability, Clarke Regularity, and Dual Compactness

This module extends `PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus` with Clarke's
first-order differentiability hierarchy, weak-* compactness of the generalized gradient, Clarke
superdifferentials, open-convex subdifferential coincidence, and Clarke regularity on real
seminormed and normed vector spaces (Clarke 1983, Ch. 2.2–2.3):

1. **Directional, Gâteaux, Hadamard, and strong differentiability + Clarke regularity**:
   `VariationalAnalysis.HasRightDirDerivAt`, `VariationalAnalysis.HasGateauxDerivAt`,
   `VariationalAnalysis.HasHadamardDerivAt`, `VariationalAnalysis.HasStrongDerivAt`, and
   `VariationalAnalysis.IsClarkeRegularAt`, with `_def`/`_iff` unfolding APIs, uniqueness, the
   Fréchet–Hadamard–Gâteaux hierarchy, finite-dimensional Hadamard-to-Fréchet equivalence, and
   real-valued regularity characterization under local Lipschitz continuity.
2. **Weak-* compactness and Clarke superdifferential duality**: weak-* closedness
   (`VariationalAnalysis.isClosed_toWeakDual_preimage_clarkeSubdiff`) and Banach–Alaoglu weak-*
   compactness (`IsLocallyLipschitzAt.isCompact_toWeakDual_preimage_clarkeSubdiff`), together with
   `VariationalAnalysis.clarkeSuperDirDeriv`, `VariationalAnalysis.clarkeSuperdiff`, reflection
   duality, and the identity `clarkeSuperdiff f x = clarkeSubdiff f x`.
3. **Core differentiability, convex coincidence, and regularity theorems**:
   - Open convex subdifferential coincidence (`clarkeSubdiff_eq_convexSubdiffOn`,
     `VariationalAnalysis.clarkeSubdiff_eq_convexSubdiffOn_add`).
   - Clarke differentiability hierarchy (`VariationalAnalysis.HasGateauxDerivAt.mem_clarkeSubdiff`,
     `IsLocallyLipschitzAt.clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt`,
     `IsLocallyLipschitzAt.hasHadamardDerivAt_of_hasStrongDerivAt`,
     `VariationalAnalysis.HasStrongDerivAt.isClarkeRegularAt`).
   - Continuous Gâteaux-to-strict-Fréchet/strong upgrade
     (`VariationalAnalysis.hasStrictFDerivAt_of_continuousAt_gateauxDeriv`,
     `VariationalAnalysis.hasFDerivAt_and_hasStrongDerivAt_of_continuousAt_gateauxDeriv`).
   - Clarke regularity of locally Lipschitz convex functions on open convex domains
     (`VariationalAnalysis.isClarkeRegularAt_of_convexOn`) and partial directional derivatives
     under joint Clarke regularity (`IsClarkeRegularAt.clarkeDirDeriv_prod_zero_right`,
     `VariationalAnalysis.IsClarkeRegularAt.mem_clarkeSubdiff_left`).
4. **Concrete witnesses and sharpness counterexamples**: the locally Lipschitz oscillatory function
   `VariationalAnalysis.xSqSinInv` (Fréchet differentiable at `0` with derivative `0`, yet
   `clarkeSubdiff xSqSinInv 0 = {p | |p 1| ≤ 1}` is not a singleton and `xSqSinInv` fails strong
   differentiability at `0`), the convex regularity witness `isClarkeRegularAt_abs_zero`, and the
   concave sharpness witness `VariationalAnalysis.not_isClarkeRegularAt_neg_abs_zero`.

## Main declarations

- `VariationalAnalysis.HasRightDirDerivAt`, `VariationalAnalysis.HasGateauxDerivAt`,
  `VariationalAnalysis.HasHadamardDerivAt`, `VariationalAnalysis.HasStrongDerivAt`,
  `VariationalAnalysis.IsClarkeRegularAt`.
- `VariationalAnalysis.hasGateauxDerivAt_iff_nhdsNE`,
  `VariationalAnalysis.hasGateauxDerivAt_real_iff`,
  `VariationalAnalysis.HasHadamardDerivAt.hasFDerivAt_of_finiteDimensional`,
  `VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt`.
- `VariationalAnalysis.isClosed_toWeakDual_preimage_clarkeSubdiff`,
  `VariationalAnalysis.IsLocallyLipschitzAt.isCompact_toWeakDual_preimage_clarkeSubdiff`,
  `VariationalAnalysis.clarkeSuperDirDeriv`, `VariationalAnalysis.clarkeSuperdiff`,
  `VariationalAnalysis.neg_clarkeSuperDirDeriv_eq`,
  `VariationalAnalysis.clarkeSuperdiff_eq_clarkeSubdiff`.
- `VariationalAnalysis.clarkeSubdiff_eq_convexSubdiffOn`,
  `VariationalAnalysis.clarkeSubdiff_eq_convexSubdiffOn_add`,
  `VariationalAnalysis.HasGateauxDerivAt.mem_clarkeSubdiff`,
  `VariationalAnalysis.IsLocallyLipschitzAt.clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt`,
  `VariationalAnalysis.IsLocallyLipschitzAt.hasHadamardDerivAt_of_hasStrongDerivAt`,
  `VariationalAnalysis.HasStrongDerivAt.isClarkeRegularAt`,
  `VariationalAnalysis.hasFDerivAt_and_hasStrongDerivAt_of_continuousAt_gateauxDeriv`,
  `VariationalAnalysis.isClarkeRegularAt_of_convexOn`,
  `VariationalAnalysis.IsClarkeRegularAt.clarkeDirDeriv_prod_zero_right`,
  `VariationalAnalysis.IsClarkeRegularAt.mem_clarkeSubdiff_left`.
- `VariationalAnalysis.xSqSinInv`, `VariationalAnalysis.locallyLipschitz_xSqSinInv`,
  `VariationalAnalysis.hasDerivAt_xSqSinInv_zero`,
  `VariationalAnalysis.clarkeDirDeriv_xSqSinInv_zero`,
  `VariationalAnalysis.clarkeSubdiff_xSqSinInv_zero`,
  `VariationalAnalysis.not_hasStrongDerivAt_xSqSinInv_zero`,
  `VariationalAnalysis.isClarkeRegularAt_abs_zero`,
  `VariationalAnalysis.not_isClarkeRegularAt_neg_abs_zero`.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology NNReal

namespace VariationalAnalysis

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_slice_le_clarkeDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      clarkeDirDeriv f x v := by
  rw [clarkeDirDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))

private lemma tendsto_neg_nhdsLT_nhdsGT :
    Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with t ht
    exact neg_pos.2 ht

private lemma nhdsNE_eq_sup_nhdsLT_nhdsGT :
    𝓝[≠] (0 : ℝ) = 𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) := by
  rw [← nhdsWithin_union, Iio_union_Ioi]

/-! ### Directional, Gâteaux, Hadamard, and Strong Differentiability + Clarke Regularity -/

section DifferentiabilityHierarchy

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-sided directional derivative of `f : E → ℝ` at `x` in direction `v`: the difference
quotient `(f (x + t • v) - f x) / t` converges to `d` along `𝓝[>] (0 : ℝ)`. -/
def HasRightDirDerivAt (f : E → ℝ) (x v : E) (d : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Definitional unfolding of `VariationalAnalysis.HasRightDirDerivAt`. -/
theorem hasRightDirDerivAt_def (f : E → ℝ) (x v : E) (d : ℝ) :
    HasRightDirDerivAt f x v d ↔
      Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.HasRightDirDerivAt`. -/
@[simp, grind =] theorem hasRightDirDerivAt_iff {f : E → ℝ} {x v : E} {d : ℝ} :
    HasRightDirDerivAt f x v d ↔
      Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl

/-- Uniqueness of the right-sided directional derivative. -/
theorem HasRightDirDerivAt.unique {f : E → ℝ} {x v : E} {d₁ d₂ : ℝ}
    (h₁ : HasRightDirDerivAt f x v d₁) (h₂ : HasRightDirDerivAt f x v d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Gâteaux differentiability of `f : E → F` at `x` with continuous linear Gâteaux derivative
`T : E →L[ℝ] F`: for every `v : E`, `t⁻¹ • (f (x + t • v) - f x) → T v` as `t → 0⁺`. -/
def HasGateauxDerivAt (f : E → F) (T : E →L[ℝ] F) (x : E) : Prop :=
  ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 (T v))

/-- Definitional unfolding of `VariationalAnalysis.HasGateauxDerivAt`. -/
theorem hasGateauxDerivAt_def (f : E → F) (T : E →L[ℝ] F) (x : E) :
    HasGateauxDerivAt f T x ↔
      ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 (T v)) :=
  Iff.rfl

/-- Logical characterization of `VariationalAnalysis.HasGateauxDerivAt`. -/
@[simp, grind =] theorem hasGateauxDerivAt_iff {f : E → F} {T : E →L[ℝ] F} {x : E} :
    HasGateauxDerivAt f T x ↔
      ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 (T v)) :=
  Iff.rfl

/-- Equivalence between one-sided (`𝓝[>] 0`) and two-sided (`𝓝[≠] 0`) Gâteaux differentiability. -/
theorem hasGateauxDerivAt_iff_nhdsNE {f : E → F} {T : E →L[ℝ] F} {x : E} :
    HasGateauxDerivAt f T x ↔
      ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] (0 : ℝ)) (𝓝 (T v)) := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ (h v).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)⟩
  rw [nhdsNE_eq_sup_nhdsLT_nhdsGT]
  refine Tendsto.sup ?_ (h v)
  have hneg := (h (-v)).comp tendsto_neg_nhdsLT_nhdsGT
  have hneg' := hneg.neg
  rw [T.map_neg, neg_neg] at hneg'
  refine hneg'.congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [inv_neg, neg_smul, neg_neg, smul_neg, neg_smul, neg_neg]

/-- For real-valued functions, `HasGateauxDerivAt f T x` holds iff every direction `v` has right
directional derivative `T v`. -/
theorem hasGateauxDerivAt_real_iff {f : E → ℝ} {T : E →L[ℝ] ℝ} {x : E} :
    HasGateauxDerivAt f T x ↔ ∀ v : E, HasRightDirDerivAt f x v (T v) := by
  refine forall_congr' fun v ↦ ?_
  have heq : (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) = fun t : ℝ ↦ (f (x + t • v) - f x) / t := by
    ext t; rw [smul_eq_mul, div_eq_inv_mul]
  rw [hasRightDirDerivAt_iff, heq]

/-- Uniqueness of the Gâteaux derivative. -/
theorem HasGateauxDerivAt.unique {f : E → F} {T₁ T₂ : E →L[ℝ] F} {x : E}
    (h₁ : HasGateauxDerivAt f T₁ x) (h₂ : HasGateauxDerivAt f T₂ x) : T₁ = T₂ := by
  ext v; exact tendsto_nhds_unique (h₁ v) (h₂ v)

/-- Every Fréchet derivative at `x` is a Gâteaux derivative at `x`. -/
theorem hasGateauxDerivAt_of_hasFDerivAt {f : E → F} {T : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f T x) : HasGateauxDerivAt f T x := fun v ↦ by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖v‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hf.isLittleO.bound (div_pos hε hM))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hM)] with t ⟨ht0, htr⟩
  have htv_dist : dist (x + t • v) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖v‖ ≤ t * M := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ < (r / M) * M := mul_lt_mul_of_pos_right htr hM
      _ = r := div_mul_cancel₀ r hM.ne'
  have hbd := hball htv_dist
  rw [add_sub_cancel_left, T.map_smul, norm_smul, Real.norm_of_nonneg ht0.le] at hbd
  have hrewrite : t⁻¹ • (f (x + t • v) - f x) - T v =
      t⁻¹ • (f (x + t • v) - f x - t • T v) := by
    symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [dist_eq_norm, hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
  calc t⁻¹ * ‖f (x + t • v) - f x - t • T v‖
      ≤ t⁻¹ * (ε / M * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 ht0.le)
    _ = ε / M * ‖v‖ := by field_simp
    _ < ε / M * M := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hM)
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- Hadamard differentiability of `f : E → F` at `x` with derivative `T : E →L[ℝ] F`: the
difference quotient converges uniformly on every compact set `C ⊆ E` as `t → 0⁺`. -/
def HasHadamardDerivAt (f : E → F) (T : E →L[ℝ] F) (x : E) : Prop :=
  ∀ C : Set E, IsCompact C → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ v ∈ C, ‖t⁻¹ • (f (x + t • v) - f x) - T v‖ < ε

/-- Definitional unfolding of `VariationalAnalysis.HasHadamardDerivAt`. -/
theorem hasHadamardDerivAt_def (f : E → F) (T : E →L[ℝ] F) (x : E) :
    HasHadamardDerivAt f T x ↔
      ∀ C : Set E, IsCompact C → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ v ∈ C, ‖t⁻¹ • (f (x + t • v) - f x) - T v‖ < ε := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.HasHadamardDerivAt`. -/
@[simp, grind =] theorem hasHadamardDerivAt_iff {f : E → F} {T : E →L[ℝ] F} {x : E} :
    HasHadamardDerivAt f T x ↔
      ∀ C : Set E, IsCompact C → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ v ∈ C, ‖t⁻¹ • (f (x + t • v) - f x) - T v‖ < ε := Iff.rfl

/-- Every Fréchet derivative at `x` is a Hadamard derivative at `x`. -/
theorem hasHadamardDerivAt_of_hasFDerivAt {f : E → F} {T : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f T x) : HasHadamardDerivAt f T x := by
  intro C hC ε hε
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  have hM_bound : ∀ v ∈ C, ‖v‖ < M := fun v hv ↦ by
    have hvR : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hv
    linarith [le_max_left R 0]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hf.isLittleO.bound (div_pos hε hM))
  refine ⟨r / M, div_pos hr hM, fun t ⟨ht0, htr⟩ v hv ↦ ?_⟩
  have htv_dist : dist (x + t • v) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖v‖ ≤ t * M := mul_le_mul_of_nonneg_left (hM_bound v hv).le ht0.le
      _ < (r / M) * M := mul_lt_mul_of_pos_right htr hM
      _ = r := div_mul_cancel₀ r hM.ne'
  have hbd := hball htv_dist
  rw [add_sub_cancel_left, T.map_smul, norm_smul, Real.norm_of_nonneg ht0.le] at hbd
  have hrewrite : t⁻¹ • (f (x + t • v) - f x) - T v =
      t⁻¹ • (f (x + t • v) - f x - t • T v) := by
    symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
  calc t⁻¹ * ‖f (x + t • v) - f x - t • T v‖
      ≤ t⁻¹ * (ε / M * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 ht0.le)
    _ = ε / M * ‖v‖ := by field_simp
    _ < ε / M * M := mul_lt_mul_of_pos_left (hM_bound v hv) (div_pos hε hM)
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- Every Hadamard derivative at `x` is a Gâteaux derivative at `x`. -/
theorem HasHadamardDerivAt.hasGateauxDerivAt {f : E → F} {T : E →L[ℝ] F} {x : E}
    (hf : HasHadamardDerivAt f T x) : HasGateauxDerivAt f T x := fun v ↦ by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf {v} isCompact_singleton ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  simpa [dist_eq_norm] using h t ht v (mem_singleton v)

/-- Uniqueness of the Hadamard derivative. -/
theorem HasHadamardDerivAt.unique {f : E → F} {T₁ T₂ : E →L[ℝ] F} {x : E}
    (h₁ : HasHadamardDerivAt f T₁ x) (h₂ : HasHadamardDerivAt f T₂ x) : T₁ = T₂ :=
  h₁.hasGateauxDerivAt.unique h₂.hasGateauxDerivAt

/-- In finite dimensions, Hadamard differentiability at `x` implies Fréchet differentiability at
`x` (via compactness of the closed unit ball). -/
theorem HasHadamardDerivAt.hasFDerivAt_of_finiteDimensional
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {f : E' → F} {T : E' →L[ℝ] F} {x : E'} (hf : HasHadamardDerivAt f T x) :
    HasFDerivAt f T x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hC⟩ := hf (Metric.closedBall (0 : E') 1) (isCompact_closedBall (0 : E') 1) ε hε
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · set h : E' := y - x
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have hh_lt : ‖h‖ < δ := by simpa [dist_eq_norm, h] using hy
    let v : E' := ‖h‖⁻¹ • h
    have hv_mem : v ∈ Metric.closedBall (0 : E') 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, v, norm_smul, inv_mul_cancel₀ hh_pos.ne']
    have hxh : x + ‖h‖ • v = y := by
      simp [v, h, smul_smul, mul_inv_cancel₀ hh_pos.ne']
    have hlt := hC ‖h‖ ⟨hh_pos, hh_lt⟩ v hv_mem
    rw [hxh] at hlt
    have hmul : ‖f y - f x - T h‖ = ‖h‖ * ‖‖h‖⁻¹ • (f y - f x) - T v‖ := by
      have hsmul : ‖h‖ • (‖h‖⁻¹ • (f y - f x) - T v) = f y - f x - T h := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul, ← T.map_smul]
        simp [v, smul_smul, mul_inv_cancel₀ hh_pos.ne']
      rw [← hsmul, norm_smul, Real.norm_of_nonneg hh_pos.le]
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left hlt.le hh_pos.le).trans_eq (mul_comm _ _)

/-- Strong differentiability (strict directional differentiability) of `f : E → ℝ` at `x` with
continuous linear derivative `p : E →L[ℝ] ℝ`: for every `v : E`,
`(f (y + t • v) - f y) / t → p v` along `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
def HasStrongDerivAt (f : E → ℝ) (p : E →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ v : E, Tendsto (fun q : E × ℝ ↦ (f (q.1 + q.2 • v) - f q.1) / q.2)
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (p v))

/-- Definitional unfolding of `VariationalAnalysis.HasStrongDerivAt`. -/
theorem hasStrongDerivAt_def (f : E → ℝ) (p : E →L[ℝ] ℝ) (x : E) :
    HasStrongDerivAt f p x ↔
      ∀ v : E, Tendsto (fun q : E × ℝ ↦ (f (q.1 + q.2 • v) - f q.1) / q.2)
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (p v)) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.HasStrongDerivAt`. -/
@[simp, grind =] theorem hasStrongDerivAt_iff {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E} :
    HasStrongDerivAt f p x ↔
      ∀ v : E, Tendsto (fun q : E × ℝ ↦ (f (q.1 + q.2 • v) - f q.1) / q.2)
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (p v)) := Iff.rfl

/-- Every strict Fréchet derivative of a real-valued function is a strong derivative. -/
theorem hasStrongDerivAt_of_hasStrictFDerivAt {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f p x) : HasStrongDerivAt f p x := fun v ↦
  Metric.tendsto_nhds.2 fun δ hδ ↦ by
    let ε : ℝ := δ / (2 * (‖v‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hψ : Tendsto (fun q : E × ℝ ↦ (q.1 + q.2 • v, q.1))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
      have hcont : Continuous (fun q : E × ℝ ↦ (q.1 + q.2 • v, q.1)) :=
        (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
      have h0 : Tendsto (fun q : E × ℝ ↦ (q.1 + q.2 • v, q.1)) (𝓝 (x, (0 : ℝ))) (𝓝 (x, x)) := by
        simpa using hcont.tendsto (x, (0 : ℝ))
      exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    filter_upwards [hψ.eventually (hf.isLittleO.bound hε),
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hbd hq_pos
    have ht_pos : 0 < q.2 := hq_pos.2
    change ‖f (q.1 + q.2 • v) - f q.1 - p (q.1 + q.2 • v - q.1)‖ ≤
      ε * ‖q.1 + q.2 • v - q.1‖ at hbd
    rw [add_sub_cancel_left, p.map_smul, smul_eq_mul, Real.norm_eq_abs,
      norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
    rw [Real.dist_eq, show (f (q.1 + q.2 • v) - f q.1) / q.2 - p v =
      (f (q.1 + q.2 • v) - f q.1 - q.2 * p v) / q.2 by field_simp, abs_div, abs_of_pos ht_pos]
    exact ((div_le_div_of_nonneg_right hbd ht_pos.le).trans_eq (by field_simp)).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith : ‖v‖ ≤ ‖v‖ + 1) hε.le).trans_lt
        (by dsimp [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
            exact half_lt_self hδ))

/-- If `f` has strong derivative `p` at `x`, then `clarkeDirDeriv f x v = p v` for all `v`. -/
theorem HasStrongDerivAt.clarkeDirDeriv_eq {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrongDerivAt f p x) (v : E) : clarkeDirDeriv f x v = (p v : EReal) :=
  ((continuous_coe_real_ereal.tendsto (p v)).comp (hf v)).limsup_eq

/-- Every strong derivative at `x` is a Gâteaux derivative at `x`. -/
theorem HasStrongDerivAt.hasGateauxDerivAt {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrongDerivAt f p x) : HasGateauxDerivAt f p x :=
  hasGateauxDerivAt_real_iff.2 fun v ↦
    (hf v).comp (tendsto_const_nhds.prodMk tendsto_id)

/-- Uniqueness of the strong derivative. -/
theorem HasStrongDerivAt.unique {f : E → ℝ} {p₁ p₂ : E →L[ℝ] ℝ} {x : E}
    (h₁ : HasStrongDerivAt f p₁ x) (h₂ : HasStrongDerivAt f p₂ x) : p₁ = p₂ :=
  h₁.hasGateauxDerivAt.unique h₂.hasGateauxDerivAt

/-- Clarke regularity of `f : E → ℝ` at `x : E`: for every direction `v : E`, the one-sided
directional difference quotient converges in `EReal` to `clarkeDirDeriv f x v`. -/
def IsClarkeRegularAt (f : E → ℝ) (x : E) : Prop :=
  ∀ v : E, Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
    (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v))

/-- Definitional unfolding of `VariationalAnalysis.IsClarkeRegularAt`. -/
theorem isClarkeRegularAt_def (f : E → ℝ) (x : E) :
    IsClarkeRegularAt f x ↔
      ∀ v : E, Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v)) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsClarkeRegularAt`. -/
@[simp, grind =] theorem isClarkeRegularAt_iff {f : E → ℝ} {x : E} :
    IsClarkeRegularAt f x ↔
      ∀ v : E, Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v)) := Iff.rfl

/-- Under local Lipschitz continuity at `x`, `IsClarkeRegularAt f x` is equivalent to every
direction `v` having real right directional derivative `(clarkeDirDeriv f x v).toReal`. -/
theorem isClarkeRegularAt_iff_hasRightDirDerivAt {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    IsClarkeRegularAt f x ↔ ∀ v : E, HasRightDirDerivAt f x v (clarkeDirDeriv f x v).toReal := by
  rcases hf with ⟨K, hK⟩
  refine forall_congr' fun v ↦ ?_
  rw [hasRightDirDerivAt_iff, ← EReal.tendsto_coe, hK.coe_toReal_clarkeDirDeriv v]

end DifferentiabilityHierarchy

/-! ### Weak-* Compactness of `clarkeSubdiff` and Clarke Superdifferentials -/

section WeakStarAndSuperdiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The preimage of `clarkeSubdiff f x` in `WeakDual ℝ E` is weak-* closed. -/
theorem isClosed_toWeakDual_preimage_clarkeSubdiff (f : E → ℝ) (x : E) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeSubdiff f x) := by
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeSubdiff f x =
      ⋂ v : E, {ξ : WeakDual ℝ E | (ξ v : EReal) ≤ clarkeDirDeriv f x v} := by
    ext ξ; simp [WeakDual.toStrongDual_apply]
  rw [heq]
  exact isClosed_iInter fun v ↦
    isClosed_le (continuous_coe_real_ereal.comp (WeakDual.eval_continuous (𝕜 := ℝ) v))
      continuous_const

/-- Banach–Alaoglu weak-* compactness of `clarkeSubdiff f x` under
`IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.isCompact_toWeakDual_preimage_clarkeSubdiff {K : ℝ} {f : E → ℝ}
    {x : E} (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeSubdiff f x) := by
  refine (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ E) K).of_isClosed_subset
    (isClosed_toWeakDual_preimage_clarkeSubdiff f x) fun ξ hξ ↦ ?_
  change WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ξ ∈ Metric.closedBall (0 : StrongDual ℝ E) K
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hf.norm_le_of_mem_clarkeSubdiff hξ

/-- Banach–Alaoglu weak-* compactness of `clarkeSubdiff f x` under `IsLocallyLipschitzAt f x`. -/
theorem IsLocallyLipschitzAt.isCompact_toWeakDual_preimage_clarkeSubdiff {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    IsCompact ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeSubdiff f x) :=
  let ⟨_, hK⟩ := hf; hK.isCompact_toWeakDual_preimage_clarkeSubdiff

/-- The lower Clarke generalized directional derivative (superdirectional derivative) of `f` at `x`
in direction `v`, defined as the lower limit of `(f (y + t • v) - f y) / t` along
`𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
noncomputable def clarkeSuperDirDeriv (f : E → ℝ) (x v : E) : EReal :=
  Filter.liminf (fun q : E × ℝ ↦ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal))
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `VariationalAnalysis.clarkeSuperDirDeriv`. -/
theorem clarkeSuperDirDeriv_def (f : E → ℝ) (x v : E) :
    clarkeSuperDirDeriv f x v =
      Filter.liminf (fun q : E × ℝ ↦ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := rfl

/-- The Clarke superdifferential of `f : E → ℝ` at `x : E`, consisting of all `ξ : E →L[ℝ] ℝ`
dominating `clarkeSuperDirDeriv f x` in every direction `v : E`. -/
def clarkeSuperdiff (f : E → ℝ) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | ∀ v : E, clarkeSuperDirDeriv f x v ≤ (ξ v : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.clarkeSuperdiff`. -/
theorem clarkeSuperdiff_def (f : E → ℝ) (x : E) :
    clarkeSuperdiff f x = {ξ | ∀ v : E, clarkeSuperDirDeriv f x v ≤ (ξ v : EReal)} := rfl

/-- Membership characterization for `VariationalAnalysis.clarkeSuperdiff`. -/
@[simp, grind =] theorem mem_clarkeSuperdiff_iff {f : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ clarkeSuperdiff f x ↔ ∀ v : E, clarkeSuperDirDeriv f x v ≤ (ξ v : EReal) := Iff.rfl

/-- Negation duality between `clarkeSuperDirDeriv` and `clarkeDirDeriv`:
`-clarkeSuperDirDeriv f x v = clarkeDirDeriv (-f) x v`. -/
theorem neg_clarkeSuperDirDeriv_eq (f : E → ℝ) (x v : E) :
    -clarkeSuperDirDeriv f x v = clarkeDirDeriv (-f) x v := by
  rw [clarkeSuperDirDeriv_def, clarkeDirDeriv_def, ← EReal.limsup_neg]
  congr 1; ext q; change -(((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal) = _
  rw [← EReal.coe_neg]; congr 1
  change -((f (q.1 + q.2 • v) - f q.1) / q.2) = (-f (q.1 + q.2 • v) - -f q.1) / q.2
  ring

/-- Reflection form of `neg_clarkeSuperDirDeriv_eq`:
`clarkeSuperDirDeriv f x v = -clarkeDirDeriv f x (-v)`. -/
theorem clarkeSuperDirDeriv_eq_neg_clarkeDirDeriv_neg (f : E → ℝ) (x v : E) :
    clarkeSuperDirDeriv f x v = -clarkeDirDeriv f x (-v) := by
  rw [← clarkeDirDeriv_neg_left, ← neg_clarkeSuperDirDeriv_eq, neg_neg]

/-- Symmetry identity: the Clarke superdifferential equals the Clarke subdifferential at every
point `x : E`. -/
theorem clarkeSuperdiff_eq_clarkeSubdiff (f : E → ℝ) (x : E) :
    clarkeSuperdiff f x = clarkeSubdiff f x := by
  ext ξ; rw [mem_clarkeSuperdiff_iff, mem_clarkeSubdiff_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (-v)
    rw [clarkeSuperDirDeriv_eq_neg_clarkeDirDeriv_neg, neg_neg, ξ.map_neg, EReal.coe_neg] at hv
    exact EReal.neg_le_neg_iff.1 hv
  · rw [clarkeSuperDirDeriv_eq_neg_clarkeDirDeriv_neg]
    have hv := h (-v)
    rw [ξ.map_neg, EReal.coe_neg] at hv
    exact (EReal.neg_le_neg_iff.2 hv).trans_eq (neg_neg _)

end WeakStarAndSuperdiff

/-! ### Open-Convex Subdifferential Coincidence and Differentiability Hierarchy -/

section CoreTheorems

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Gâteaux derivative of `f : E → ℝ` at `x` belongs to `clarkeSubdiff f x` (without any
Lipschitz hypothesis). -/
theorem HasGateauxDerivAt.mem_clarkeSubdiff {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E}
    (hf : HasGateauxDerivAt f p x) : p ∈ clarkeSubdiff f x := fun v ↦ by
  have hlim : Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (p v : EReal)) :=
    (continuous_coe_real_ereal.tendsto (p v)).comp (hasGateauxDerivAt_real_iff.1 hf v)
  exact hlim.limsup_eq.symm.le.trans (limsup_slice_le_clarkeDirDeriv f x v)

/-- Under local Lipschitz continuity at `x`, `clarkeSubdiff f x` is the singleton `{p}` if and only
if `f` is strongly differentiable at `x` with strong derivative `p`. -/
theorem IsLocallyLipschitzAt.clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt
    {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    clarkeSubdiff f x = {p} ↔ HasStrongDerivAt f p x := by
  refine ⟨fun hsing v ↦ ?_, fun hstr ↦ ?_⟩
  · rcases hf with ⟨K, hK⟩
    have hdir : ∀ w : E, clarkeDirDeriv f x w = (p w : EReal) := fun w ↦ by
      obtain ⟨ξ, hξ, heq⟩ := hK.exists_mem_clarkeSubdiff_apply_eq w
      rw [hsing, mem_singleton_iff] at hξ
      rw [← heq, hξ]
    have hsup : Filter.limsup (fun q : E × ℝ ↦ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = (p v : EReal) := hdir v
    have hinf : Filter.liminf (fun q : E × ℝ ↦ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = (p v : EReal) := by
      change clarkeSuperDirDeriv f x v = (p v : EReal)
      rw [clarkeSuperDirDeriv_eq_neg_clarkeDirDeriv_neg, hdir (-v), p.map_neg, EReal.coe_neg,
        neg_neg]
    exact EReal.tendsto_coe.1 (tendsto_of_liminf_eq_limsup hinf hsup)
  · ext ξ
    simp only [mem_clarkeSubdiff_iff, hstr.clarkeDirDeriv_eq, EReal.coe_le_coe_iff,
      mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h v ↦ by simp [h]⟩
    ext v
    have hneg := h (-v)
    rw [ξ.map_neg, p.map_neg] at hneg
    linarith [h v]

/-- Under local Lipschitz continuity at `x`, strong differentiability at `x` implies Hadamard
differentiability at `x`. -/
theorem IsLocallyLipschitzAt.hasHadamardDerivAt_of_hasStrongDerivAt
    {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E} (hf : IsLocallyLipschitzAt f x)
    (hstr : HasStrongDerivAt f p x) : HasHadamardDerivAt f p x := by
  rcases hf with ⟨K, hK0, U, hU, hlip⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  intro C hC ε hε
  let M : ℝ := K + ‖p‖ + 1
  have hM : 0 < M := by positivity
  let ρ : ℝ := ε / (2 * M)
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hcov : C ⊆ ⋃ v ∈ C, Metric.ball v ρ := fun v hv ↦ mem_biUnion hv (mem_ball_self hρ)
  obtain ⟨F, hFC, hFfin, hFcov⟩ := hC.elim_finite_subcover_image (fun v _ ↦ isOpen_ball) hcov
  have hfin_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ v ∈ F,
      |(f (x + t • v) - f x) / t - p v| < ε / 2 := by
    refine ((Filter.eventually_all_finset hFfin.toFinset).2 fun v _ ↦ ?_).mono fun t ht v hv ↦
      ht v (hFfin.mem_toFinset.2 hv)
    have htend := hasGateauxDerivAt_real_iff.1 hstr.hasGateauxDerivAt v
    exact (Metric.tendsto_nhds.1 htend (ε / 2) (half_pos hε)).mono fun t ht ↦ by
      simpa [Real.dist_eq] using ht
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hfin_ev
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
  let B : ℝ := max R 0 + ρ + 1
  have hB : 0 < B := by positivity
  refine ⟨min δ₁ (r / B), lt_min hδ₁ (div_pos hr hB), fun t ⟨ht0, ht_lt⟩ v hv ↦ ?_⟩
  obtain ⟨w, hwF, hvw⟩ := mem_iUnion₂.1 (hFcov hv)
  have hwC : w ∈ C := hFC hwF
  have hv_norm : ‖v‖ < B := by
    have hvR : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hv
    linarith [le_max_left R 0]
  have hw_norm : ‖w‖ < B := by
    have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hwC
    linarith [le_max_left R 0]
  have hxvU : x + t • v ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖v‖ ≤ t * B := mul_le_mul_of_nonneg_left hv_norm.le ht0.le
      _ < (r / B) * B := mul_lt_mul_of_pos_right (ht_lt.trans_le (min_le_right _ _)) hB
      _ = r := div_mul_cancel₀ r hB.ne'
  have hxwU : x + t • w ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖w‖ ≤ t * B := mul_le_mul_of_nonneg_left hw_norm.le ht0.le
      _ < (r / B) * B := mul_lt_mul_of_pos_right (ht_lt.trans_le (min_le_right _ _)) hB
      _ = r := div_mul_cancel₀ r hB.ne'
  have hw_lt : |(f (x + t • w) - f x) / t - p w| < ε / 2 :=
    hδ₁_bound ⟨ht0, ht_lt.trans_le (min_le_left _ _)⟩ w hwF
  have hvw_lt : ‖v - w‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hvw
  have hlip_diff : |f (x + t • v) - f (x + t • w)| ≤ K * (t * ‖v - w‖) := by
    have h1 := hlip _ hxvU _ hxwU
    rwa [show x + t • v - (x + t • w) = t • (v - w) by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht0.le] at h1
  have hdiv_diff : |(f (x + t • v) - f (x + t • w)) / t| ≤ K * ‖v - w‖ := by
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    linarith
  have hp_diff : |p v - p w| ≤ ‖p‖ * ‖v - w‖ := by
    rw [← p.map_sub, ← Real.norm_eq_abs]; exact p.le_opNorm (v - w)
  have hrewrite : t⁻¹ • (f (x + t • v) - f x) - p v =
      (f (x + t • v) - f (x + t • w)) / t + ((f (x + t • w) - f x) / t - p w) + (p w - p v) := by
    rw [smul_eq_mul]; field_simp; ring
  rw [hrewrite, Real.norm_eq_abs]
  have htri1 := abs_add_le
    ((f (x + t • v) - f (x + t • w)) / t + ((f (x + t • w) - f x) / t - p w)) (p w - p v)
  have htri2 := abs_add_le
    ((f (x + t • v) - f (x + t • w)) / t) ((f (x + t • w) - f x) / t - p w)
  rw [abs_sub_comm (p w) (p v)] at htri1
  have hMρ : (K + ‖p‖) * ‖v - w‖ ≤ ε / 2 := by
    calc (K + ‖p‖) * ‖v - w‖ ≤ M * ρ := mul_le_mul (by linarith) hvw_lt.le (norm_nonneg _) hM.le
      _ = ε / 2 := by dsimp [ρ]; field_simp
  linarith

/-- Strong differentiability at `x` implies Clarke regularity at `x`. -/
theorem HasStrongDerivAt.isClarkeRegularAt {f : E → ℝ} {p : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrongDerivAt f p x) : IsClarkeRegularAt f x := fun v ↦ by
  rw [hf.clarkeDirDeriv_eq v]
  exact (continuous_coe_real_ereal.tendsto (p v)).comp (hasGateauxDerivAt_real_iff.1
    hf.hasGateauxDerivAt v)

/-- Continuous Gâteaux-to-strict-Fréchet upgrade on an open neighborhood: if `f : E → ℝ` has
Gâteaux derivative `g y` at every `y ∈ U` (open, `x ∈ U`) and `g` is continuous at `x`, then
`HasStrictFDerivAt f (g x) x`. -/
theorem hasStrictFDerivAt_of_continuousAt_gateauxDeriv {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U)
    (hg : ∀ y ∈ U, HasGateauxDerivAt f (g y) y) (hcont : ContinuousAt g x) :
    HasStrictFDerivAt f (g x) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hU.mem_nhds hx) (hcont (Metric.ball_mem_nhds (g x) hε)))
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun ⟨a, b⟩ hab ↦ ?_⟩
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at hab
  let φ : ℝ → ℝ := fun t ↦ f (b + t • (a - b)) - t * g x (a - b)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, b + t • (a - b) ∈ Metric.ball x r := fun t ht ↦ by
    have hmem : b + t • (a - b) ∈ segment ℝ b a := by
      rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    exact (convex_ball x r).segment_subset hab.2 hab.1 hmem
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (g (b + t • (a - b)) (a - b) - g x (a - b)) t := fun t ht ↦ by
    have hgat := hasGateauxDerivAt_iff_nhdsNE.1 (hg _ (hball (hseg t ht)).1) (a - b)
    have hline : HasDerivAt (fun s : ℝ ↦ f (b + s • (a - b)))
        (g (b + t • (a - b)) (a - b)) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hshift : Tendsto (fun s : ℝ ↦ s - t) (𝓝[≠] t) (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hsub : Continuous (fun s : ℝ ↦ s - t) := continuous_id.sub continuous_const
          have h0 : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 (0 : ℝ)) := by
            simpa using hsub.tendsto t
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin (s := {t}ᶜ)] with s hs
          exact sub_ne_zero.2 hs
      refine (hgat.comp hshift).congr fun s ↦ ?_
      dsimp only [Function.comp_def, slope, vsub_eq_sub]
      rw [show b + t • (a - b) + (s - t) • (a - b) = b + s • (a - b) by
        rw [sub_smul]; abel]
    exact hline.sub (by simpa using (hasDerivAt_id t).mul_const (g x (a - b)))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun t ↦ g (b + t • (a - b)) (a - b) - g x (a - b)) (s := Icc (0 : ℝ) 1)
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      have hg_mem : g (b + t • (a - b)) ∈ Metric.ball (g x) ε := (hball (hseg t ht)).2
      have hg_lt : ‖g (b + t • (a - b)) - g x‖ ≤ ε := by
        have hlt : ‖g (b + t • (a - b)) - g x‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hg_mem
        exact hlt.le
      calc ‖g (b + t • (a - b)) (a - b) - g x (a - b)‖
          = ‖(g (b + t • (a - b)) - g x) (a - b)‖ := rfl
        _ ≤ ‖g (b + t • (a - b)) - g x‖ * ‖a - b‖ := (g _ - g x).le_opNorm (a - b)
        _ ≤ ε * ‖a - b‖ := mul_le_mul_of_nonneg_right hg_lt (norm_nonneg _))
    (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hmvt' : |f a - f b - g x (a - b)| ≤ ε * ‖a - b‖ := by
    have hphi : φ 1 - φ 0 = f a - f b - g x (a - b) := by
      simp only [φ, one_smul, zero_smul, one_mul, zero_mul, add_zero, sub_zero, add_sub_cancel]
      ring
    simpa [hphi, Real.norm_eq_abs] using hmvt
  simpa [Real.norm_eq_abs] using hmvt'

/-- Continuous Gâteaux derivative implies both Fréchet and strong differentiability at `x`. -/
theorem hasFDerivAt_and_hasStrongDerivAt_of_continuousAt_gateauxDeriv {f : E → ℝ}
    {g : E → E →L[ℝ] ℝ} {U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U)
    (hg : ∀ y ∈ U, HasGateauxDerivAt f (g y) y) (hcont : ContinuousAt g x) :
    HasFDerivAt f (g x) x ∧ HasStrongDerivAt f (g x) x :=
  have hs := hasStrictFDerivAt_of_continuousAt_gateauxDeriv hU hx hg hcont
  ⟨hs.hasFDerivAt, hasStrongDerivAt_of_hasStrictFDerivAt hs⟩

end CoreTheorems

/-! ### Open-Convex Subdifferential Coincidence and Convex Clarke Regularity -/

section ConvexRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convexOn_slope_mono {f : E → ℝ} {U : Set E} (hf : ConvexOn ℝ U f)
    {y v : E} {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hy : y ∈ U) (hys : y + s • v ∈ U) :
    (f (y + t • v) - f y) / t ≤ (f (y + s • v) - f y) / s := by
  have hs : 0 < s := ht.trans_le hts
  have hθ0 : 0 ≤ t / s := div_nonneg ht.le hs.le
  have hθ1 : 0 ≤ 1 - t / s := sub_nonneg.2 ((div_le_one hs).2 hts)
  have hcomb : y + t • v = (1 - t / s) • y + (t / s) • (y + s • v) := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hs.ne']; abel
  have hcvx := hf.2 hy hys hθ1 hθ0 (sub_add_cancel 1 (t / s))
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
  rw [div_le_div_iff₀ ht hs]
  have hmul := mul_le_mul_of_nonneg_left hcvx hs.le
  have hcalc : s * ((1 - t / s) * f y + t / s * f (y + s • v)) =
      (s - t) * f y + t * f (y + s • v) := by field_simp
  linarith

/-- Open-convex subdifferential coincidence: if `U ⊆ E` is open, `x ∈ U`, `f` is convex on `U`
(hence `U` is convex), and `f` is locally Lipschitz at `x`, then `clarkeSubdiff f x` equals the
set of continuous linear functionals supporting `f` globally on `U`. -/
theorem clarkeSubdiff_eq_convexSubdiffOn {f : E → ℝ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ConvexOn ℝ U f) (hlip : IsLocallyLipschitzAt f x) :
    clarkeSubdiff f x = {p : E →L[ℝ] ℝ | ∀ y ∈ U, p (y - x) ≤ f y - f x} := by
  have hcontOn : ContinuousOn f U := by
    refine ((hf.continuousOn_tfae hU ⟨x, hx⟩).out 3 2).mp ?_
    exact ⟨x, hx, hlip.continuousAt⟩
  ext p; rw [mem_clarkeSubdiff_iff, Set.mem_ofPred_eq]
  refine ⟨fun hp y hy ↦ ?_, fun hp v ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hshift_cont : ContinuousAt (fun z : E ↦ z + (y - x)) x :=
      (continuous_id.add continuous_const).continuousAt
    have hdiff_cont : ContinuousAt (fun z : E ↦ f (z + (y - x)) - f z) x := by
      have h1 : ContinuousAt (fun z : E ↦ f (z + (y - x))) x :=
        (hcontOn.continuousAt (hU.mem_nhds hy)).comp_of_eq hshift_cont (add_sub_cancel x y)
      exact h1.sub (hcontOn.continuousAt (hU.mem_nhds hx))
    have hnhds_val : ∀ᶠ z in 𝓝 x, f (z + (y - x)) - f z < f y - f x + ε := by
      have hval : f (x + (y - x)) - f x = f y - f x := by rw [add_sub_cancel]
      exact hdiff_cont.eventually (gt_mem_nhds (by linarith))
    have hnhds_U2 : ∀ᶠ z in 𝓝 x, z + (y - x) ∈ U := by
      refine hshift_cont.eventually ?_
      dsimp only; rw [add_sub_cancel]; exact hU.mem_nhds hy
    have hdir : clarkeDirDeriv f x (y - x) ≤ ((f y - f x + ε : ℝ) : EReal) := by
      refine ereal_limsup_le_of_eventually_le ?_
      filter_upwards [prod_mem_prod ((hU.eventually_mem hx).and (hnhds_U2.and hnhds_val))
        (Ioo_mem_nhdsGT zero_lt_one)] with q ⟨⟨hzU, hzU2, hzval⟩, ht0, ht1⟩
      rw [EReal.coe_le_coe_iff]
      have hmono := convexOn_slope_mono hf ht0 ht1.le hzU (by simpa using hzU2)
      rw [one_smul, div_one] at hmono
      linarith
    exact EReal.coe_le_coe_iff.1 ((hp (y - x)).trans hdir)
  · have hnhds : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ U := by
      have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hlim : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact (hlim.mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds hx)
    refine (ereal_le_limsup_of_eventually_le ?_).trans (limsup_slice_le_clarkeDirDeriv f x v)
    filter_upwards [hnhds, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
    rw [EReal.coe_le_coe_iff, le_div_iff₀ ht0]
    have hineq := hp (x + t • v) ht
    rw [add_sub_cancel_left, p.map_smul, smul_eq_mul] at hineq
    linarith

/-- Shift-form of `clarkeSubdiff_eq_convexSubdiffOn` phrased in directions `v` with `x + v ∈ U`. -/
theorem clarkeSubdiff_eq_convexSubdiffOn_add {f : E → ℝ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ConvexOn ℝ U f) (hlip : IsLocallyLipschitzAt f x) :
    clarkeSubdiff f x = {p : E →L[ℝ] ℝ | ∀ v : E, x + v ∈ U → p v ≤ f (x + v) - f x} := by
  rw [clarkeSubdiff_eq_convexSubdiffOn hU hx hf hlip]
  ext p; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h v hv ↦ by simpa [add_sub_cancel_left] using h (x + v) hv,
    fun h y hy ↦ by simpa [add_sub_cancel] using h (y - x) (by simpa [add_sub_cancel] using hy)⟩

/-- **Clarke regularity of locally Lipschitz convex functions** (Clarke 1983, Proposition 2.3.6(b)):
if `U ⊆ E` is open, `x ∈ U`, `f` is convex on `U`, and `f` is locally Lipschitz at `x`, then `f` is
Clarke regular at `x`. -/
theorem isClarkeRegularAt_of_convexOn {f : E → ℝ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ConvexOn ℝ U f) (hlip : IsLocallyLipschitzAt f x) :
    IsClarkeRegularAt f x := by
  rcases hlip with ⟨K, hK⟩
  rcases hK with ⟨hK0, V, hV, hlipV⟩
  have hK_struct : IsLocallyLipschitzWithAt K f x := ⟨hK0, V, hV, hlipV⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx) hV)
  intro v
  let g : ℝ → ℝ := fun t ↦ (f (x + t • v) - f x) / t
  have htr_pos : 0 < r / (2 * (‖v‖ + 1)) := div_pos hr (by positivity)
  set τ : ℝ := r / (2 * (‖v‖ + 1))
  have hx_mem : x ∈ U := hx
  have hxt_ball : ∀ t ∈ Ioo (0 : ℝ) τ, x + t • v ∈ Metric.ball x r := fun t ⟨ht0, htτ⟩ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ < τ * (‖v‖ + 1) := mul_lt_mul_of_pos_right htτ (by positivity)
      _ = r / 2 := by dsimp [τ]; field_simp
      _ < r := half_lt_self hr
  have hg_mono : ∀ ⦃t s : ℝ⦄, 0 < t → t ≤ s → s < τ → g t ≤ g s := fun t s ht hts hsτ ↦
    convexOn_slope_mono hf ht hts hx_mem (hball (hxt_ball s ⟨ht.trans_le hts, hsτ⟩)).1
  have hg_bdd : BddBelow (g '' Ioo (0 : ℝ) τ) := by
    refine ⟨-(K * ‖v‖), ?_⟩
    rintro _ ⟨t, ⟨ht0, htτ⟩, rfl⟩
    have hxV : x ∈ V := (hball (mem_ball_self hr)).2
    have hxtV : x + t • v ∈ V := (hball (hxt_ball t ⟨ht0, htτ⟩)).2
    have h1 := hlipV _ hxtV _ hxV
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at h1
    have h2 : |g t| ≤ K * ‖v‖ := by
      dsimp [g]; rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]; linarith
    exact (abs_le.1 h2).1
  set L : ℝ := sInf (g '' Ioo (0 : ℝ) τ)
  have hgt_tend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hne : (g '' Ioo (0 : ℝ) τ).Nonempty := ⟨g (τ / 2), τ / 2, ⟨half_pos htr_pos,
      half_lt_self htr_pos⟩, rfl⟩
    obtain ⟨_, ⟨s₀, ⟨hs₀0, hs₀τ⟩, rfl⟩, hs₀_lt⟩ := Real.lt_sInf_add_pos hne hε
    filter_upwards [Ioo_mem_nhdsGT hs₀0] with t ⟨ht0, hts₀⟩
    have hL_le : L ≤ g t := csInf_le hg_bdd ⟨t, ⟨ht0, hts₀.trans hs₀τ⟩, rfl⟩
    have hgt_le : g t ≤ g s₀ := hg_mono ht0 hts₀.le hs₀τ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hL_le)]
    linarith
  have hL_le_clarke : (L : EReal) ≤ clarkeDirDeriv f x v :=
    ((continuous_coe_real_ereal.tendsto L).comp hgt_tend).limsup_eq.symm.le.trans
      (limsup_slice_le_clarkeDirDeriv f x v)
  have hclarke_le_L : clarkeDirDeriv f x v ≤ (L : EReal) := by
    rw [← hK_struct.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hne : (g '' Ioo (0 : ℝ) τ).Nonempty := ⟨g (τ / 2), τ / 2, ⟨half_pos htr_pos,
      half_lt_self htr_pos⟩, rfl⟩
    obtain ⟨_, ⟨s₀, ⟨hs₀0, hs₀τ⟩, rfl⟩, hs₀_lt⟩ := Real.lt_sInf_add_pos hne (half_pos hε)
    let δ : ℝ := min (r / 2) (s₀ * ε / (4 * (K + 1)))
    have hδ : 0 < δ := lt_min (half_pos hr) (div_pos (mul_pos hs₀0 hε) (by positivity))
    have hdir_le : clarkeDirDeriv f x v ≤ ((L + ε : ℝ) : EReal) := by
      refine ereal_limsup_le_of_eventually_le ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x hδ) (Ioo_mem_nhdsGT hs₀0)]
        with q ⟨hy_ball, ht0, hts₀⟩
      have hy_dist : ‖q.1 - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      have hy_in_ball : q.1 ∈ Metric.ball x r := Metric.ball_subset_ball
        ((min_le_left _ _).trans (half_le_self hr.le)) hy_ball
      have hys₀_in_ball : q.1 + s₀ • v ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, show q.1 + s₀ • v - x = (q.1 - x) + s₀ • v by abel]
        have h1 : ‖q.1 - x‖ < r / 2 := hy_dist.trans_le (min_le_left _ _)
        have h2 : ‖s₀ • v‖ < r / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hs₀0.le]
          calc s₀ * ‖v‖ ≤ s₀ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs₀0.le
            _ < τ * (‖v‖ + 1) := mul_lt_mul_of_pos_right hs₀τ (by positivity)
            _ = r / 2 := by dsimp [τ]; field_simp
        exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves r))
      have hmono := convexOn_slope_mono hf ht0 hts₀.le (hball hy_in_ball).1
        (hball hys₀_in_ball).1
      have hlip1 : |f (q.1 + s₀ • v) - f (x + s₀ • v)| ≤ K * ‖q.1 - x‖ := by
        have h := hlipV _ (hball hys₀_in_ball).2 _ (hball (hxt_ball s₀ ⟨hs₀0, hs₀τ⟩)).2
        rwa [show q.1 + s₀ • v - (x + s₀ • v) = q.1 - x by abel] at h
      have hlip2 : |f q.1 - f x| ≤ K * ‖q.1 - x‖ :=
        hlipV _ (hball hy_in_ball).2 _ (hball (mem_ball_self hr)).2
      have hdiff_s₀ : (f (q.1 + s₀ • v) - f q.1) / s₀ - g s₀ ≤ 2 * K * ‖q.1 - x‖ / s₀ := by
        dsimp [g]
        rw [show (f (q.1 + s₀ • v) - f q.1) / s₀ - (f (x + s₀ • v) - f x) / s₀ =
          ((f (q.1 + s₀ • v) - f (x + s₀ • v)) - (f q.1 - f x)) / s₀ by ring]
        have h1 := (abs_le.1 hlip1).2
        have h2 := (abs_le.1 hlip2).1
        exact div_le_div_of_nonneg_right (by linarith) hs₀0.le
      have herr : 2 * K * ‖q.1 - x‖ / s₀ ≤ ε / 2 := by
        rw [div_le_iff₀ hs₀0]
        have hK_le : K ≤ K + 1 := by linarith
        have hδ_le : ‖q.1 - x‖ ≤ s₀ * ε / (4 * (K + 1)) :=
          hy_dist.le.trans (min_le_right _ _)
        calc 2 * K * ‖q.1 - x‖ ≤ 2 * (K + 1) * (s₀ * ε / (4 * (K + 1))) := by
              nlinarith [norm_nonneg (q.1 - x)]
          _ = ε / 2 * s₀ := by field_simp; ring
      rw [EReal.coe_le_coe_iff]
      linarith
    exact EReal.coe_le_coe_iff.1 ((hK_struct.coe_toReal_clarkeDirDeriv v).trans_le hdir_le)
  have heq : clarkeDirDeriv f x v = (L : EReal) := le_antisymm hclarke_le_L hL_le_clarke
  rw [heq]
  exact (continuous_coe_real_ereal.tendsto L).comp hgt_tend

/-- Under joint Clarke regularity of `w : E × F → ℝ` at `(x, y)`, the partial Clarke directional
derivative in direction `(v, 0)` equals the Clarke directional derivative of the slice
`x' ↦ w (x', y)` at `x` in direction `v`. -/
theorem IsClarkeRegularAt.clarkeDirDeriv_prod_zero_right
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E × F → ℝ} {x : E} {y : F} (hw : IsClarkeRegularAt w (x, y)) (v : E) :
    clarkeDirDeriv w (x, y) (v, 0) = clarkeDirDeriv (fun x' ↦ w (x', y)) x v := by
  refine le_antisymm ?_ ?_
  · have hslice := hw (v, 0)
    have heq_fun : (fun t : ℝ ↦ (((w ((x, y) + t • (v, (0 : F))) - w (x, y)) / t : ℝ) : EReal)) =
        (fun t : ℝ ↦ (((w (x + t • v, y) - w (x, y)) / t : ℝ) : EReal)) := by
      ext t; simp [Prod.smul_mk, Prod.mk_add_mk]
    rw [heq_fun] at hslice
    exact hslice.limsup_eq.symm.le.trans
      (limsup_slice_le_clarkeDirDeriv (fun x' ↦ w (x', y)) x v)
  · rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
    have hmap : Tendsto (fun q : E × ℝ ↦ ((q.1, y), q.2))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, y) ×ˢ 𝓝[>] (0 : ℝ)) := by
      have hleft : Tendsto (fun q : E × ℝ ↦ (q.1, y)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, y)) := by
        rw [nhds_prod_eq]
        exact tendsto_fst.prodMk tendsto_const_nhds
      exact hleft.prodMk tendsto_snd
    have hle := limsup_comp_le_of_tendsto hmap
      (fun q : (E × F) × ℝ ↦ (((w (q.1 + q.2 • (v, (0 : F))) - w q.1) / q.2 : ℝ) : EReal))
    refine le_of_eq_of_le ?_ hle
    congr 1; ext q; simp [Prod.smul_mk, Prod.mk_add_mk]

/-- Corollary of `IsClarkeRegularAt.clarkeDirDeriv_prod_zero_right`: if `w` is jointly Clarke
regular at `(x, y)` and `p : E →L[ℝ] ℝ` is dominated by `clarkeDirDeriv w (x, y) (·, 0)`, then
`p` lies in the partial Clarke subdifferential of `x' ↦ w (x', y)` at `x`. -/
theorem IsClarkeRegularAt.mem_clarkeSubdiff_left
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E × F → ℝ} {x : E} {y : F} (hw : IsClarkeRegularAt w (x, y)) {p : E →L[ℝ] ℝ}
    (hp : ∀ v : E, (p v : EReal) ≤ clarkeDirDeriv w (x, y) (v, 0)) :
    p ∈ clarkeSubdiff (fun x' ↦ w (x', y)) x := fun v ↦ by
  rw [← hw.clarkeDirDeriv_prod_zero_right v]; exact hp v

end ConvexRegularity

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The classical oscillatory witness `x ↦ x ^ 2 * sin (1 / x)` (with value `0` at `0`), which is
locally Lipschitz everywhere and Fréchet differentiable at `0` with derivative `0`, yet fails
strong differentiability at `0` because `clarkeSubdiff xSqSinInv 0 = {p | |p 1| ≤ 1}`. -/
noncomputable def xSqSinInv (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

/-- Definitional unfolding of `VariationalAnalysis.xSqSinInv`. -/
theorem xSqSinInv_def (x : ℝ) :
    xSqSinInv x = if x = 0 then 0 else x ^ 2 * Real.sin (1 / x) := rfl

/-- Evaluation of `xSqSinInv` at `0`. -/
@[simp, grind =] theorem xSqSinInv_zero : xSqSinInv 0 = 0 := by simp [xSqSinInv]

/-- Evaluation of `xSqSinInv` away from `0`. -/
theorem xSqSinInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    xSqSinInv x = x ^ 2 * Real.sin (1 / x) := ite_eq_right (fun h ↦ False.elim (hx h))

private lemma hasDerivAt_xSqSinInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt xSqSinInv (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have hfun : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.sin (1 / y))
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(1 / x ^ 2)) x := by
      simpa [one_div] using hasDerivAt_inv hx
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (1 / y))
        (Real.cos (1 / x) * (-(1 / x ^ 2))) x :=
      (Real.hasDerivAt_sin (1 / x)).comp x hinv
    have hprod := h1.mul hsin
    convert hprod using 1
    field_simp; ring
  refine hfun.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact xSqSinInv_of_ne_zero hy

/-- `xSqSinInv` is differentiable at `0` with derivative `0`. -/
theorem hasDerivAt_xSqSinInv_zero : HasDerivAt xSqSinInv 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have habs0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using continuous_abs.tendsto (0 : ℝ)
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_ (habs0.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with t ht
  have ht' : t ≠ 0 := ht
  rw [zero_add, xSqSinInv_zero, sub_zero, xSqSinInv_of_ne_zero ht', smul_eq_mul,
    show t⁻¹ * (t ^ 2 * Real.sin (1 / t)) = t * Real.sin (1 / t) by field_simp,
    Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)

private lemma lipschitzOnWith_xSqSinInv_ball (c : ℝ) {r : ℝ} (hr : 0 < r) :
    LipschitzOnWith ⟨2 * (|c| + r) + 1, by positivity⟩ xSqSinInv (Metric.ball c r) := by
  let R : ℝ := |c| + r
  have hR : 0 ≤ R := by positivity
  let K : ℝ≥0 := ⟨2 * R + 1, by positivity⟩
  let f' : ℝ → ℝ := fun y ↦ if y = 0 then 0 else 2 * y * Real.sin (1 / y) - Real.cos (1 / y)
  refine (convex_ball c r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := f')
    (fun y _ ↦ ?_) (fun y hy ↦ ?_)
  · dsimp [f']
    split_ifs with hy0
    · subst hy0; exact hasDerivAt_xSqSinInv_zero.hasDerivWithinAt
    · exact (hasDerivAt_xSqSinInv_of_ne_zero hy0).hasDerivWithinAt
  · have hy_abs : |y| ≤ R := by
      have hdist : |y - c| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have htri : |y| ≤ |y - c| + |c| := by simpa using abs_add_le (y - c) c
      linarith
    have hbd : |f' y| ≤ (K : ℝ) := by
      dsimp [f']
      split_ifs with hy0
      · rw [abs_zero]; exact K.coe_nonneg
      · dsimp [K, R]
        calc |2 * y * Real.sin (1 / y) - Real.cos (1 / y)|
            ≤ |2 * y * Real.sin (1 / y)| + |Real.cos (1 / y)| := abs_sub _ _
          _ = 2 * |y| * |Real.sin (1 / y)| + |Real.cos (1 / y)| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * (|c| + r) * 1 + 1 := add_le_add
              (mul_le_mul (by linarith) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
              (Real.abs_cos_le_one _)
          _ = 2 * (|c| + r) + 1 := by ring
    exact_mod_cast hbd

/-- `xSqSinInv` is locally Lipschitz everywhere on `ℝ`. -/
theorem locallyLipschitz_xSqSinInv : LocallyLipschitz xSqSinInv := fun x ↦
  ⟨⟨2 * (|x| + 1) + 1, by positivity⟩, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    lipschitzOnWith_xSqSinInv_ball x zero_lt_one⟩

/-- At `0`, the Clarke directional derivative of `xSqSinInv` in direction `v` equals `|v|`. -/
theorem clarkeDirDeriv_xSqSinInv_zero (v : ℝ) :
    clarkeDirDeriv xSqSinInv 0 v = ((|v| : ℝ) : EReal) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hle : clarkeDirDeriv xSqSinInv 0 v ≤ ((|v| : ℝ) : EReal) := by
    have hε_bound : ∀ ε > (0 : ℝ), clarkeDirDeriv xSqSinInv 0 v ≤ (((|v| + ε) : ℝ) : EReal) := by
      intro ε hε
      let δ : ℝ := ε / (2 * (|v| + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      refine ereal_limsup_le_of_eventually_le ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))
        (Ioo_mem_nhdsGT (div_pos hδ (by positivity : (0 : ℝ) < 2 * (|v| + 1))))]
        with q ⟨hy, ht0, ht1⟩
      have hy_abs : |q.1| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have htv_abs : |q.2 * v| < δ / 2 := by
        rw [abs_mul, abs_of_pos ht0]
        calc q.2 * |v| ≤ q.2 * (|v| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
          _ < (δ / (2 * (|v| + 1))) * (|v| + 1) := mul_lt_mul_of_pos_right ht1 (by positivity)
          _ = δ / 2 := by field_simp
      have hq1_mem : q.1 ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball.2 <| by
        rw [Real.dist_eq, sub_zero]; exact hy_abs.trans (half_lt_self hδ)
      have hq2_mem : q.1 + q.2 * v ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball.2 <| by
        rw [Real.dist_eq, sub_zero]
        exact (abs_add_le q.1 (q.2 * v)).trans_lt ((add_lt_add hy_abs htv_abs).trans_eq
          (add_halves δ))
      have hlip_ball := lipschitzOnWith_xSqSinInv_ball 0 hδ
      have hdist_le := hlip_ball.dist_le_mul _ hq2_mem _ hq1_mem
      have hdist_le' : |xSqSinInv (q.1 + q.2 * v) - xSqSinInv q.1| ≤ (2 * δ + 1) * (q.2 * |v|) := by
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos ht0] at hdist_le
        have hcoe : ((⟨2 * (|(0 : ℝ)| + δ) + 1, by positivity⟩ : ℝ≥0) : ℝ) = 2 * δ + 1 := by
          simp
        exact hcoe ▸ hdist_le
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
      have hsub_le : xSqSinInv (q.1 + q.2 • v) - xSqSinInv q.1 ≤ (2 * δ + 1) * (q.2 * |v|) := by
        simpa [smul_eq_mul] using (le_abs_self _).trans hdist_le'
      have hδv : 2 * δ * |v| ≤ ε := by
        dsimp [δ]
        calc 2 * (ε / (2 * (|v| + 1))) * |v|
            ≤ 2 * (ε / (2 * (|v| + 1))) * (|v| + 1) := by
                have hpos : 0 ≤ 2 * (ε / (2 * (|v| + 1))) := by positivity
                exact mul_le_mul_of_nonneg_left (by linarith) hpos
          _ = ε := by field_simp
      nlinarith
    have hK := (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 locallyLipschitz_xSqSinInv 0)
    rcases hK with ⟨K, hK⟩
    rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact EReal.coe_le_coe_iff.1 ((hK.coe_toReal_clarkeDirDeriv v).trans_le (hε_bound ε hε))
  have hge : ((|v| : ℝ) : EReal) ≤ clarkeDirDeriv xSqSinInv 0 v := by
    let y : ℕ → ℝ := fun n ↦ if 0 < v then 1 / ((2 * (n : ℝ) + 1) * Real.pi)
      else 1 / ((2 * (n : ℝ) + 2) * Real.pi)
    have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦ by
      dsimp [y]; split_ifs <;> positivity
    have hy_tend : Tendsto y atTop (𝓝 (0 : ℝ)) := by
      dsimp [y]
      split_ifs
      · refine tendsto_const_nhds.div_atTop ?_
        exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos
          |>.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
      · refine tendsto_const_nhds.div_atTop ?_
        exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos
          |>.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
    have hderiv_y : ∀ n : ℕ, HasDerivAt xSqSinInv (if 0 < v then 1 else -1) (y n) := fun n ↦ by
      have hne : y n ≠ 0 := (hy_pos n).ne'
      have hd := hasDerivAt_xSqSinInv_of_ne_zero hne
      split_ifs with hvp
      · have hinv : 1 / y n = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
          have hy_eq : y n = 1 / ((2 * (n : ℝ) + 1) * Real.pi) := by simp [y, hvp]
          rw [hy_eq, one_div_one_div]; push_cast; ring
        have hsin : Real.sin (1 / y n) = 0 := by rw [hinv, Real.sin_nat_mul_pi]
        have hcos : Real.cos (1 / y n) = -1 := by
          rw [hinv, show ((2 * n + 1 : ℕ) : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) + Real.pi by
            push_cast; ring, Real.cos_nat_mul_two_pi_add_pi]
        have hval : 2 * y n * Real.sin (1 / y n) - Real.cos (1 / y n) = 1 := by
          rw [hsin, hcos]; ring
        rwa [hval] at hd
      · have hinv : 1 / y n = ((2 * n + 2 : ℕ) : ℝ) * Real.pi := by
          have hy_eq : y n = 1 / ((2 * (n : ℝ) + 2) * Real.pi) := by simp [y, hvp]
          rw [hy_eq, one_div_one_div]; push_cast; ring
        have hsin : Real.sin (1 / y n) = 0 := by rw [hinv, Real.sin_nat_mul_pi]
        have hcos : Real.cos (1 / y n) = 1 := by
          rw [hinv, show ((2 * n + 2 : ℕ) : ℝ) * Real.pi = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
            push_cast; ring, Real.cos_nat_mul_two_pi]
        have hval : 2 * y n * Real.sin (1 / y n) - Real.cos (1 / y n) = -1 := by
          rw [hsin, hcos]; ring
        rwa [hval] at hd
    have hex_t : ∀ n : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
        |(xSqSinInv (y n + t * v) - xSqSinInv (y n)) / t - (|v|)| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hd := hderiv_y n
      have hdir : Tendsto (fun t : ℝ ↦ (xSqSinInv (y n + t * v) - xSqSinInv (y n)) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 |v|) := by
        have hcomp : HasDerivAt (fun t : ℝ ↦ xSqSinInv (y n + t * v))
            ((if 0 < v then 1 else -1) * v) 0 := by
          have hl : HasDerivAt (fun t : ℝ ↦ y n + t * v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add (y n)
          have hd' : HasDerivAt xSqSinInv (if 0 < v then 1 else -1) (y n + 0 * v) := by
            simpa using hd
          exact hd'.comp (0 : ℝ) hl
        have hval : (if 0 < v then (1 : ℝ) else -1) * v = |v| := by
          split_ifs with hvp
          · rw [one_mul, abs_of_pos hvp]
          · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.1 hvp) hv)]
        rw [hval] at hcomp
        have hsub : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ne_of_gt ht
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
          (nhdsWithin_mono (0 : ℝ) hsub)
        refine hslope.congr fun t ↦ ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hev := (Metric.tendsto_nhds.1 hdir (1 / ((n : ℝ) + 1)) (by positivity)).and
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      obtain ⟨t, ht_dist, ht_mem⟩ := hev.exists
      exact ⟨t, ht_mem, by simpa [Real.dist_eq] using ht_dist⟩
    choose t ht_mem ht_dist using hex_t
    have ht_tend : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (ht_mem n).1⟩
      exact squeeze_zero (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2.le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq_tend : Tendsto (fun n : ℕ ↦ (y n, t n)) atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
      hy_tend.prodMk ht_tend
    have hval_tend : Tendsto (fun n : ℕ ↦
        (((xSqSinInv (y n + t n • v) - xSqSinInv (y n)) / t n : ℝ) : EReal))
        atTop (𝓝 ((|v| : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto |v|).comp ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hε)] with n hn
      simpa [Real.dist_eq, smul_eq_mul] using (ht_dist n).trans hn
    rw [clarkeDirDeriv_def]
    exact hval_tend.limsup_eq.symm.le.trans (limsup_comp_le_of_tendsto hq_tend
      (fun q : ℝ × ℝ ↦ (((xSqSinInv (q.1 + q.2 • v) - xSqSinInv q.1) / q.2 : ℝ) : EReal)))
  exact le_antisymm hle hge

/-- At `0`, the Clarke subdifferential of `xSqSinInv` is `{p : ℝ →L[ℝ] ℝ | |p 1| ≤ 1}`. -/
theorem clarkeSubdiff_xSqSinInv_zero :
    clarkeSubdiff xSqSinInv 0 = {p : ℝ →L[ℝ] ℝ | |p 1| ≤ 1} := by
  ext p
  rw [mem_clarkeSubdiff_iff, Set.mem_ofPred_eq,
    show (∀ v : ℝ, (p v : EReal) ≤ clarkeDirDeriv xSqSinInv 0 v) ↔ ∀ v : ℝ, p v ≤ |v| from
      forall_congr' fun v ↦ by rw [clarkeDirDeriv_xSqSinInv_zero, EReal.coe_le_coe_iff]]
  refine ⟨fun h ↦ abs_le.2 ?_, fun h v ↦ ?_⟩
  · have h1 := h 1; have hm1 := h (-1)
    rw [p.map_neg, abs_neg, abs_one] at hm1; rw [abs_one] at h1
    exact ⟨by linarith, h1⟩
  · rw [show p v = v * p 1 by simpa [smul_eq_mul] using p.map_smul v (1 : ℝ)]
    have habs := abs_le.1 h
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv]; nlinarith
    · rw [abs_of_neg hv]; nlinarith

/-- `xSqSinInv` is not strongly differentiable at `0` (despite being Fréchet differentiable at `0`
with derivative `0`). -/
theorem not_hasStrongDerivAt_xSqSinInv_zero (p : ℝ →L[ℝ] ℝ) :
    ¬ HasStrongDerivAt xSqSinInv p 0 := by
  intro hstr
  have hsing := (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
    locallyLipschitz_xSqSinInv 0).clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt.2 hstr
  have h1 : ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff xSqSinInv 0 := by
    rw [clarkeSubdiff_xSqSinInv_zero]; simp
  have hm1 : -(ContinuousLinearMap.id ℝ ℝ) ∈ clarkeSubdiff xSqSinInv 0 := by
    rw [clarkeSubdiff_xSqSinInv_zero]; simp
  rw [hsing, mem_singleton_iff] at h1 hm1
  have heq : ContinuousLinearMap.id ℝ ℝ = -(ContinuousLinearMap.id ℝ ℝ) := h1.trans hm1.symm
  have hval := DFunLike.congr_fun heq (1 : ℝ)
  norm_num at hval

private lemma convexOn_abs_real : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc |a • x + b • y| = |a * x + b * y| := rfl
    _ ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a • |x| + b • |y| := rfl

/-- Convex regularity witness: `x ↦ |x|` is Clarke regular at `0`. -/
theorem isClarkeRegularAt_abs_zero : IsClarkeRegularAt (fun x : ℝ ↦ |x|) 0 :=
  isClarkeRegularAt_of_convexOn isOpen_univ (mem_univ 0) convexOn_abs_real
    (by
      have h := isLocallyLipschitzWithAt_norm (E := ℝ) (0 : ℝ)
      exact ⟨1, by simpa [Real.norm_eq_abs] using h⟩)

/-- Concave sharpness witness: `x ↦ -|x|` is concave on `Set.univ` and `1`-Lipschitz, yet fails
`IsClarkeRegularAt` at `0`. -/
theorem not_isClarkeRegularAt_neg_abs_zero :
    ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -|x|) ∧
      LipschitzWith 1 (fun x : ℝ ↦ -|x|) ∧
      ¬ IsClarkeRegularAt (fun x : ℝ ↦ -|x|) 0 := by
  refine ⟨convexOn_abs_real.neg, ?_, fun hreg ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show -|x| - -|y| = -(|x| - |y|) by ring, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub x y
  · have hlim := hreg 1
    rw [clarkeDirDeriv_neg_abs_zero 1, abs_one] at hlim
    have hconst : (fun t : ℝ ↦ (((-|0 + t • (1 : ℝ)| - -|(0 : ℝ)|) / t : ℝ) : EReal))
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ ((-1 : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [zero_add, smul_eq_mul, mul_one, abs_zero, neg_zero, sub_zero, abs_of_pos ht, neg_div,
        div_self ht.ne']
    have hlim_neg : Tendsto (fun t : ℝ ↦ (((-|0 + t • (1 : ℝ)| - -|(0 : ℝ)|) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((-1 : ℝ) : EReal)) := tendsto_const_nhds.congr' hconst.symm
    have heq : (((1 : ℝ) : EReal)) = ((-1 : ℝ) : EReal) := tendsto_nhds_unique hlim hlim_neg
    have hreal : (1 : ℝ) = -1 := EReal.coe_eq_coe_iff.1 heq
    norm_num at hreal

end Witnesses

end VariationalAnalysis
