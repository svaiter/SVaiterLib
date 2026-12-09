/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/ODE/InclusionInvariance/PerturbedTracking.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/ODE/InclusionInvariance/PerturbedTracking.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.ODE.PerturbedInclusion

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Kushner–Clark Algebra, Internal Chain Transitivity, and Perturbed Tracking Helpers

This module provides foundational building blocks for asymptotic invariance and internal chain
transitivity of set-valued differential inclusions $\dot{\gamma}(t) \in -H(\gamma(t))$:

1. **Kushner–Clark noise algebra** (`ODE.isKushnerClarkNoise_add`,
   `ODE.isKushnerClarkNoise_neg`, `ODE.isKushnerClarkNoise_sub`,
   `ODE.isKushnerClarkNoise_of_tendsto_zero`, `ODE.tendsto_smul_zero_of_isKushnerClarkNoise`).
2. **Differential-inclusion internal chain transitivity** (`ODE.IsDiffInclusionICT`,
   `ODE.isDiffInclusionICT_def`, `ODE.isDiffInclusionICT_iff`, `ODE.isDiffInclusionICT_singleton`).
3. **Shifted interpolants and closed-thickening perturbed limit-curve criterion**
   (`ODE.stepClock_shift`, `ODE.interpolatedPath_shift_index`,
   `ODE.mem_Icc_stepClock_stepClockIndex`, `ODE.dist_interpolatedPath_cell_le`,
   `ODE.norm_interpolatedPath_le_max_norm`, `ODE.norm_le_of_mem_setValuedEnlargement`,
   `ODE.lipschitzOnWith_of_isDiffInclusionSolOn_compact`,
   `ODE.exists_subseq_tendstoUniformlyOn_Icc_fixed`,
   `ODE.isDiffInclusionSolOn_of_perturbed_tendstoUniformlyOn_cthickening`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace ODE

/-! ## Kushner–Clark Noise Algebra and Decay Helpers -/

section KushnerClarkAlgebra

/-- Sum of two Kushner–Clark noise sequences along the same step-size schedule `η`. -/
theorem isKushnerClarkNoise_add {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {η : ℕ → ℝ} {ζ₁ ζ₂ : ℕ → E}
    (h₁ : IsKushnerClarkNoise η ζ₁) (h₂ : IsKushnerClarkNoise η ζ₂) :
    IsKushnerClarkNoise η (fun k ↦ ζ₁ k + ζ₂ k) := by
  rw [isKushnerClarkNoise_iff] at h₁ h₂ ⊢
  intro T hT ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ T hT (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h₂ T hT (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn m hnm hmT ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.Ico n m, η k • (ζ₁ k + ζ₂ k) =
      (∑ k ∈ Finset.Ico n m, η k • ζ₁ k) + ∑ k ∈ Finset.Ico n m, η k • ζ₂ k := by
    simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hsum]
  exact (norm_add_le _ _).trans_lt (add_lt_add
    (hN₁ n ((le_max_left _ _).trans hn) m hnm hmT)
    (hN₂ n ((le_max_right _ _).trans hn) m hnm hmT) |>.trans_eq (add_halves ε))

/-- Negation of a Kushner–Clark noise sequence satisfies `IsKushnerClarkNoise`. -/
theorem isKushnerClarkNoise_neg {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {η : ℕ → ℝ} {ζ : ℕ → E} (h : IsKushnerClarkNoise η ζ) :
    IsKushnerClarkNoise η (fun k ↦ -ζ k) := by
  rw [isKushnerClarkNoise_iff] at h ⊢
  intro T hT ε hε
  obtain ⟨N, hN⟩ := h T hT ε hε
  refine ⟨N, fun n hn m hnm hmT ↦ ?_⟩
  simpa only [smul_neg, Finset.sum_neg_distrib, norm_neg] using hN n hn m hnm hmT

/-- Difference of two Kushner–Clark noise sequences satisfies `IsKushnerClarkNoise`. -/
theorem isKushnerClarkNoise_sub {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {η : ℕ → ℝ} {ζ₁ ζ₂ : ℕ → E}
    (h₁ : IsKushnerClarkNoise η ζ₁) (h₂ : IsKushnerClarkNoise η ζ₂) :
    IsKushnerClarkNoise η (fun k ↦ ζ₁ k - ζ₂ k) := by
  simpa only [sub_eq_add_neg] using isKushnerClarkNoise_add h₁ (isKushnerClarkNoise_neg h₂)

/-- Every sequence converging to `0` is Kushner–Clark negligible for any nonnegative step sizes. -/
theorem isKushnerClarkNoise_of_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ℕ → ℝ} {b : ℕ → E}
    (hη_nn : ∀ k, 0 ≤ η k) (hb : Tendsto b atTop (𝓝 0)) :
    IsKushnerClarkNoise η b := by
  rw [isKushnerClarkNoise_iff]
  intro T hT ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb (ε / (2 * T)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn m hnm hmT ↦ ?_⟩
  calc ‖∑ k ∈ Finset.Ico n m, η k • b k‖
      ≤ ∑ k ∈ Finset.Ico n m, ‖η k • b k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico n m, η k * (ε / (2 * T)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hη_nn k)]
        have hk_dist := hN k (hn.trans (Finset.mem_Ico.mp hk).1)
        rw [dist_zero_right] at hk_dist
        exact mul_le_mul_of_nonneg_left hk_dist.le (hη_nn k)
    _ = (∑ k ∈ Finset.Ico n m, η k) * (ε / (2 * T)) := (Finset.sum_mul _ _ _).symm
    _ ≤ T * (ε / (2 * T)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← stepClock_sub_of_le hnm]; linarith
    _ = ε / 2 := by field_simp [hT.ne']
    _ < ε := half_lt_self hε

/-- When `η k → 0` and `ζ` is Kushner–Clark noise, each single weighted step `η k • ζ k → 0`. -/
theorem tendsto_smul_zero_of_isKushnerClarkNoise {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] {η : ℕ → ℝ} {ζ : ℕ → E}
    (hη : Tendsto η atTop (𝓝 0)) (hζ : IsKushnerClarkNoise η ζ) :
    Tendsto (fun k ↦ η k • ζ k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hη.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := isKushnerClarkNoise_iff.mp hζ 1 zero_lt_one ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : η n ≤ 1 := by
    have hlt := Metric.mem_ball.mp (hN₁ n ((le_max_left _ _).trans hn))
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  have hle : stepClock η (n + 1) ≤ stepClock η n + 1 := by
    rw [stepClock_succ]; linarith
  have hlt := hN₂ n ((le_max_right _ _).trans hn) (n + 1) (Nat.le_succ n) hle
  simpa only [Nat.Ico_succ_singleton, Finset.sum_singleton, dist_zero_right] using hlt

end KushnerClarkAlgebra

/-! ## Differential-Inclusion Internal Chain Transitivity -/

section InternalChainTransitivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `L ⊆ E` is *internally chain transitive* for the differential inclusion
$\dot{\gamma} \in -H(\gamma)$ if `L` is nonempty and compact, and for every `ε > 0`, `T > 0`,
and `z₁, z₂ ∈ L`, there exists a finite chain of `k + 1` finite-horizon solutions `γ i` on
`[0, t i]` (`t i > T`) remaining inside `L` with `dist (γ 0 0) z₁ ≤ ε`,
`dist (γ (Fin.last k) (t (Fin.last k))) z₂ ≤ ε`, and jump gaps
`dist (γ i.castSucc (t i.castSucc)) (γ i.succ 0) ≤ ε`. -/
def IsDiffInclusionICT (H : E → Set E) (L : Set E) : Prop :=
  L.Nonempty ∧ IsCompact L ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃T : ℝ⦄, 0 < T → ∀ z₁ ∈ L, ∀ z₂ ∈ L,
      ∃ (k : ℕ) (γ : Fin (k + 1) → ℝ → E) (t : Fin (k + 1) → ℝ),
        (∀ i, T < t i) ∧ (∀ i, IsDiffInclusionSolOn H (t i) (γ i)) ∧
          (∀ i, ∀ s ∈ Set.Icc 0 (t i), γ i s ∈ L) ∧
          dist (γ 0 0) z₁ ≤ ε ∧ dist (γ (Fin.last k) (t (Fin.last k))) z₂ ≤ ε ∧
          ∀ i : Fin k, dist (γ i.castSucc (t i.castSucc)) (γ i.succ 0) ≤ ε

/-- Definitional equality for `ODE.IsDiffInclusionICT`. -/
lemma isDiffInclusionICT_def (H : E → Set E) (L : Set E) :
    IsDiffInclusionICT H L ↔
      L.Nonempty ∧ IsCompact L ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃T : ℝ⦄, 0 < T → ∀ z₁ ∈ L, ∀ z₂ ∈ L,
          ∃ (k : ℕ) (γ : Fin (k + 1) → ℝ → E) (t : Fin (k + 1) → ℝ),
            (∀ i, T < t i) ∧ (∀ i, IsDiffInclusionSolOn H (t i) (γ i)) ∧
              (∀ i, ∀ s ∈ Set.Icc 0 (t i), γ i s ∈ L) ∧
              dist (γ 0 0) z₁ ≤ ε ∧ dist (γ (Fin.last k) (t (Fin.last k))) z₂ ≤ ε ∧
              ∀ i : Fin k, dist (γ i.castSucc (t i.castSucc)) (γ i.succ 0) ≤ ε :=
  Iff.rfl

/-- Characterization of `ODE.IsDiffInclusionICT`. -/
@[simp, grind =]
lemma isDiffInclusionICT_iff {H : E → Set E} {L : Set E} :
    IsDiffInclusionICT H L ↔
      L.Nonempty ∧ IsCompact L ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃T : ℝ⦄, 0 < T → ∀ z₁ ∈ L, ∀ z₂ ∈ L,
          ∃ (k : ℕ) (γ : Fin (k + 1) → ℝ → E) (t : Fin (k + 1) → ℝ),
            (∀ i, T < t i) ∧ (∀ i, IsDiffInclusionSolOn H (t i) (γ i)) ∧
              (∀ i, ∀ s ∈ Set.Icc 0 (t i), γ i s ∈ L) ∧
              dist (γ 0 0) z₁ ≤ ε ∧ dist (γ (Fin.last k) (t (Fin.last k))) z₂ ≤ ε ∧
              ∀ i : Fin k, dist (γ i.castSucc (t i.castSucc)) (γ i.succ 0) ≤ ε :=
  Iff.rfl

/-- Any internally chain transitive set is nonempty. -/
lemma IsDiffInclusionICT.nonempty {H : E → Set E} {L : Set E} (hL : IsDiffInclusionICT H L) :
    L.Nonempty :=
  hL.1

/-- Any internally chain transitive set is compact. -/
lemma IsDiffInclusionICT.isCompact {H : E → Set E} {L : Set E} (hL : IsDiffInclusionICT H L) :
    IsCompact L :=
  hL.2.1

/-- Any equilibrium singleton `{z}` with `0 ∈ H z` is internally chain transitive. -/
theorem isDiffInclusionICT_singleton {H : E → Set E} {z : E} (hz : (0 : E) ∈ H z) :
    IsDiffInclusionICT H {z} := by
  refine ⟨singleton_nonempty z, isCompact_singleton, fun ε hε T _ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [mem_singleton_iff] at hz₁ hz₂
  refine ⟨0, fun _ _ ↦ z, fun _ ↦ T + 1, fun _ ↦ by linarith, fun _ ↦ ?_,
    fun _ _ _ ↦ mem_singleton z, by simpa [hz₁] using hε.le, by simpa [hz₂] using hε.le,
    fun i ↦ Fin.elim0 i⟩
  exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp,
    Eventually.of_forall fun _ ↦ by simpa using hz⟩

end InternalChainTransitivity

/-! ## Shifted Interpolants and Perturbed Limit-Curve Criterion -/

section TrackingHelpers

private lemma not_summable_shift {η : ℕ → ℝ} (hdiv : ¬ Summable η) (k₀ : ℕ) :
    ¬ Summable (fun j ↦ η (k₀ + j)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff k₀).not.mpr hdiv

/-- Step clock of a shifted step-size sequence expressed as a difference of the unshifted clock. -/
lemma stepClock_shift (η : ℕ → ℝ) (k₀ k : ℕ) :
    stepClock (fun j ↦ η (k₀ + j)) k = stepClock η (k₀ + k) - stepClock η k₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stepClock_succ, ih, show k₀ + (k + 1) = (k₀ + k) + 1 by omega, stepClock_succ]; ring

/-- Re-indexing a piecewise linear interpolant from index `k₀` shifts its time by `stepClock η k₀`.
-/
lemma interpolatedPath_shift_index {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hdiv : ¬ Summable η)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (z : ℕ → E) (k₀ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    interpolatedPath (fun j ↦ η (k₀ + j)) (fun j ↦ z (k₀ + j)) t =
      interpolatedPath η z (stepClock η k₀ + t) := by
  have hη' : ∀ j, 0 < η (k₀ + j) := fun j ↦ hη (k₀ + j)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [interpolatedPath_stepClock hη]
  · obtain ⟨hle, hlt⟩ := stepClockIndex_spec hη' (not_summable_shift hdiv k₀) ht_pos
    set j := stepClockIndex (fun i ↦ η (k₀ + i)) t
    have hmem : stepClock η k₀ + t ∈ Set.Icc (stepClock η (k₀ + j)) (stepClock η (k₀ + j + 1)) := by
      have h1 := stepClock_shift η k₀ j
      have h2 := stepClock_shift η k₀ (j + 1)
      rw [show k₀ + (j + 1) = k₀ + j + 1 by omega] at h2
      exact ⟨by linarith, by linarith⟩
    rw [interpolatedPath_eq_on_Icc hη' _ ⟨hle, hlt.le⟩, interpolatedPath_eq_on_Icc hη _ hmem,
      stepClock_shift η k₀ j, show k₀ + (j + 1) = k₀ + j + 1 by omega]
    congr 2; ring

/-- Every nonnegative time `t` belongs to the closed step-clock cell `[t_k, t_{k+1}]` of
`k = stepClockIndex η t`. -/
lemma mem_Icc_stepClock_stepClockIndex {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hdiv : ¬ Summable η) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Set.Icc (stepClock η (stepClockIndex η t)) (stepClock η (stepClockIndex η t + 1)) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [stepClock_succ, (hη 0).le]
  · exact ⟨(stepClockIndex_spec hη hdiv hpos).1, (stepClockIndex_spec hη hdiv hpos).2.le⟩

private lemma mem_cthickening_of_exists_dist_le {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {x y : E} {r : ℝ} (hy : y ∈ S) (hxy : dist x y ≤ r) :
    x ∈ Metric.cthickening r S :=
  Metric.mem_cthickening_iff.mpr <| (Metric.infEDist_le_edist_of_mem hy).trans <| by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy

private lemma infDist_le_of_mem_closure_thickening {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {z : E} {ε : ℝ} (hε : 0 ≤ ε) (hz : z ∈ closure (Metric.thickening ε S)) :
    Metric.infDist z S ≤ ε := by
  have hsub : closure (Metric.thickening ε S) ⊆ Metric.cthickening ε S :=
    closure_minimal (Metric.thickening_subset_cthickening ε S) Metric.isClosed_cthickening
  rw [Metric.infDist]
  exact ENNReal.toReal_le_of_le_ofReal hε (Metric.mem_cthickening_iff.mp (hsub hz))

private lemma tendsto_of_dist_tendsto_zero {E : Type*} [PseudoMetricSpace E] {a b : ℕ → E} {L : E}
    (hb : Tendsto b atTop (𝓝 L)) (hdiff : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hb hdiff ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdiff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
  linarith [dist_triangle (a n) (b n) L, hN₁ n ((le_max_left _ _).trans hn)]

/-- Within cell `[t_k, t_{k+1}]` of a Euler step `z (k + 1) = z k - η k • d k`, the interpolated
path stays within distance `η k * ‖d k‖` of `z k`. -/
lemma dist_interpolatedPath_cell_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℕ → ℝ} {z d : ℕ → E} {k : ℕ} {t : ℝ}
    (hη : ∀ j, 0 < η j) (hstep : z (k + 1) = z k - η k • d k)
    (hcell : t ∈ Set.Icc (stepClock η k) (stepClock η (k + 1))) :
    dist (interpolatedPath η z t) (z k) ≤ η k * ‖d k‖ := by
  rw [dist_eq_norm]
  calc ‖interpolatedPath η z t - z k‖
      ≤ ‖z (k + 1) - z k‖ := norm_interpolatedPath_sub_le hη z hcell
    _ = η k * ‖d k‖ := by
        rw [hstep, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hη k).le]

/-- Within cell `[t_k, t_{k+1}]`, the norm of `interpolatedPath η x t` is bounded by
`max ‖x k‖ ‖x (k + 1)‖`. -/
lemma norm_interpolatedPath_le_max_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (x : ℕ → E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (stepClock η k) (stepClock η (k + 1))) :
    ‖interpolatedPath η x t‖ ≤ max ‖x k‖ ‖x (k + 1)‖ := by
  let θ := (t - stepClock η k) / η k
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (hη k).le
  have hθ1 : θ ≤ 1 := (div_le_one (hη k)).mpr (by linarith [ht.2, stepClock_succ η k])
  rw [interpolatedPath_eq_on_Icc hη x ht,
    show x k + θ • (x (k + 1) - x k) = (1 - θ) • x k + θ • x (k + 1) by
      rw [sub_smul, smul_sub, one_smul]; abel]
  calc ‖(1 - θ) • x k + θ • x (k + 1)‖
      ≤ (1 - θ) * ‖x k‖ + θ * ‖x (k + 1)‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1), Real.norm_of_nonneg hθ0]
          using norm_add_le ((1 - θ) • x k) (θ • x (k + 1))
    _ ≤ (1 - θ) * max ‖x k‖ ‖x (k + 1)‖ + θ * max ‖x k‖ ‖x (k + 1)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
    _ = max ‖x k‖ ‖x (k + 1)‖ := by ring

/-- Norm bound on vectors in a `δ`-enlargement `setValuedEnlargement H δ x` from a neighborhood
bound on `H` around `K`. -/
lemma norm_le_of_mem_setValuedEnlargement {E : Type*} [NormedAddCommGroup E]
    {H : E → Set E} {K : Set E} {ρ₀ M₀ δ : ℝ} {x d : E}
    (hM_nhds : ∀ x ∈ K, ∀ y : E, dist y x ≤ ρ₀ → ∀ v ∈ H y, ‖v‖ ≤ M₀)
    (hx : x ∈ K) (hδ : δ ≤ ρ₀) (hd : d ∈ setValuedEnlargement H δ x) : ‖d‖ ≤ M₀ + ρ₀ := by
  obtain ⟨y, hy, w, hw, hdw⟩ := hd
  have hwM : ‖w‖ ≤ M₀ := hM_nhds x hx y (hy.trans hδ) w hw
  have hd_sub : ‖d - w‖ ≤ ρ₀ := by rw [← dist_eq_norm]; exact hdw.trans hδ
  linarith [norm_sub_norm_le d w]

private lemma mul_lt_of_lt_div_add_one {M d c : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hlt : d < c / (M + 1)) : M * d < c := by
  have hpos : 0 < M + 1 := by linarith
  calc M * d ≤ (M + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd
    _ < (M + 1) * (c / (M + 1)) := mul_lt_mul_of_pos_left hlt hpos
    _ = c := by field_simp [hpos.ne']

private lemma ae_ne_right_Icc (T : ℝ) : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ≠ T := by
  rw [ae_restrict_iff' measurableSet_Icc]
  exact (show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht

/-- A solution of `IsDiffInclusionSolOn H T γ` remaining in `K` where `‖H‖ ≤ M` is
`M`-Lipschitz on `[0, T]`. -/
lemma lipschitzOnWith_of_isDiffInclusionSolOn_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} {K : Set E} {M : ℝ≥0} {T : ℝ} {γ : ℝ → E}
    (hM : ∀ x ∈ K, ∀ v ∈ H x, ‖v‖ ≤ M) (hsol : IsDiffInclusionSolOn H T γ)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ K) : LipschitzOnWith M γ (Set.Icc 0 T) := by
  obtain ⟨v, hv, hrep, hae⟩ := hsol
  refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  rw [← norm_neg]; exact hM (γ t) (hmem t htmem) (-v t) ht

private lemma dist_min_le_dist (a b T : ℝ) : dist (min a T) (min b T) ≤ dist a b := by
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total a T with haT | hTa <;> rcases le_total b T with hbT | hTb
  · rw [min_eq_left haT, min_eq_left hbT]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
  · rw [min_eq_left haT, min_eq_right hTb]
    have h1 : |a - b| = b - a :=
      (abs_of_nonpos (sub_nonpos.mpr (haT.trans hTb))).trans (neg_sub a b)
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hTa, min_eq_left hbT]
    have h1 : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr (hbT.trans hTa))
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hTa, min_eq_right hTb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

/-- Arzelà–Ascoli subsequence extraction on a fixed compact interval `[0, T]` for equicontinuous
curves with values in a compact set `K`. -/
lemma exists_subseq_tendstoUniformlyOn_Icc_fixed
    {E : Type*} [PseudoMetricSpace E]
    {γ : ℕ → ℝ → E} {K : Set E} {M : ℝ≥0} {T : ℝ} (hT : 0 ≤ T) (hK : IsCompact K)
    (hmem : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, γ n t ∈ K)
    (hlip : ∀ n : ℕ, LipschitzOnWith M (γ n) (Set.Icc 0 T)) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ (∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K) ∧
      LipschitzOnWith M γ_lim (Set.Icc 0 T) ∧
      TendstoUniformlyOn (fun k ↦ γ (φ k)) γ_lim atTop (Set.Icc 0 T) := by
  let γext : ℕ → ℝ → E := fun n t ↦ γ n (min t T)
  have hmem_ext : ∀ n, ∀ t ≥ (0 : ℝ), γext n t ∈ K := fun n t ht ↦
    hmem n (min t T) ⟨le_min ht hT, min_le_right _ _⟩
  have hlip_ext : ∀ n, LipschitzOnWith M (γext n) (Set.Ici 0) := fun n ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n))
      (min a T) ⟨le_min ha hT, min_le_right _ _⟩ (min b T) ⟨le_min hb hT, min_le_right _ _⟩
    exact h1.trans (mul_le_mul_of_nonneg_left (dist_min_le_dist a b T) M.coe_nonneg)
  obtain ⟨φ, γ_lim, hφ, hlim_mem, hlim_lip, hlim_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK hmem_ext hlip_ext
  refine ⟨φ, γ_lim, hφ, fun t ht ↦ hlim_mem t ht.1, hlim_lip.mono fun _ ht ↦ ht.1, ?_⟩
  exact (hlim_unif T hT).congr (Eventually.of_forall fun k t ht ↦ by simp [γext, min_eq_left ht.2])

private lemma choose_right_increment_for_slope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {t T c ε : ℝ} {v : E}
    (htT : t < T) (hc : 0 < c) (hε : 0 < ε) (hdt : HasDerivAt γ v t) :
    ∃ h : ℝ, 0 < h ∧ h < T - t ∧ h < c ∧ dist (h⁻¹ • (γ (t + h) - γ t)) v < ε := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < T - t := Ioo_mem_nhdsGT (sub_pos.mpr htT)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < c := Ioo_mem_nhdsGT hc
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ (t + h) - γ t)) v < ε :=
    HasDerivAt.tendsto_slope_zero_right hdt |>.eventually (Metric.ball_mem_nhds v hε)
      |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨h, hh1.1, hh1.2, hh2.2, hh3⟩

private lemma neg_deriv_mem_of_closure_thickening_slopes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} (hH : IsMarchaudMap H) {T : ℝ} {γ_lim : ℝ → E} {v : ℝ → E}
    (ht : ∀ ε > (0 : ℝ), ∀ t ∈ Set.Icc 0 T, t ≠ T → HasDerivAt γ_lim (v t) t →
      ∃ h : ℝ, 0 < h ∧ t + h ∈ Set.Icc 0 T ∧ dist (h⁻¹ • (γ_lim (t + h) - γ_lim t)) (v t) < ε / 2 ∧
        -(h⁻¹ • (γ_lim (t + h) - γ_lim t)) ∈ closure (Metric.thickening (ε / 2) (H (γ_lim t)))) :
    ∀ t ∈ Set.Icc 0 T, t ≠ T → HasDerivAt γ_lim (v t) t → -v t ∈ H (γ_lim t) := by
  intro t htmem htT hdt
  rw [(hH.isClosed_apply (γ_lim t)).mem_iff_infDist_zero (hH.nonempty (γ_lim t))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨h, _, _, hh_slope, havg_mem⟩ := ht ε hε t htmem htT hdt
  have hinf1 := infDist_le_of_mem_closure_thickening (half_pos hε).le havg_mem
  have hinf2 : Metric.infDist (-v t) (H (γ_lim t)) ≤
      Metric.infDist (-(h⁻¹ • (γ_lim (t + h) - γ_lim t))) (H (γ_lim t)) +
        dist (-v t) (-(h⁻¹ • (γ_lim (t + h) - γ_lim t))) := Metric.infDist_le_infDist_add_dist
  rw [dist_neg_neg, dist_comm] at hinf2
  linarith

/-- Uniform limits on `[0, T]` of piecewise linear interpolants of perturbed Euler iterates lying
eventually in `Metric.cthickening (θ n) K` with `θ n → 0`, `δ n → 0`, and `ε_step n → 0` are
differential inclusion solutions of `H` staying in `K`. -/
lemma isDiffInclusionSolOn_of_perturbed_tendstoUniformlyOn_cthickening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K) {T : ℝ} (hT : 0 < T)
    {z d : ℕ → ℕ → E} {η : ℕ → ℕ → ℝ} {ε_step δ θ : ℕ → ℝ} {γ_lim : ℝ → E}
    (hη_pos : ∀ n k, 0 < η n k) (hη_div : ∀ n, ¬ Summable (η n))
    (hη_ev : ∀ᶠ n in atTop, ∀ k, stepClock (η n) k ≤ T → η n k ≤ ε_step n)
    (hε_lim : Tendsto ε_step atTop (𝓝 0)) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hθ_lim : Tendsto θ atTop (𝓝 0)) (hstep : ∀ n k, z n (k + 1) = z n k - η n k • d n k)
    (hmem : ∀ᶠ n in atTop, ∀ k, stepClock (η n) k ≤ T → z n k ∈ Metric.cthickening (θ n) K)
    (hpert : ∀ᶠ n in atTop, ∀ k, stepClock (η n) k ≤ T →
      d n k ∈ setValuedEnlargement H (δ n) (z n k))
    (hunif : TendstoUniformlyOn (fun n ↦ interpolatedPath (η n) (z n)) γ_lim atTop (Set.Icc 0 T)) :
    IsDiffInclusionSolOn H T γ_lim ∧ ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := by
  have hK1 : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨ρ₀, hρ₀, M₀, _, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK1
  let M : ℝ≥0 := ⟨M₀ + ρ₀, by positivity⟩
  have hθ_le1 : ∀ᶠ n in atTop, θ n ≤ 1 := by
    filter_upwards [hθ_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
    have hlt := Metric.mem_ball.mp hn; rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  have hδ_leρ : ∀ᶠ n in atTop, δ n ≤ ρ₀ := by
    filter_upwards [hδ_lim.eventually (Metric.ball_mem_nhds 0 hρ₀)] with n hn
    have hlt := Metric.mem_ball.mp hn; rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  have hd_bdd : ∀ᶠ n in atTop, ∀ k, stepClock (η n) k ≤ T → ‖d n k‖ ≤ M := by
    filter_upwards [hθ_le1, hδ_leρ, hmem, hpert] with n hnθ hnδ hnmem hnpert k hk
    have hzk1 : z n k ∈ Metric.cthickening 1 K := Metric.cthickening_mono hnθ K (hnmem k hk)
    exact norm_le_of_mem_setValuedEnlargement hM_nhds hzk1 hnδ (hnpert k hk)
  have hlip_ev : ∀ᶠ n in atTop, LipschitzOnWith M (interpolatedPath (η n) (z n)) (Set.Icc 0 T) :=
    hd_bdd.mono fun n hn ↦ lipschitzOnWith_interpolatedPath_Icc (hη_pos n) (hη_div n) (hstep n) hn
  have hlim_lip : LipschitzOnWith M γ_lim (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    refine le_of_tendsto ((hunif.tendsto_at ha).dist (hunif.tendsto_at hb))
      (hlip_ev.mono fun n hn ↦ (lipschitzOnWith_iff_dist_le_mul.mp hn) a ha b hb)
  have hMeps_lim : Tendsto (fun n ↦ (M : ℝ) * ε_step n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε_lim.const_mul (M : ℝ)
  have hcell_close : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T,
      dist (z n (stepClockIndex (η n) t)) (interpolatedPath (η n) (z n) t) ≤
        (M : ℝ) * ε_step n := by
    filter_upwards [hd_bdd, hη_ev] with n hn hηn t ht
    set k := stepClockIndex (η n) t
    have hcell := mem_Icc_stepClock_stepClockIndex (hη_pos n) (hη_div n) ht.1
    rw [dist_comm]
    calc dist (interpolatedPath (η n) (z n) t) (z n k)
        ≤ η n k * ‖d n k‖ := dist_interpolatedPath_cell_le (hη_pos n) (hstep n k) hcell
      _ ≤ ε_step n * (M : ℝ) := mul_le_mul (hηn k (hcell.1.trans ht.2)) (hn k (hcell.1.trans ht.2))
          (norm_nonneg _) ((hη_pos n k).le.trans (hηn k (hcell.1.trans ht.2)))
      _ = (M : ℝ) * ε_step n := mul_comm _ _
  have hlim_mem : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := fun t ht ↦ by
    have hdiff : Tendsto (fun n ↦ dist (z n (stepClockIndex (η n) t))
        (interpolatedPath (η n) (z n) t)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
        (hcell_close.mono fun n hn ↦ hn t ht) hMeps_lim
    have hz_lim := tendsto_of_dist_tendsto_zero (hunif.tendsto_at ht) hdiff
    by_cases hKne : K.Nonempty
    · have hinf0 : Metric.infDist (γ_lim t) K = 0 := by
        have hlim_rhs : Tendsto (fun n : ℕ ↦ max (θ n) 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [max_eq_left le_rfl, add_zero] using
            (hθ_lim.max (tendsto_const_nhds (x := (0 : ℝ)))).add
              tendsto_one_div_add_atTop_nhds_zero_nat
        refine le_antisymm (le_of_tendsto_of_tendsto
          ((Metric.continuous_infDist_pt K).tendsto (γ_lim t) |>.comp hz_lim) hlim_rhs ?_)
          Metric.infDist_nonneg
        filter_upwards [hmem] with n hn
        have hmem_n := hn (stepClockIndex (η n) t)
          ((mem_Icc_stepClock_stepClockIndex (hη_pos n) (hη_div n) ht.1).1.trans ht.2)
        have hpos : (0 : ℝ) < max (θ n) 0 + 1 / ((n : ℝ) + 1) := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith [le_max_right (θ n) 0]
        have hlt_th := Metric.cthickening_subset_thickening' hpos
          (by linarith [le_max_left (θ n) 0, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          K hmem_n
        exact ((Metric.mem_thickening_iff_infDist_lt hKne).mp hlt_th).le
      exact (hK.isClosed.mem_iff_infDist_zero hKne).mpr hinf0
    · obtain ⟨n, hn⟩ := hmem.exists
      have hm := hn (stepClockIndex (η n) t)
        ((mem_Icc_stepClock_stepClockIndex (hη_pos n) (hη_div n) ht.1).1.trans ht.2)
      rw [Set.not_nonempty_iff_eq_empty.mp hKne, Metric.cthickening_empty] at hm
      exact False.elim hm
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hT.le hlim_lip
  refine ⟨⟨v, hv_int, hrep, ?_⟩, hlim_mem⟩
  filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, ae_ne_right_Icc T] with
    t ⟨hdt, _⟩ htmem htT
  refine neg_deriv_mem_of_closure_thickening_slopes hH (fun ε hε t htmem htT hdt ↦ ?_)
    t htmem htT hdt
  obtain ⟨ρ, hρ, hsub_enl⟩ := hH.exists_enlargement_subset_thickening (γ_lim t) (half_pos hε)
  obtain ⟨h, hh_pos, hhT, hhρ, hh_slope⟩ := choose_right_increment_for_slope
    (htmem.2.lt_of_ne htT) (show 0 < (ρ / 4) / ((M : ℝ) + 1) by positivity) (half_pos hε) hdt
  have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [htmem.1], by linarith⟩
  refine ⟨h, hh_pos, hth_mem, hh_slope, ?_⟩
  have hlim_q := (((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹).neg
  refine isClosed_closure.mem_of_tendsto hlim_q ?_
  have hev_unif : ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 T,
      dist (γ_lim s) (interpolatedPath (η n) (z n) s) < ρ / 4 :=
    Metric.tendstoUniformlyOn_iff.mp hunif (ρ / 4) (by positivity)
  have hev_δ : ∀ᶠ n in atTop, δ n < ρ / 4 :=
    hδ_lim.eventually (gt_mem_nhds (show 0 < ρ / 4 by positivity))
  have hev_M : ∀ᶠ n in atTop, (M : ℝ) * ε_step n < ρ / 4 :=
    hMeps_lim.eventually (gt_mem_nhds (show 0 < ρ / 4 by positivity))
  have hC : Convex ℝ (Metric.thickening (ε / 2) (H (γ_lim t))) :=
    (hH.convex (γ_lim t)).thickening (ε / 2)
  filter_upwards [hev_unif, hev_δ, hev_M, hd_bdd, hη_ev, hpert] with
    n hn_unif hn_δ hn_Meps hn_bdd hn_η hn_pert
  have hq : -(((t + h) - t)⁻¹ •
      (interpolatedPath (η n) (z n) (t + h) - interpolatedPath (η n) (z n) t)) ∈
      Metric.thickening (ε / 2) (H (γ_lim t)) := by
    refine neg_smul_sub_interpolatedPath_mem_of_convex (hη_pos n) (hη_div n) (hstep n)
      hC htmem.1 (lt_add_of_pos_right t hh_pos) ?_
    intro k _ hpos_w
    set s : ℝ := max t (stepClock (η n) k)
    have hs_mem_Icc : s ∈ Set.Icc 0 T :=
      ⟨htmem.1.trans (le_max_left _ _), hpos_w.le.trans ((min_le_left _ _).trans hth_mem.2)⟩
    have hs_cell : s ∈ Set.Icc (stepClock (η n) k) (stepClock (η n) (k + 1)) :=
      ⟨le_max_right _ _, hpos_w.le.trans (min_le_right _ _)⟩
    have hclk_k : stepClock (η n) k ≤ T := (le_max_right _ _).trans hs_mem_Icc.2
    have hdist_zk_s : dist (z n k) (interpolatedPath (η n) (z n) s) < ρ / 4 := by
      rw [dist_comm]
      have h1 := dist_interpolatedPath_cell_le (hη_pos n) (hstep n k) hs_cell
      have h2 : η n k * ‖d n k‖ ≤ ε_step n * (M : ℝ) :=
        mul_le_mul (hn_η k hclk_k) (hn_bdd k hclk_k) (norm_nonneg _)
          ((hη_pos n k).le.trans (hn_η k hclk_k))
      linarith [mul_comm (ε_step n) (M : ℝ)]
    have hdist_s_lim : dist (interpolatedPath (η n) (z n) s) (γ_lim s) < ρ / 4 := by
      rw [dist_comm]; exact hn_unif s hs_mem_Icc
    have hst : dist s t ≤ h := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
      linarith [hpos_w.le.trans (min_le_left _ _)]
    have hdist_lim_t : dist (γ_lim s) (γ_lim t) < ρ / 4 :=
      ((lipschitzOnWith_iff_dist_le_mul.mp hlim_lip) s hs_mem_Icc t htmem).trans_lt
        (mul_lt_of_lt_div_add_one M.coe_nonneg dist_nonneg (hst.trans_lt hhρ))
    obtain ⟨y, hy, w, hw, hdw⟩ := hn_pert k hclk_k
    have hy_gt : dist y (γ_lim t) ≤ ρ := by
      linarith [dist_triangle y (z n k) (γ_lim t),
        dist_triangle (z n k) (interpolatedPath (η n) (z n) s) (γ_lim t),
        dist_triangle (interpolatedPath (η n) (z n) s) (γ_lim s) (γ_lim t)]
    exact hsub_enl ⟨y, hy_gt, w, hw, hdw.trans (by linarith)⟩
  rw [add_sub_cancel_left] at hq
  exact subset_closure hq

end TrackingHelpers

end ODE
