/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/ODE/InclusionInvariance/KushnerClark.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/ODE/InclusionInvariance/KushnerClark.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.PerturbedTracking

import SVaiterLib.PaperLib.Probability.StochasticApproximation.LyapunovLimit
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Perturbed Kushner–Clark Limit Curves and Internal Chain Transitivity

This module proves asymptotic invariance, limit-curve extraction, short-horizon shadowing, and
internal chain transitivity for perturbed discrete Marchaud differential inclusions with
Kushner–Clark noise:

- `ODE.aptOmegaLimit_nonempty_and_subset_of_perturbed`
- `ODE.tendsto_infDist_aptOmegaLimit_of_perturbed`
- `ODE.exists_subseq_tendstoUniformlyOn_shift_of_perturbed`
- `ODE.exists_time_approx_isDiffInclusionSolOn_aptOmegaLimit`
- `ODE.aptOmegaLimit_isDiffInclusionICT_of_perturbed`
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace ODE

private lemma not_summable_shift {η : ℕ → ℝ} (hdiv : ¬ Summable η) (k₀ : ℕ) :
    ¬ Summable (fun j ↦ η (k₀ + j)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff k₀).not.mpr hdiv

private lemma mem_cthickening_of_exists_dist_le {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x y : X} {r : ℝ} (hy : y ∈ S) (hxy : dist x y ≤ r) :
    x ∈ Metric.cthickening r S :=
  Metric.mem_cthickening_iff.mpr <| (Metric.infEDist_le_edist_of_mem hy).trans <| by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy

private lemma tendsto_of_dist_tendsto_zero {X : Type*} [PseudoMetricSpace X] {a b : ℕ → X} {L : X}
    (hb : Tendsto b atTop (𝓝 L)) (hdiff : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hb hdiff ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdiff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
  linarith [dist_triangle (a n) (b n) L, hN₁ n ((le_max_left _ _).trans hn)]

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
  · rw [min_eq_right hTa, min_eq_right hTb]; norm_num

section PerturbedKushnerClark

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma tendsto_diff_zero_of_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ : IsKushnerClarkNoise η ζ) :
    Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
  obtain ⟨ρ₀, hρ₀, M₀, _, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK
  have hd_bdd : ∀ᶠ k in atTop, ‖d k‖ ≤ M₀ + ρ₀ := by
    filter_upwards [hδ_zero.eventually (Metric.ball_mem_nhds 0 hρ₀)] with k hk
    have hlt := Metric.mem_ball.mp hk; rw [Real.dist_eq, sub_zero] at hlt
    exact norm_le_of_mem_setValuedEnlargement hM_nhds (hzK k) ((le_abs_self _).trans hlt.le)
      (hd_pert k)
  have hηd_zero : Tendsto (fun k ↦ η k • d k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hd_bdd
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hη_zero (ε / (M₀ + ρ₀ + 1)) (by positivity)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 := hN₁ k ((le_max_left _ _).trans hk)
    have h2 := hN₂ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos k)] at h2
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hη_pos k).le]
    calc η k * ‖d k‖ ≤ η k * (M₀ + ρ₀) := mul_le_mul_of_nonneg_left h1 (hη_pos k).le
      _ < (ε / (M₀ + ρ₀ + 1)) * (M₀ + ρ₀ + 1) := by
          refine mul_lt_mul_of_nonneg h2 (by linarith) (hη_pos k).le ?_
          linarith [norm_nonneg (d k), h1]
      _ = ε := by field_simp [show M₀ + ρ₀ + 1 ≠ 0 by linarith [norm_nonneg (d k), h1]]
  have hηζ_zero : Tendsto (fun k ↦ η k • ζ k) atTop (𝓝 0) :=
    tendsto_smul_zero_of_isKushnerClarkNoise hη_zero hζ
  have heq : (fun k ↦ ‖z (k + 1) - z k‖) = fun k ↦ ‖-(η k • d k) + η k • ζ k‖ := by
    funext k; rw [hstep k, smul_add, smul_neg]; congr 1; abel
  rw [heq]
  simpa only [neg_zero, add_zero, norm_zero] using (hηd_zero.neg.add hηζ_zero).norm

/-- Under perturbed Marchaud inclusion dynamics `z (k + 1) = z k + η k • (-d k + ζ k)` with
`z k ∈ K` compact, `d k ∈ H_{δ k}(z k)`, `δ k → 0`, `η k → 0`, and Kushner–Clark noise `ζ`,
`aptOmegaLimit (interpolatedPath η z)` is a nonempty compact subset of `K`. -/
theorem aptOmegaLimit_nonempty_and_subset_of_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ : IsKushnerClarkNoise η ζ) :
    let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)
    L.Nonempty ∧ L ⊆ K ∧ IsCompact L := by
  intro L
  have hdiff_zero :=
    tendsto_diff_zero_of_perturbed hH hK hη_pos hη_zero hstep hzK hd_pert hδ_zero hζ
  have hcell_dist : Tendsto (fun t : ℝ ↦
      dist (interpolatedPath η z t) (z (stepClockIndex η t))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (hdiff_zero.comp (tendsto_stepClockIndex_atTop hη_pos hη_div))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [dist_eq_norm]
    exact norm_interpolatedPath_sub_le hη_pos z (mem_Icc_stepClock_stepClockIndex hη_pos hη_div ht)
  have hev_cthick : ∀ᶠ t in atTop, interpolatedPath η z t ∈ Metric.cthickening 1 K := by
    filter_upwards [hcell_dist.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht
    have hlt := Metric.mem_ball.mp ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
    exact mem_cthickening_of_exists_dist_le (hzK (stepClockIndex η t)) hlt.le
  obtain ⟨hne, _, hcomp⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK.cthickening hev_cthick
  have hsub : L ⊆ K := fun w hw ↦ by
    obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hw
    have hcomp_dist0 : Tendsto (fun m ↦
        dist (interpolatedPath η z (τ m)) (z (stepClockIndex η (τ m)))) atTop (𝓝 0) :=
      hcell_dist.comp hτ_top
    have hcomp_dist : Tendsto (fun m ↦
        dist (z (stepClockIndex η (τ m))) (interpolatedPath η z (τ m))) atTop (𝓝 0) := by
      simpa only [dist_comm] using hcomp_dist0
    exact hK.isClosed.mem_of_tendsto (tendsto_of_dist_tendsto_zero hτ_lim hcomp_dist)
      (Eventually.of_forall fun m ↦ hzK _)
  exact ⟨hne, hsub, hcomp⟩

/-- Both the discrete iterates `z k` and the interpolated curve `interpolatedPath η z t` converge
in distance to `aptOmegaLimit (interpolatedPath η z)`. -/
theorem tendsto_infDist_aptOmegaLimit_of_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ : IsKushnerClarkNoise η ζ) :
    let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)
    Tendsto (fun k ↦ Metric.infDist (z k) L) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        Metric.infDist (ProbabilityTheory.interpolatedPath η z t) L) atTop (𝓝 0) := by
  intro L
  have hdiff_zero :=
    tendsto_diff_zero_of_perturbed hH hK hη_pos hη_zero hstep hzK hd_pert hδ_zero hζ
  have hev_cthick : ∀ᶠ t in atTop, interpolatedPath η z t ∈ Metric.cthickening 1 K := by
    have hcell_dist : Tendsto (fun t : ℝ ↦
        dist (interpolatedPath η z t) (z (stepClockIndex η t))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (hdiff_zero.comp (tendsto_stepClockIndex_atTop hη_pos hη_div))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [dist_eq_norm]
      exact norm_interpolatedPath_sub_le hη_pos z
        (mem_Icc_stepClock_stepClockIndex hη_pos hη_div ht)
    filter_upwards [hcell_dist.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht
    have hlt := Metric.mem_ball.mp ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
    exact mem_cthickening_of_exists_dist_le (hzK (stepClockIndex η t)) hlt.le
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_cthick
  let T₁ : ℝ := max T₀ 0
  let K' : Set E := (interpolatedPath η z '' Set.Icc 0 T₁) ∪ Metric.cthickening 1 K
  have hK' : IsCompact K' :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_interpolatedPath hη_pos hη_div z).continuousOn).union hK.cthickening
  have hXK' : ∀ t ≥ (0 : ℝ), interpolatedPath η z t ∈ K' := fun t ht ↦ by
    rcases le_or_gt t T₁ with hle | hgt
    · exact Or.inl ⟨t, ⟨ht, hle⟩, rfl⟩
    · exact Or.inr (hT₀ t ((le_max_left _ _).trans hgt.le))
  obtain ⟨_, _, hpath⟩ := tendsto_infDist_of_aptOmegaLimit_subset hK' hXK' Subset.rfl
  have hclock : Tendsto (stepClock η) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable fun k ↦ (hη_pos k).le).mpr hη_div
  have hdisc : Tendsto (fun k ↦ Metric.infDist (z k) L) atTop (𝓝 0) :=
    (hpath.comp hclock).congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [interpolatedPath_stepClock hη_pos]
  exact ⟨hdisc, hpath⟩

/-- **Trajectory extraction and invariance under Kushner–Clark noise**: for every sequence
`τ m → +∞`, a subsequence of shifted interpolants `s ↦ interpolatedPath η z (τ (φ m) + s)`
converges uniformly on every `[0, T]` to a global solution `γ_lim` of $\dot{\gamma} \in -H(\gamma)$
taking values in `aptOmegaLimit (interpolatedPath η z)`. -/
theorem exists_subseq_tendstoUniformlyOn_shift_of_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ : IsKushnerClarkNoise η ζ) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ IsDiffInclusionSol H γ_lim ∧
      (∀ s ≥ (0 : ℝ),
        γ_lim s ∈ ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)) ∧
      ∀ T ≥ (0 : ℝ),
        TendstoUniformlyOn (fun m s ↦ ProbabilityTheory.interpolatedPath η z (τ (φ m) + s))
          γ_lim atTop (Set.Icc 0 T) := by
  classical
  let k : ℕ → ℕ := fun m ↦ stepClockIndex η (τ m)
  have hk_top : Tendsto k atTop atTop := (tendsto_stepClockIndex_atTop hη_pos hη_div).comp hτ
  let ηs : ℕ → ℕ → ℝ := fun m j ↦ η (k m + j)
  let zs : ℕ → ℕ → E := fun m j ↦ z (k m + j)
  let ds : ℕ → ℕ → E := fun m j ↦ d (k m + j)
  let ζs : ℕ → ℕ → E := fun m j ↦ ζ (k m + j)
  let Ws : ℕ → ℕ → E := fun m j ↦ ∑ l ∈ Finset.range j, ηs m l • ζs m l
  let Ys : ℕ → ℕ → E := fun m j ↦ zs m j - Ws m j
  have hηs_pos : ∀ m j, 0 < ηs m j := fun m j ↦ hη_pos (k m + j)
  have hηs_div : ∀ m, ¬ Summable (ηs m) := fun m ↦ not_summable_shift hη_div (k m)
  have hYs_step : ∀ m j, Ys m (j + 1) = Ys m j - ηs m j • ds m j := fun m j ↦ by
    have h1 := hstep (k m + j)
    dsimp only [Ys, zs, Ws, ηs, ds, ζs]
    rw [Finset.sum_range_succ, show k m + (j + 1) = (k m + j) + 1 by omega, h1, smul_add,
      smul_neg]
    abel
  obtain ⟨ρ₀, hρ₀, M₀, _, hM_nhds⟩ :=
    hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK.cthickening
  let M : ℝ≥0 := ⟨M₀ + ρ₀ + 1, by positivity⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by change 0 < M₀ + ρ₀ + 1; positivity
  let Good : ℕ → ℕ → Prop := fun m N ↦
    0 < τ m ∧ η (k m) ≤ 1 ∧ ∀ j : ℕ, stepClock (ηs m) j ≤ (N : ℝ) + 2 →
      δ (k m + j) ≤ min (ρ₀ / 2) (1 / ((N : ℝ) + 1)) ∧ η (k m + j) ≤ 1 / ((N : ℝ) + 1) ∧
        (M : ℝ) * η (k m + j) ≤ 1 ∧ ‖Ws m j‖ ≤ min (ρ₀ / 2) (1 / ((N : ℝ) + 1))
  have hGood_ev : ∀ N : ℕ, ∀ᶠ m in atTop, Good m N := fun N ↦ by
    have h1 := hτ.eventually_gt_atTop 0
    have h2 : ∀ᶠ m in atTop, η (k m) ≤ 1 := by
      filter_upwards [(hη_zero.comp hk_top).eventually (gt_mem_nhds zero_lt_one)] with m hm using
        hm.le
    obtain ⟨Nδ, hNδ⟩ := eventually_atTop.mp (hδ_zero.eventually (Metric.ball_mem_nhds 0
      (lt_min (half_pos hρ₀) (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1)))))
    obtain ⟨Nη, hNη⟩ := eventually_atTop.mp
      (hη_zero.eventually (gt_mem_nhds (show 0 < 1 / ((N : ℝ) + 1) by positivity)))
    obtain ⟨NM, hNM⟩ := eventually_atTop.mp
      (hη_zero.eventually (gt_mem_nhds (show 0 < 1 / (M : ℝ) by positivity)))
    obtain ⟨Nζ, hNζ⟩ := isKushnerClarkNoise_iff.mp hζ ((N : ℝ) + 2) (by positivity)
      (min (ρ₀ / 2) (1 / ((N : ℝ) + 1))) (lt_min (half_pos hρ₀) (by positivity))
    have hk_big := hk_top.eventually_ge_atTop (max (max Nδ Nη) (max NM Nζ))
    filter_upwards [h1, h2, hk_big] with m hm1 hm2 hkm
    refine ⟨hm1, hm2, fun j hj ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlt := Metric.mem_ball.mp (hNδ (k m + j) (by omega))
      rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans hlt.le
    · exact (hNη (k m + j) (by omega)).le
    · have hlt := (hNM (k m + j) (by omega)).le
      have hmul := mul_le_mul_of_nonneg_left hlt M.coe_nonneg
      rwa [mul_one_div_cancel hM_pos.ne'] at hmul
    · have hW_eq : Ws m j = ∑ l ∈ Finset.Ico (k m) (k m + j), η l • ζ l := by
        dsimp only [Ws, ηs, ζs]
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hclk_le : stepClock η (k m + j) ≤ stepClock η (k m) + ((N : ℝ) + 2) := by
        have := stepClock_shift η (k m) j; dsimp only [ηs] at hj; linarith
      rw [hW_eq]
      exact (hNζ (k m) (by omega) (k m + j) (Nat.le_add_right _ _) hclk_le).le
  let R : ℕ → ℕ := fun m ↦
    if hne : ((Finset.range (m + 1)).filter (Good m)).Nonempty then
      ((Finset.range (m + 1)).filter (Good m)).max' hne
    else 0
  have hR_top : Tendsto R atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    obtain ⟨M₀', hM₀'⟩ := eventually_atTop.mp (hGood_ev N)
    refine ⟨max N M₀', fun m hm ↦ ?_⟩
    have hmem : N ∈ (Finset.range (m + 1)).filter (Good m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hM₀' m ((le_max_right _ _).trans hm)⟩
    have hne : ((Finset.range (m + 1)).filter (Good m)).Nonempty := ⟨N, hmem⟩
    simpa only [R, dite_eq_left hne] using Finset.le_max' _ N hmem
  have hR_good : ∀ᶠ m in atTop, Good m (R m) := by
    obtain ⟨M₀', hM₀'⟩ := eventually_atTop.mp (hGood_ev 0)
    refine eventually_atTop.mpr ⟨M₀', fun m hm ↦ ?_⟩
    have hmem : 0 ∈ (Finset.range (m + 1)).filter (Good m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), hM₀' m hm⟩
    have hne : ((Finset.range (m + 1)).filter (Good m)).Nonempty := ⟨0, hmem⟩
    simpa only [R, dite_eq_left hne] using (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  let γtilde : ℕ → ℝ → E := fun m s ↦
    if Good m (R m) then interpolatedPath (ηs m) (Ys m) (min s (R m : ℝ)) else zs m 0
  have hds_bdd_of_good : ∀ m, Good m (R m) → ∀ j, stepClock (ηs m) j ≤ (R m : ℝ) →
      ‖ds m j‖ ≤ M := fun m hm j hj ↦ by
    have hgoodj := hm.2.2 j (by linarith)
    have hzk1 : zs m j ∈ Metric.cthickening 1 K :=
      Metric.cthickening_mono (by positivity) K (mem_cthickening_of_exists_dist_le (hzK _)
        (by rw [dist_self]))
    have hδ_le : δ (k m + j) ≤ ρ₀ := by
      linarith [hgoodj.1, min_le_left (ρ₀ / 2) (1 / ((R m : ℝ) + 1)), hρ₀]
    have hnorm := norm_le_of_mem_setValuedEnlargement hM_nhds hzk1 hδ_le (hd_pert (k m + j))
    change ‖ds m j‖ ≤ M₀ + ρ₀ + 1; linarith
  have hγtilde_mem : ∀ m, ∀ s ≥ (0 : ℝ), γtilde m s ∈ Metric.cthickening 2 K := fun m s hs ↦ by
    dsimp only [γtilde]; split_ifs with hm
    · set u := min s (R m : ℝ)
      have hu_nn : 0 ≤ u := le_min hs (Nat.cast_nonneg _)
      have hu_le : u ≤ (R m : ℝ) := min_le_right _ _
      set j := stepClockIndex (ηs m) u
      have hcell := mem_Icc_stepClock_stepClockIndex (hηs_pos m) (hηs_div m) hu_nn
      have hclk : stepClock (ηs m) j ≤ (R m : ℝ) := hcell.1.trans hu_le
      have hgoodj := hm.2.2 j (by linarith)
      have hdist_u_Y : dist (interpolatedPath (ηs m) (Ys m) u) (Ys m j) ≤ 1 := by
        calc dist (interpolatedPath (ηs m) (Ys m) u) (Ys m j)
            ≤ ηs m j * ‖ds m j‖ := dist_interpolatedPath_cell_le (hηs_pos m) (hYs_step m j) hcell
          _ ≤ ηs m j * (M : ℝ) :=
              mul_le_mul_of_nonneg_left (hds_bdd_of_good m hm j hclk) (hηs_pos m j).le
          _ ≤ 1 := by rw [mul_comm]; exact hgoodj.2.2.1
      have hdist_Y_z : dist (Ys m j) (zs m j) ≤ 1 := by
        rw [dist_eq_norm, show Ys m j - zs m j = -Ws m j by dsimp [Ys]; abel, norm_neg]
        exact hgoodj.2.2.2.trans ((min_le_right _ _).trans (div_le_self zero_le_one (by linarith)))
      exact mem_cthickening_of_exists_dist_le (hzK (k m + j))
        (by linarith [dist_triangle (interpolatedPath (ηs m) (Ys m) u) (Ys m j) (zs m j)])
    · exact Metric.cthickening_mono (show (0 : ℝ) ≤ 2 by norm_num) K
        (mem_cthickening_of_exists_dist_le (hzK (k m + 0)) (by rw [dist_self]))
  have hγtilde_lip : ∀ m, LipschitzOnWith M (γtilde m) (Set.Ici 0) := fun m ↦ by
    dsimp only [γtilde]; split_ifs with hm
    · have hlip_Icc : LipschitzOnWith M (interpolatedPath (ηs m) (Ys m)) (Set.Icc 0 (R m : ℝ)) :=
        lipschitzOnWith_interpolatedPath_Icc (hηs_pos m) (hηs_div m) (hYs_step m)
          (hds_bdd_of_good m hm)
      rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
      have ha' : min a (R m : ℝ) ∈ Set.Icc 0 (R m : ℝ) :=
        ⟨le_min ha (Nat.cast_nonneg _), min_le_right _ _⟩
      have hb' : min b (R m : ℝ) ∈ Set.Icc 0 (R m : ℝ) :=
        ⟨le_min hb (Nat.cast_nonneg _), min_le_right _ _⟩
      exact ((lipschitzOnWith_iff_dist_le_mul.mp hlip_Icc) _ ha' _ hb').trans
        (mul_le_mul_of_nonneg_left (dist_min_le_dist a b (R m : ℝ)) M.coe_nonneg)
    · rw [lipschitzOnWith_iff_dist_le_mul]; intro a _ b _
      simp only [dist_self]; positivity
  obtain ⟨φ, γ_lim, hφ_mono, _, hγ_lip, hγ_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK.cthickening hγtilde_mem hγtilde_lip
  have hR_φ : Tendsto (fun i ↦ R (φ i)) atTop atTop := hR_top.comp hφ_mono.tendsto_atTop
  have hsol_T : ∀ T > (0 : ℝ), IsDiffInclusionSolOn H T γ_lim := fun T hT ↦ by
    have hev_R : ∀ᶠ i in atTop, T + 2 ≤ (R (φ i) : ℝ) ∧ Good (φ i) (R (φ i)) :=
      ((tendsto_natCast_atTop_atTop.comp hR_φ).eventually_ge_atTop (T + 2)).and
        (hφ_mono.tendsto_atTop.eventually hR_good)
    let ε_step : ℕ → ℝ := fun i ↦ 1 / ((R (φ i) : ℝ) + 1)
    let δ_eff : ℕ → ℝ := fun i ↦ 2 / ((R (φ i) : ℝ) + 1)
    have hε_lim : Tendsto ε_step atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hR_φ
    have hδ_eff_lim : Tendsto δ_eff atTop (𝓝 0) := by
      have hmul : δ_eff = fun i ↦ 2 * ε_step i := by
        funext i; dsimp only [δ_eff, ε_step]; ring
      rw [hmul]; simpa only [mul_zero] using hε_lim.const_mul 2
    have hunif_Y : TendstoUniformlyOn (fun i ↦ interpolatedPath (ηs (φ i)) (Ys (φ i)))
        γ_lim atTop (Set.Icc 0 T) := by
      refine (hγ_unif T hT.le).congr (hev_R.mono fun i ⟨hRT, hiG⟩ t ht ↦ ?_)
      dsimp only [γtilde]; rw [ite_eq_left hiG, min_eq_left (ht.2.trans (by linarith))]
    refine (isDiffInclusionSolOn_of_perturbed_tendstoUniformlyOn_cthickening hH hK hT
      (fun i j ↦ hηs_pos (φ i) j) (fun i ↦ hηs_div (φ i))
      (hev_R.mono fun i ⟨hRT, hiG⟩ j hj ↦ (hiG.2.2 j (by linarith)).2.1)
      hε_lim hδ_eff_lim hε_lim (fun i j ↦ hYs_step (φ i) j)
      (hev_R.mono fun i ⟨hRT, hiG⟩ j hj ↦ ?_) (hev_R.mono fun i ⟨hRT, hiG⟩ j hj ↦ ?_)
      hunif_Y).1
    · have hW := (hiG.2.2 j (by linarith)).2.2.2.trans (min_le_right _ _)
      refine mem_cthickening_of_exists_dist_le (hzK (k (φ i) + j)) ?_
      rw [dist_eq_norm, show Ys (φ i) j - zs (φ i) j = -Ws (φ i) j by dsimp [Ys]; abel, norm_neg]
      exact hW
    · obtain ⟨y, hy, w, hw, hdw⟩ := hd_pert (k (φ i) + j)
      have hgood := hiG.2.2 j (by linarith)
      have hδj : δ (k (φ i) + j) ≤ 1 / ((R (φ i) : ℝ) + 1) := hgood.1.trans (min_le_right _ _)
      have hWj : ‖Ws (φ i) j‖ ≤ 1 / ((R (φ i) : ℝ) + 1) := hgood.2.2.2.trans (min_le_right _ _)
      have h2eq : (2 : ℝ) / ((R (φ i) : ℝ) + 1) =
          1 / ((R (φ i) : ℝ) + 1) + 1 / ((R (φ i) : ℝ) + 1) := by ring
      have hdist_y : dist y (Ys (φ i) j) ≤ δ_eff i := by
        have hYZ : dist (zs (φ i) j) (Ys (φ i) j) ≤ 1 / ((R (φ i) : ℝ) + 1) := by
          rw [dist_eq_norm, show zs (φ i) j - Ys (φ i) j = Ws (φ i) j by dsimp [Ys]; abel]
          exact hWj
        have htri := dist_triangle y (zs (φ i) j) (Ys (φ i) j)
        change dist y (zs (φ i) j) ≤ δ (k (φ i) + j) at hy
        dsimp only [δ_eff]; rw [h2eq]; linarith
      change dist (ds (φ i) j) w ≤ δ (k (φ i) + j) at hdw
      have hpos_r : 0 ≤ 1 / ((R (φ i) : ℝ) + 1) := by positivity
      exact ⟨y, hdist_y, w, hw,
        hdw.trans (by dsimp only [δ_eff]; rw [h2eq]; linarith [hδj, hpos_r])⟩
  have hshift_unif : ∀ T ≥ (0 : ℝ),
      TendstoUniformlyOn (fun i s ↦ interpolatedPath η z (τ (φ i) + s))
        γ_lim atTop (Set.Icc 0 T) := fun T hT ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hev_R : ∀ᶠ i in atTop, T + 2 ≤ (R (φ i) : ℝ) ∧ Good (φ i) (R (φ i)) :=
      ((tendsto_natCast_atTop_atTop.comp hR_φ).eventually_ge_atTop (T + 2)).and
        (hφ_mono.tendsto_atTop.eventually hR_good)
    have hev_unif : ∀ᶠ i in atTop, ∀ u ∈ Set.Icc 0 (T + 1),
        dist (γ_lim u) (γtilde (φ i) u) < ε / 3 :=
      Metric.tendstoUniformlyOn_iff.mp (hγ_unif (T + 1) (by linarith)) (ε / 3) (by positivity)
    have hRinv_zero : Tendsto (fun i : ℕ ↦ 1 / ((R (φ i) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hR_φ
    have hev_W : ∀ᶠ i in atTop, 1 / ((R (φ i) : ℝ) + 1) < ε / 3 :=
      hRinv_zero.eventually (gt_mem_nhds (by positivity))
    have hev_lip : ∀ᶠ i in atTop, ((M : ℝ) + 1) * (1 / ((R (φ i) : ℝ) + 1)) < ε / 3 :=
      (hRinv_zero.const_mul ((M : ℝ) + 1)).eventually
        (gt_mem_nhds (by simpa only [mul_zero] using show (0 : ℝ) < ε / 3 by positivity))
    filter_upwards [hev_R, hev_unif, hev_W, hev_lip] with i ⟨hRT, hiG⟩ hi_unif hi_W hi_lip s hs
    have hr_nn : 0 ≤ τ (φ i) - stepClock η (k (φ i)) :=
      sub_nonneg.mpr (stepClockIndex_spec hη_pos hη_div hiG.1).1
    have hr_le : τ (φ i) - stepClock η (k (φ i)) ≤ min 1 (1 / ((R (φ i) : ℝ) + 1)) := by
      have hspec := stepClockIndex_spec hη_pos hη_div hiG.1
      have hη0 : η (k (φ i)) ≤ 1 / ((R (φ i) : ℝ) + 1) := by
        simpa only [stepClock_zero, Nat.add_zero] using
          (hiG.2.2 0 (by simp only [stepClock_zero]; positivity)).2.1
      have hη1 : η (k (φ i)) ≤ 1 := hiG.2.1
      rw [stepClock_succ] at hspec
      exact le_min (by linarith) (by linarith)
    set r : ℝ := τ (φ i) - stepClock η (k (φ i))
    have hrs_mem : r + s ∈ Set.Icc 0 (T + 1) :=
      ⟨add_nonneg hr_nn hs.1, by linarith [hr_le, min_le_left 1 (1 / ((R (φ i) : ℝ) + 1)), hs.2]⟩
    have hshift_eq : interpolatedPath η z (τ (φ i) + s) =
        interpolatedPath (ηs (φ i)) (zs (φ i)) (r + s) := by
      rw [interpolatedPath_shift_index hη_pos hη_div z (k (φ i)) hrs_mem.1]
      congr 1; dsimp only [r]; ring
    have hsplit : interpolatedPath (ηs (φ i)) (zs (φ i)) (r + s) =
        interpolatedPath (ηs (φ i)) (Ys (φ i)) (r + s) +
          interpolatedPath (ηs (φ i)) (Ws (φ i)) (r + s) := by
      have hzs : zs (φ i) = fun j ↦ Ys (φ i) j + Ws (φ i) j :=
        funext fun j ↦ by dsimp only [Ys]; abel
      rw [hzs, interpolatedPath_add]
    have hW_bound : ‖interpolatedPath (ηs (φ i)) (Ws (φ i)) (r + s)‖ ≤ 1 / ((R (φ i) : ℝ) + 1) := by
      set j := stepClockIndex (ηs (φ i)) (r + s)
      have hcell := mem_Icc_stepClock_stepClockIndex (hηs_pos (φ i)) (hηs_div (φ i)) hrs_mem.1
      have hclk_j : stepClock (ηs (φ i)) j ≤ (R (φ i) : ℝ) + 2 := by
        linarith [hcell.1, hrs_mem.2, hRT]
      have hηj_le : η (k (φ i) + j) ≤ 1 :=
        (hiG.2.2 j hclk_j).2.1.trans (div_le_self zero_le_one (by linarith))
      have hclk_j1 : stepClock (ηs (φ i)) (j + 1) ≤ (R (φ i) : ℝ) + 2 := by
        rw [stepClock_succ]; change stepClock (ηs (φ i)) j + η (k (φ i) + j) ≤ _
        linarith [hcell.1, hrs_mem.2, hRT, hηj_le]
      have hWj := (hiG.2.2 j hclk_j).2.2.2.trans (min_le_right _ _)
      have hWj1 := (hiG.2.2 (j + 1) hclk_j1).2.2.2.trans (min_le_right _ _)
      exact (norm_interpolatedPath_le_max_norm (hηs_pos (φ i)) (Ws (φ i)) hcell).trans
        (max_le hWj hWj1)
    have hY_eq : interpolatedPath (ηs (φ i)) (Ys (φ i)) (r + s) = γtilde (φ i) (r + s) := by
      dsimp only [γtilde]; rw [ite_eq_left hiG, min_eq_left (hrs_mem.2.trans (by linarith))]
    have hdist1 : dist (interpolatedPath (ηs (φ i)) (zs (φ i)) (r + s))
        (interpolatedPath (ηs (φ i)) (Ys (φ i)) (r + s)) < ε / 3 := by
      rw [dist_eq_norm, hsplit, add_sub_cancel_left]
      exact hW_bound.trans_lt hi_W
    have hdist2 : dist (interpolatedPath (ηs (φ i)) (Ys (φ i)) (r + s))
        (γ_lim (r + s)) < ε / 3 := by
      rw [hY_eq, dist_comm]; exact hi_unif (r + s) hrs_mem
    have hdist3 : dist (γ_lim (r + s)) (γ_lim s) < ε / 3 := by
      have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) (r + s) hrs_mem.1 s hs.1
      have hr_dist : dist (r + s) s ≤ 1 / ((R (φ i) : ℝ) + 1) := by
        rw [Real.dist_eq, add_sub_cancel_right, abs_of_nonneg hr_nn]
        exact hr_le.trans (min_le_right _ _)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hr_dist M.coe_nonneg)
      have h3 : (M : ℝ) * (1 / ((R (φ i) : ℝ) + 1)) ≤
          ((M : ℝ) + 1) * (1 / ((R (φ i) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [dist_comm, hshift_eq]
    linarith [dist_triangle (interpolatedPath (ηs (φ i)) (zs (φ i)) (r + s))
      (interpolatedPath (ηs (φ i)) (Ys (φ i)) (r + s)) (γ_lim s),
      dist_triangle (interpolatedPath (ηs (φ i)) (Ys (φ i)) (r + s)) (γ_lim (r + s)) (γ_lim s)]
  refine ⟨φ, γ_lim, hφ_mono, ⟨hγ_lip.continuousOn, hsol_T⟩, fun s hs ↦ ?_, hshift_unif⟩
  refine mem_aptOmegaLimit_iff.mpr ⟨fun i ↦ τ (φ i) + s,
    (hτ.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds,
    (hshift_unif s hs).tendsto_at ⟨hs, le_rfl⟩⟩

/-- **Short-horizon shadowing in `aptOmegaLimit`**: for every `T > 0` and `η_tol > 0`, eventually
every forward segment `s ↦ interpolatedPath η z (t + s)` (`s ∈ [0, T]`) stays within `η_tol` of
some exact differential inclusion solution remaining in `aptOmegaLimit (interpolatedPath η z)`. -/
theorem exists_time_approx_isDiffInclusionSolOn_aptOmegaLimit
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ : IsKushnerClarkNoise η ζ) {T η_tol : ℝ} (hT : 0 < T) (hη_tol : 0 < η_tol) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∃ γ_sol : ℝ → E, IsDiffInclusionSolOn H T γ_sol ∧
      (∀ s ∈ Set.Icc 0 T,
        γ_sol s ∈ ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)) ∧
      ∀ s ∈ Set.Icc 0 T,
        dist (ProbabilityTheory.interpolatedPath η z (t + s)) (γ_sol s) < η_tol := by
  by_contra h; push Not at h
  choose τ hτ_ge hτ_bad using fun n : ℕ ↦ h (n : ℝ)
  have hτ_top : Tendsto τ atTop atTop := tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop
  obtain ⟨φ, γ_lim, _, hsol, hmemL, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_shift_of_perturbed hH hK hη_pos hη_div hη_zero hstep hzK
      hd_pert hδ_zero hζ hτ_top
  obtain ⟨m, hm⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hunif T hT.le) η_tol hη_tol)
  obtain ⟨s, hs, hge⟩ := hτ_bad (φ m) γ_lim (hsol.2 T hT) (fun u hu ↦ hmemL u hu.1)
  have hlt := hm m le_rfl s hs; rw [dist_comm] at hlt
  linarith

/-- **Internal chain transitivity of `aptOmegaLimit`** for perturbed discrete differential
inclusions with Kushner–Clark noise. -/
theorem aptOmegaLimit_isDiffInclusionICT_of_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ : IsKushnerClarkNoise η ζ) :
    IsDiffInclusionICT H
      (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)) := by
  obtain ⟨hne, _, hcomp⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_perturbed hH hK hη_pos hη_div hη_zero hstep hzK hd_pert
      hδ_zero hζ
  refine ⟨hne, hcomp, fun ε hε T hT z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := exists_time_approx_isDiffInclusionSolOn_aptOmegaLimit hH hK hη_pos hη_div
    hη_zero hstep hzK hd_pert hδ_zero hζ (T := 4 * T) (by positivity) (half_pos hε)
  obtain ⟨σ, hσ_top, hσ_lim⟩ := mem_aptOmegaLimit_iff.mp hz₁
  obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hz₂
  obtain ⟨n₁, hn₁⟩ := ((hσ_top.eventually_ge_atTop (max t₀ 0)).and
    (hσ_lim.eventually (Metric.ball_mem_nhds z₁ (half_pos hε)))).exists
  let s_start : ℝ := σ n₁
  have hs_t0 : t₀ ≤ s_start := (le_max_left _ _).trans hn₁.1
  obtain ⟨n₂, hn₂⟩ := ((hτ_top.eventually_ge_atTop (s_start + 2 * T)).and
    (hτ_lim.eventually (Metric.ball_mem_nhds z₂ (half_pos hε)))).exists
  let s_end : ℝ := τ n₂
  have hdiff_ge : 2 * T ≤ s_end - s_start := by linarith [hn₂.1]
  let m : ℕ := Nat.floor ((s_end - s_start) / (2 * T))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast (one_le_div (by positivity)).mpr hdiff_ge)
  let k : ℕ := m - 1
  have hm_eq : m = k + 1 := (Nat.sub_add_cancel hm_ge1).symm
  let hstep_t : ℝ := (s_end - s_start) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hh_ge_2T : 2 * T ≤ hstep_t := by
    have hm_le : (m : ℝ) ≤ (s_end - s_start) / (2 * T) :=
      Nat.floor_le (div_nonneg (by linarith) (by positivity))
    rw [le_div_iff₀ hm_pos]
    calc 2 * T * (m : ℝ) ≤ 2 * T * ((s_end - s_start) / (2 * T)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = s_end - s_start := mul_div_cancel₀ _ (by positivity)
  have hh_le_4T : hstep_t ≤ 4 * T := by
    have hlt_m1 : (s_end - s_start) / (2 * T) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1_le_2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge1]
    have hlt_2m : (s_end - s_start) / (2 * T) < 2 * (m : ℝ) := hlt_m1.trans_le hm1_le_2m
    rw [div_le_iff₀ hm_pos]
    have hmul : s_end - s_start < 2 * (m : ℝ) * (2 * T) := (div_lt_iff₀ (by positivity)).mp hlt_2m
    linarith
  have hseg : ∀ i : Fin (k + 1), ∃ γ_i : ℝ → E, IsDiffInclusionSolOn H hstep_t γ_i ∧
      (∀ s ∈ Set.Icc 0 hstep_t,
        γ_i s ∈ ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)) ∧
      ∀ s ∈ Set.Icc 0 hstep_t,
        dist (interpolatedPath η z ((s_start + (i : ℝ) * hstep_t) + s))
          (γ_i s) < ε / 2 := fun i ↦ by
    have hui : t₀ ≤ s_start + (i : ℝ) * hstep_t := by
      have : 0 ≤ (i : ℝ) * hstep_t := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    obtain ⟨γ_i, hsol_i, hmem_i, hdist_i⟩ := ht₀ (s_start + (i : ℝ) * hstep_t) hui
    exact ⟨γ_i, hsol_i.mono (by linarith) hh_le_4T,
      fun s hs ↦ hmem_i s ⟨hs.1, hs.2.trans hh_le_4T⟩,
      fun s hs ↦ hdist_i s ⟨hs.1, hs.2.trans hh_le_4T⟩⟩
  choose γ_seg hsol_seg hmem_seg hdist_seg using hseg
  refine ⟨k, γ_seg, fun _ ↦ hstep_t, fun _ ↦ by linarith, hsol_seg, hmem_seg, ?_, ?_, fun i ↦ ?_⟩
  · have h1 := hdist_seg 0 0 ⟨le_rfl, by linarith⟩
    have h2 : dist (interpolatedPath η z s_start) z₁ < ε / 2 := Metric.mem_ball.mp hn₁.2
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at h1
    rw [dist_comm] at h1
    linarith [dist_triangle (γ_seg 0 0) (interpolatedPath η z s_start) z₁]
  · have h1 := hdist_seg (Fin.last k) hstep_t ⟨by linarith, le_rfl⟩
    have harg : s_start + ((Fin.last k : Fin (k + 1)) : ℝ) * hstep_t + hstep_t = s_end := by
      rw [Fin.val_last]
      calc s_start + (k : ℝ) * hstep_t + hstep_t = s_start + ((k + 1 : ℕ) : ℝ) * hstep_t := by
            push_cast; ring
        _ = s_start + (m : ℝ) * hstep_t := by rw [← hm_eq]
        _ = s_end := by dsimp only [hstep_t]; rw [mul_div_cancel₀ _ hm_pos.ne', add_sub_cancel]
    rw [harg, dist_comm] at h1
    have h2 : dist (interpolatedPath η z s_end) z₂ < ε / 2 := Metric.mem_ball.mp hn₂.2
    linarith [dist_triangle (γ_seg (Fin.last k) hstep_t) (interpolatedPath η z s_end) z₂]
  · have h1 := hdist_seg i.castSucc hstep_t ⟨by linarith, le_rfl⟩
    have h2 := hdist_seg i.succ 0 ⟨le_rfl, by linarith⟩
    have harg : s_start + (i.castSucc : ℝ) * hstep_t + hstep_t =
        s_start + (i.succ : ℝ) * hstep_t + 0 := by
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    rw [harg, dist_comm] at h1
    linarith [dist_triangle (γ_seg i.castSucc hstep_t)
      (interpolatedPath η z (s_start + (i.succ : ℝ) * hstep_t + 0)) (γ_seg i.succ 0)]

end PerturbedKushnerClark

end ODE
