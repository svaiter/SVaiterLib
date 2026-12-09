import SVaiterLib.Conservative.Dynamics
import SVaiterLib.Conservative.Circulation
import SVaiterLib.Conservative.KushnerClarkLog
import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.LyapunovConvergence
import SVaiterLib.Conservative.Tame.MorseSard

/-!
# Convergence of mini-batch SGD with conservative oracles

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4, §6.1: Theorem 10 (t:sgd).

## Model (`IsMiniBatchSGD`)

`J w = (1/n) ∑ᵢ fᵢ w` (equation (Jmodel)), `Dᵢ` conservative for `fᵢ`,
`D_J w = (1/n) conv (∑ᵢ Dᵢ w)`, `crit_J = {w | 0 ∈ D_J w}`. On a probability space with
filtration `ℱ`: batches `B k` nonempty, `ℱ (k+1)`-measurable with
`E[1_{i ∈ B k}/|B k| | ℱ k] = 1/n`; oracle values `v i k ∈ Dᵢ (w k)`, `ℱ k`-measurable; `w 0`
`ℱ 0`-measurable; `w (k+1) = w k - α k (1/|B k|) ∑_{i ∈ B k} v i k` (eq:miniBatch).
`condExp_batchWeight_eq_of_indep` and `integral_batchWeight_of_perm_invariant` show that a batch
independent of the past with an exchangeable law (e.g. uniform over the subsets of a fixed size)
satisfies the conditional-mean hypothesis.

## Main results

* `ae_isKushnerClarkNoise_sgdNoise`: the noise `ζ_k = E[d_k | ℱ_k] - d_k` is almost surely
  Kushner–Clark on `{sup ‖w k‖ < ∞}` when `α k log k → 0` (Benaïm (1999), Prop. 4.4, proved in
  `Conservative/KushnerClarkLog`; truncation to `{‖w k‖ ≤ R}` and a countable union over `R`).
* `accPts_of_perturbed`: deterministic part (Benaïm–Hofbauer–Sorin).
* `sgd_converges`: **Theorem 10**, abstract form (critical values with empty interior).
* `sgd_converges_definable`: **Theorem 10**, definable form, through Theorem 6
  (`finite_criticalValues`), `isDefinableFunIn_meanLoss`, `isDefinableSetValued_meanField`.

## Statement observations

* The step sizes must also satisfy `∑ α k = ∞` (observation O2): with summable positive steps
  (e.g. `α k = 2⁻ᵏ`, which is `o(1/log k)`) and `n = 1`, `f₁ w = ⟪a, w⟫`, `a ≠ 0`, the iterates
  `w k = w 0 - (∑_{j<k} α j) a` converge to a point while `crit_J = ∅`.
* `α k = o(1/log k)` is used as such (it does not imply `∑ α k² < ∞`, e.g. `α k = 1/√k`).
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped RealInnerProductSpace Pointwise

namespace SVaiterLib.Conservative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-! ### The model -/

/-- The weight `1_{i ∈ s} / |s|` of index `i` in the mini-batch average over `s`. -/
noncomputable def batchWeight (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ s then 1 / (s.card : ℝ) else 0

/-- The mini-batch average as a weighted sum over all indices. -/
theorem batchAverage_eq (s : Finset (Fin n)) (v : Fin n → E) :
    (1 / (s.card : ℝ)) • ∑ i ∈ s, v i = ∑ i, batchWeight s i • v i := by
  simp [batchWeight, ite_smul, Finset.sum_ite_mem, Finset.smul_sum]

theorem batchWeight_nonneg (s : Finset (Fin n)) (i : Fin n) : 0 ≤ batchWeight s i := by
  unfold batchWeight; split_ifs <;> positivity

theorem batchWeight_le_one (s : Finset (Fin n)) (i : Fin n) : batchWeight s i ≤ 1 := by
  unfold batchWeight
  split_ifs with h
  · rw [div_le_one_iff]
    rcases (s.card.eq_zero_or_pos) with h0 | h0
    · simp [Finset.card_eq_zero.1 h0] at h
    · left; exact ⟨by exact_mod_cast h0, by exact_mod_cast h0⟩
  · exact zero_le_one

/-- The empirical loss `J w = (1/n) ∑ᵢ fᵢ w` of Theorem 10 (equation (Jmodel)). -/
noncomputable def meanLoss (f : Fin n → E → ℝ) (w : E) : ℝ := (1 / n : ℝ) * ∑ i, f i w

/-- The field `D_J w = (1/n) conv (∑ᵢ Dᵢ w)` of Theorem 10. -/
noncomputable def meanField (D : Fin n → E → Set E) (w : E) : Set E :=
  (1 / n : ℝ) • convexHull ℝ (∑ i, D i w)

/-- `crit_J = {w | 0 ∈ D_J w}`. -/
def meanCrit (D : Fin n → E → Set E) : Set E := {w | (0 : E) ∈ meanField D w}

/-- **The mini-batch SGD model of §6.1** (eq:miniBatch) of arXiv:1909.10300v4, made explicit.

On a probability space with filtration `ℱ`:
* `B k : Ω → Finset (Fin n)` is the `k`-th mini-batch: nonempty, `ℱ (k + 1)`-measurable, and
  "uniformly random" in the only sense used by the proof: `E[1_{i ∈ B k} / |B k| | ℱ k] = 1/n`
  for every `i` (`batch_uniform`; see `condExp_batchWeight_eq_of_indep`);
* `v i k : Ω → E` is the oracle output for `f i` at the current iterate: `ℱ k`-measurable (the
  oracle does not look at the batch, e.g. backpropagation at `w k`) and `v i k ∈ D i (w k)`;
* `w 0` is `ℱ 0`-measurable and `w (k + 1) = w k - α k • (1/|B k|) ∑_{i ∈ B k} v i k`. -/
structure IsMiniBatchSGD {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (D : Fin n → E → Set E) (α : ℕ → ℝ) (B : ℕ → Ω → Finset (Fin n))
    (v : Fin n → ℕ → Ω → E) (w : ℕ → Ω → E) : Prop where
  batch_nonempty : ∀ k ω, (B k ω).Nonempty
  batch_measurable : ∀ k, Measurable[ℱ (k + 1)] (B k)
  batch_uniform : ∀ k i, μ[fun ω ↦ batchWeight (B k ω) i | ℱ k] =ᵐ[μ] fun _ ↦ (1 / n : ℝ)
  oracle_measurable : ∀ i k, StronglyMeasurable[ℱ k] (v i k)
  oracle_mem : ∀ i k ω, v i k ω ∈ D i (w k ω)
  init_measurable : StronglyMeasurable[ℱ 0] (w 0)
  step : ∀ k ω, w (k + 1) ω = w k ω - α k • ((1 / ((B k ω).card : ℝ)) • ∑ i ∈ B k ω, v i k ω)

/-! ### The noise sequence -/

section Noise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {D : Fin n → E → Set E} {α : ℕ → ℝ} {B : ℕ → Ω → Finset (Fin n)} {v : Fin n → ℕ → Ω → E}
  {w : ℕ → Ω → E}

/-- The mean oracle direction `E[d_k | ℱ_k] = (1/n) ∑ᵢ v i k`. -/
noncomputable def meanDir (v : Fin n → ℕ → Ω → E) (k : ℕ) (ω : Ω) : E :=
  (1 / n : ℝ) • ∑ i, v i k ω

/-- The noise `ζ_k = E[d_k | ℱ_k] - d_k = ∑ᵢ (1/n - 1_{i ∈ B_k}/|B_k|) v i k`. -/
noncomputable def sgdNoise (B : ℕ → Ω → Finset (Fin n)) (v : Fin n → ℕ → Ω → E) (k : ℕ)
    (ω : Ω) : E :=
  ∑ i, ((1 / n : ℝ) - batchWeight (B k ω) i) • v i k ω

theorem step_eq_noise (h : IsMiniBatchSGD μ ℱ D α B v w) (k : ℕ) (ω : Ω) :
    w (k + 1) ω = w k ω + α k • (-meanDir v k ω + sgdNoise B v k ω) := by
  rw [h.step, batchAverage_eq, meanDir, sgdNoise]
  have : ∑ i, ((1 / n : ℝ) - batchWeight (B k ω) i) • v i k ω =
      (1 / n : ℝ) • ∑ i, v i k ω - ∑ i, batchWeight (B k ω) i • v i k ω := by
    simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [this, show ∀ a b : E, -a + (a - b) = -b from fun a b ↦ by abel, smul_neg,
    sub_eq_add_neg]

theorem stronglyMeasurable_batchWeight (h : IsMiniBatchSGD μ ℱ D α B v w) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ (k + 1)] fun ω ↦ batchWeight (B k ω) i :=
  ((measurable_of_finite fun s ↦ batchWeight s i).comp (h.batch_measurable k)).stronglyMeasurable

theorem stronglyMeasurable_iterate (h : IsMiniBatchSGD μ ℱ D α B v w) (k : ℕ) :
    StronglyMeasurable[ℱ k] (w k) := by
  induction k with
  | zero => exact h.init_measurable
  | succ k ih =>
    have hw : w (k + 1) = fun ω ↦ w k ω - α k • ∑ i, batchWeight (B k ω) i • v i k ω := by
      ext ω; rw [h.step, batchAverage_eq]
    rw [hw]
    refine (ih.mono (ℱ.mono k.le_succ)).sub (StronglyMeasurable.const_smul ?_ _)
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (stronglyMeasurable_batchWeight h k i).smul
        ((h.oracle_measurable i k).mono (ℱ.mono k.le_succ))

end Noise

/-! ### Truncated noise: a bounded martingale difference -/

section Truncation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {D : Fin n → E → Set E} {α : ℕ → ℝ} {B : ℕ → Ω → Finset (Fin n)}
  {v : Fin n → ℕ → Ω → E} {w : ℕ → Ω → E}

/-- The noise truncated to the event `‖w k‖ ≤ R` (an `ℱ k`-measurable event). -/
noncomputable def truncNoise (B : ℕ → Ω → Finset (Fin n)) (v : Fin n → ℕ → Ω → E)
    (w : ℕ → Ω → E) (R : ℝ) (k : ℕ) (ω : Ω) : E :=
  if ‖w k ω‖ ≤ R then sgdNoise B v k ω else 0

omit [IsProbabilityMeasure μ] in
theorem measurableSet_norm_le_iterate (h : IsMiniBatchSGD μ ℱ D α B v w) (R : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] {ω | ‖w k ω‖ ≤ R} :=
  measurableSet_le (stronglyMeasurable_iterate h k).norm.measurable measurable_const

theorem integrable_batchWeight (h : IsMiniBatchSGD μ ℱ D α B v w) (k : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ batchWeight (B k ω) i) μ :=
  Integrable.of_bound ((stronglyMeasurable_batchWeight h k i).mono (ℱ.le _)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (batchWeight_nonneg _ _)]; exact batchWeight_le_one _ _)

theorem condExp_one_div_sub_batchWeight (h : IsMiniBatchSGD μ ℱ D α B v w) (k : ℕ)
    (i : Fin n) : μ[fun ω ↦ (1 / n : ℝ) - batchWeight (B k ω) i | ℱ k] =ᵐ[μ] 0 := by
  have h1 := condExp_sub (integrable_const (1 / n : ℝ)) (integrable_batchWeight h k i) (ℱ k)
  rw [condExp_const (ℱ.le k)] at h1
  filter_upwards [h1, h.batch_uniform k i] with ω h1ω h2ω
  have : (fun ω ↦ (1 / n : ℝ) - batchWeight (B k ω) i) =
      (fun _ ↦ (1 / n : ℝ)) - fun ω ↦ batchWeight (B k ω) i := rfl
  rw [this, h1ω, Pi.sub_apply, h2ω, sub_self, Pi.zero_apply]

theorem abs_one_div_sub_batchWeight_le (s : Finset (Fin n)) (i : Fin n) :
    |(1 / n : ℝ) - batchWeight s i| ≤ 2 := by
  have h1 : (0 : ℝ) ≤ 1 / n := by positivity
  have h2 : (1 / n : ℝ) ≤ 1 := by
    rcases n.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [div_le_one (by exact_mod_cast h0)]; exact_mod_cast h0
  have := batchWeight_nonneg s i
  have := batchWeight_le_one s i
  rw [abs_le]; constructor <;> linarith

omit [IsProbabilityMeasure μ] in
theorem truncNoise_bound (h : IsMiniBatchSGD μ ℱ D α B v w) {M : Fin n → ℝ}
    {R : ℝ} (hM : ∀ i, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ D i x, ‖y‖ ≤ M i) (k : ℕ)
    (ω : Ω) : ‖truncNoise B v w R k ω‖ ≤ ∑ i, 2 * |M i| := by
  unfold truncNoise
  split_ifs with hR
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hv := hM i (w k ω) (by simpa using hR) _ (h.oracle_mem i k ω)
    exact mul_le_mul (abs_one_div_sub_batchWeight_le _ _) (hv.trans (le_abs_self _))
      (norm_nonneg _) zero_le_two
  · simp only [norm_zero]
    exact Finset.sum_nonneg fun i _ ↦ by positivity

omit [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_truncNoise (h : IsMiniBatchSGD μ ℱ D α B v w) (R : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (truncNoise B v w R k) := by
  refine StronglyMeasurable.ite (ℱ.mono k.le_succ _ (measurableSet_norm_le_iterate h R k)) ?_
    stronglyMeasurable_const
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (stronglyMeasurable_const.sub (stronglyMeasurable_batchWeight h k i)).smul
      ((h.oracle_measurable i k).mono (ℱ.mono k.le_succ))

theorem condExp_inner_truncNoise (h : IsMiniBatchSGD μ ℱ D α B v w) {M : Fin n → ℝ}
    {R : ℝ} (hM : ∀ i, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ D i x, ‖y‖ ≤ M i) (k : ℕ)
    (u : E) : μ[fun ω ↦ ⟪u, truncNoise B v w R k ω⟫ | ℱ k] =ᵐ[μ] 0 := by
  set g : Fin n → Ω → ℝ := fun i ω ↦ if ‖w k ω‖ ≤ R then ⟪u, v i k ω⟫ else 0 with hg_def
  set c : Fin n → Ω → ℝ := fun i ω ↦ (1 / n : ℝ) - batchWeight (B k ω) i with hc_def
  have hg_meas : ∀ i, StronglyMeasurable[ℱ k] (g i) := fun i ↦
    StronglyMeasurable.ite (measurableSet_norm_le_iterate h R k)
      (stronglyMeasurable_const.inner (h.oracle_measurable i k)) stronglyMeasurable_const
  have hg_bdd : ∀ i ω, ‖g i ω‖ ≤ ‖u‖ * |M i| := fun i ω ↦ by
    simp only [hg_def]
    split_ifs with hR
    · rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (hM i (w k ω) (by simpa using hR) _ (h.oracle_mem i k ω)).trans (le_abs_self _)
    · simp; positivity
  have hc_int : ∀ i, Integrable (c i) μ := fun i ↦
    (integrable_const _).sub (integrable_batchWeight h k i)
  have hprod_int : ∀ i ∈ Finset.univ, Integrable (g i * c i) μ := fun i _ ↦
    (hc_int i).bdd_mul ((hg_meas i).mono (ℱ.le k)).aestronglyMeasurable
      (Eventually.of_forall (hg_bdd i))
  have heq : (fun ω ↦ ⟪u, truncNoise B v w R k ω⟫) = ∑ i, g i * c i := by
    ext ω
    simp only [truncNoise, Finset.sum_apply, Pi.mul_apply, hg_def, hc_def]
    split_ifs
    · simp [sgdNoise, inner_sum, inner_smul_right, mul_comm]
    · simp
  rw [heq]
  refine (condExp_finsetSum hprod_int (ℱ k)).trans ?_
  have hterm : ∀ i, μ[g i * c i | ℱ k] =ᵐ[μ] 0 := fun i ↦ by
    refine (condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) (hg_meas i) (hc_int i) _
      (Eventually.of_forall (hg_bdd i))).trans ?_
    filter_upwards [condExp_one_div_sub_batchWeight h k i] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
    rw [show c i = fun ω ↦ (1 / n : ℝ) - batchWeight (B k ω) i from rfl, hω, mul_zero]
  filter_upwards [ae_all_iff.2 hterm] with ω hω
  simp [Finset.sum_apply, hω]

/-- **The noise is Kushner–Clark almost surely on `{sup_k ‖w k‖ < ∞}`** when `α k log k → 0`
(Benaïm (1999), Proposition 4.4, applied to the truncated noises and a countable union over the
radius). -/
theorem ae_isKushnerClarkNoise_sgdNoise [FiniteDimensional ℝ E] (h : IsMiniBatchSGD μ ℱ D α B v w)
    (hD : ∀ i, LocallyBounded (D i)) (hα_pos : ∀ k, 0 < α k)
    (hα_log : Tendsto (fun k : ℕ ↦ α k * Real.log k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, (∃ R, ∀ k, ‖w k ω‖ ≤ R) → IsKushnerClarkNoise α fun k ↦ sgdNoise B v k ω := by
  have hR : ∀ R : ℕ, ∀ᵐ ω ∂μ, IsKushnerClarkNoise α fun k ↦ truncNoise B v w R k ω := by
    intro R
    have hM := fun i ↦ (hD i).exists_norm_le_of_isCompact
      (isCompact_closedBall (0 : E) (R : ℝ))
    choose M hM using hM
    exact ae_isKushnerClarkNoise_of_norm_le_of_log (stronglyMeasurable_truncNoise h R)
      (truncNoise_bound h hM) (condExp_inner_truncNoise h hM) hα_pos hα_log
  filter_upwards [ae_all_iff.2 hR] with ω hω hbdd
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have : (fun k ↦ truncNoise B v w N k ω) = fun k ↦ sgdNoise B v k ω := by
    ext k; simp [truncNoise, (hR k).trans hN]
  rw [← this]; exact hω N

end Truncation

/-! ### Deterministic part and Theorem 10 -/

section Main

variable [FiniteDimensional ℝ E]

/-- The set of accumulation points of a sequence. -/
def accPts (u : ℕ → E) : Set E := {x | MapClusterPt x atTop u}

/-- Deterministic core of Theorem 10: a bounded perturbed Euler scheme for `ẇ ∈ -D_J(w)` with
Kushner–Clark noise has a nonempty set of accumulation points, contained in `crit_J`, on which `J`
is constant (Benaïm–Hofbauer–Sorin, through `ODE.tendsto_infDist_and_value_of_perturbed_lyapunov`). -/
theorem accPts_of_perturbed {D : Fin n → E → Set E} {f : Fin n → E → ℝ}
    (hD : ∀ i, IsConservativeFieldFor (D i) (f i))
    (hcrit : interior (meanLoss f '' meanCrit D) = ∅) {α : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k)
    (hα_div : ¬ Summable α) (hα_zero : Tendsto α atTop (𝓝 0)) {z d ζ : ℕ → E}
    (hstep : ∀ k, z (k + 1) = z k + α k • (-d k + ζ k)) (hd : ∀ k, d k ∈ meanField D (z k))
    {R : ℝ} (hzR : ∀ k, ‖z k‖ ≤ R) (hζ : IsKushnerClarkNoise α ζ) :
    (accPts z).Nonempty ∧ accPts z ⊆ meanCrit D ∧ ∃ c, ∀ x ∈ accPts z, meanLoss f x = c := by
  set K := Metric.closedBall (0 : E) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hzK : ∀ k, z k ∈ K := fun k ↦ by simpa [K] using hzR k
  have hH := isMarchaudMap_mean hD
  have hΨ := isDiffInclusionLyapunovOn_mean hD
  have hd' : ∀ k, d k ∈ ODE.setValuedEnlargement (meanField D) ((fun _ ↦ (0 : ℝ)) k) (z k) :=
    fun k ↦ ⟨z k, by simp, d k, hd k, by simp⟩
  have hSard : interior (meanLoss f '' (meanCrit D ∩ K)) = ∅ :=
    subset_empty_iff.1 (hcrit ▸ interior_mono (image_mono inter_subset_left))
  obtain ⟨hdist, c, hc⟩ := ODE.tendsto_infDist_and_value_of_perturbed_lyapunov hH hK
    (subset_univ _) hΨ hSard hα_pos hα_div hα_zero hstep hzK hd' tendsto_const_nhds hζ
  -- `crit_J` is nonempty: it contains the limit set of the interpolated process
  obtain ⟨hLne, hLK, -⟩ := ODE.aptOmegaLimit_nonempty_and_subset_of_perturbed hH hK hα_pos hα_div
    hα_zero hstep hzK hd' tendsto_const_nhds hζ
  have hICT := ODE.aptOmegaLimit_isDiffInclusionICT_of_perturbed hH hK hα_pos hα_div hα_zero
    hstep hzK hd' tendsto_const_nhds hζ
  obtain ⟨-, hLA⟩ := hICT.const_and_subset_of_lyapunov hH (hLK.trans (subset_univ _)) hΨ
    (subset_empty_iff.1 (hSard ▸ interior_mono (image_mono (inter_subset_inter_right _ hLK))))
  have hAne : (meanCrit D).Nonempty := hLne.mono hLA
  have hAclosed : IsClosed (meanCrit D) := hΨ.1
  have hJcont : Continuous (meanLoss f) :=
    (isConservativeFieldFor_mean hD).locallyLipschitz.continuous
  have hacc : ∀ x ∈ accPts z, ∀ {g : E → ℝ} {y : ℝ}, Continuous g →
      Tendsto (g ∘ z) atTop (𝓝 y) → g x = y := fun x hx g y hg hgy ↦
    eq_of_nhds_neBot (ClusterPt.mono (hx.continuousAt_comp hg.continuousAt) hgy)
  refine ⟨?_, fun x hx ↦ ?_, c, fun x hx ↦ hacc x hx hJcont hc⟩
  · obtain ⟨x, -, hx⟩ := hK.exists_clusterPt (f := map z atTop)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hzK)))
    exact ⟨x, hx⟩
  · have h0 : Metric.infDist x (meanCrit D) = 0 :=
      hacc x hx (Metric.continuous_infDist_pt _) hdist
    exact (hAclosed.mem_iff_infDist_zero hAne).2 h0

/-- **Theorem 10** (t:sgd) of arXiv:1909.10300v4, abstract form (convergence of mini-batch SGD
with conservative oracles). Let `D i` be conservative fields for `f i`, `J = (1/n) ∑ᵢ fᵢ`,
`D_J = (1/n) conv (∑ᵢ Dᵢ)`, `crit_J = {0 ∈ D_J}`, and assume the critical values `J(crit_J)` have
empty interior. Let `(w k)` be generated by the mini-batch SGD model `IsMiniBatchSGD`, with
positive steps, `∑ α k = ∞` (missing in the paper, see O2) and `α k = o(1 / log k)`. Then almost
surely on the event `{sup_k ‖w k‖ < ∞}`, the set of accumulation points of `(w k)` is nonempty,
contained in `crit_J`, and `J` is constant on it. -/
theorem sgd_converges {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {D : Fin n → E → Set E} {f : Fin n → E → ℝ}
    (hD : ∀ i, IsConservativeFieldFor (D i) (f i))
    (hcrit : interior (meanLoss f '' meanCrit D) = ∅) {α : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k)
    (hα_div : ¬ Summable α) (hα_log : Tendsto (fun k : ℕ ↦ α k * Real.log k) atTop (𝓝 0))
    {B : ℕ → Ω → Finset (Fin n)} {v : Fin n → ℕ → Ω → E} {w : ℕ → Ω → E}
    (h : IsMiniBatchSGD μ ℱ D α B v w) :
    ∀ᵐ ω ∂μ, (∃ R, ∀ k, ‖w k ω‖ ≤ R) →
      (accPts fun k ↦ w k ω).Nonempty ∧ (accPts fun k ↦ w k ω) ⊆ meanCrit D ∧
        ∃ c, ∀ x ∈ accPts fun k ↦ w k ω, meanLoss f x = c := by
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ (hα_pos k).le) ?_ hα_log
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hlog : 1 ≤ Real.log k := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [Real.exp_one_lt_d9]
    nlinarith [hα_pos k]
  filter_upwards [ae_isKushnerClarkNoise_sgdNoise h (fun i ↦ (hD i).locallyBounded) hα_pos hα_log]
    with ω hω hbdd
  obtain ⟨R, hR⟩ := hbdd
  refine accPts_of_perturbed hD hcrit hα_pos hα_div hα_zero (d := fun k ↦ meanDir v k ω)
    (fun k ↦ step_eq_noise h k ω) (fun k ↦ ?_) hR (hω ⟨R, hR⟩)
  exact smul_mem_smul_set (subset_convexHull ℝ _
    ((Set.mem_fintype_sum _ _).2 ⟨fun i ↦ v i k ω, fun i ↦ h.oracle_mem i k ω, rfl⟩))

end Main

/-! ### The definable version -/

section Definable

/-- Membership in `D_J x` through Carathéodory: `v ∈ (1/n) conv (∑ᵢ Dᵢ x)` iff `v` is `1/n` times
a convex combination of `dim + 1` points `∑ᵢ y j i` with `y j i ∈ Dᵢ x`. -/
theorem mem_meanField_iff [FiniteDimensional ℝ E] (D : Fin n → E → Set E) (x v : E) :
    v ∈ meanField D x ↔ ∃ (l : Fin (Module.finrank ℝ E + 1) → ℝ)
      (y : Fin (Module.finrank ℝ E + 1) → Fin n → E),
      (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧ (∀ j i, y j i ∈ D i x) ∧
        v = (1 / n : ℝ) • ∑ j, l j • ∑ i, y j i := by
  rw [meanField, Set.mem_smul_set, convexHull_eq_image_aux]
  constructor
  · rintro ⟨_, ⟨⟨l, z⟩, ⟨hl, hz⟩, rfl⟩, rfl⟩
    have hz' : ∀ j, ∃ g : Fin n → E, (∀ i, g i ∈ D i x) ∧ ∑ i, g i = z j := fun j ↦ by
      obtain ⟨g, hg, h⟩ := (Set.mem_fintype_sum _ _).1 (hz j (mem_univ _))
      exact ⟨g, hg, h⟩
    choose y hy hyz using hz'
    refine ⟨l, y, hl.1, hl.2, hy, ?_⟩
    simp only [hyz]
  · rintro ⟨l, y, hl0, hl1, hy, rfl⟩
    refine ⟨_, ⟨⟨l, fun j ↦ ∑ i, y j i⟩, ⟨⟨hl0, hl1⟩, fun j _ ↦
      (Set.mem_fintype_sum _ _).2 ⟨y j, hy j, rfl⟩⟩, rfl⟩, rfl⟩

local notation "𝔼" p => EuclideanSpace ℝ (Fin p)

variable {S : Real.OMinimalStructure} {p : ℕ}

/-- A finite intersection of definable sets is definable. -/
theorem defSet_iInter_aux {α ι : Type} [Fintype ι] {s : ι → Set (α → ℝ)}
    (hs : ∀ i, DefSet S (s i)) : DefSet S (⋂ i, s i) := by
  classical
  have key : ∀ t : Finset ι, DefSet S (⋂ i ∈ t, s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (DefSet.univ (S := S) (α := α))
    | insert a t _ ih =>
      simpa [Finset.set_biInter_insert] using (hs a).inter ih
  simpa using key Finset.univ

/-- `J = (1/n) ∑ᵢ fᵢ` is definable if the `fᵢ` are. -/
theorem isDefinableFunIn_meanLoss {f : Fin n → (𝔼 p) → ℝ}
    (hf : ∀ i, IsDefinableFunIn S (f i)) : IsDefinableFunIn S (meanLoss f) := by
  rw [isDefinableFunIn_iff]
  exact (DefFun.const _).mul (DefFun.sum Finset.univ fun i _ ↦ (hf i).defFun DefMap.id)

/-- `D_J = (1/n) conv (∑ᵢ Dᵢ)` is definable if the `Dᵢ` are (Carathéodory). -/
theorem isDefinableSetValued_meanField {D : Fin n → (𝔼 p) → Set (𝔼 p)}
    (hD : ∀ i, IsDefinableSetValued S (D i)) : IsDefinableSetValued S (meanField D) := by
  set m := Module.finrank ℝ (𝔼 p) + 1
  -- coordinates: `inl (inl c)` = x, `inl (inr c)` = v, `inr (inl j)` = l j,
  -- `inr (inr (j, i, c))` = y j i c
  let X : ((Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin m × Fin n × Fin p) → ℝ) → Fin p → ℝ :=
    fun z c ↦ z (Sum.inl (Sum.inl c))
  let V : ((Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin m × Fin n × Fin p) → ℝ) → Fin p → ℝ :=
    fun z c ↦ z (Sum.inl (Sum.inr c))
  let Lw : ((Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin m × Fin n × Fin p) → ℝ) → Fin m → ℝ :=
    fun z j ↦ z (Sum.inr (Sum.inl j))
  let Yw : ((Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin m × Fin n × Fin p) → ℝ) → Fin m → Fin n → Fin p → ℝ :=
    fun z j i c ↦ z (Sum.inr (Sum.inr (j, i, c)))
  let R : Set ((Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin m × Fin n × Fin p) → ℝ) :=
    (⋂ j, {z | 0 ≤ Lw z j}) ∩ {z | ∑ j, Lw z j = 1} ∩
      (⋂ ji : Fin m × Fin n, {z | WithLp.toLp 2 (Yw z ji.1 ji.2) ∈ D ji.2 (WithLp.toLp 2 (X z))}) ∩
      ⋂ c, {z | V z c = (1 / n : ℝ) * ∑ j, Lw z j * ∑ i, Yw z j i c}
  have hR : DefSet S R := by
    refine ((defSet_iInter_aux fun j ↦ ?_).inter ?_).inter (defSet_iInter_aux fun ji ↦ ?_)
      |>.inter (defSet_iInter_aux fun c ↦ ?_)
    · exact DefSet.le_fun (DefFun.const 0) (DefFun.proj _)
    · exact DefSet.eq_fun (DefFun.sum Finset.univ fun j _ ↦ DefFun.proj _) (DefFun.const 1)
    · exact (hD ji.2).defSet (F := X) (G := fun z ↦ Yw z ji.1 ji.2) (fun c ↦ DefFun.proj _)
        (fun c ↦ DefFun.proj _)
    · exact DefSet.eq_fun (DefFun.proj _) ((DefFun.const _).mul (DefFun.sum Finset.univ
        fun j _ ↦ (DefFun.proj _).mul (DefFun.sum Finset.univ fun i _ ↦ DefFun.proj _)))
  rw [isDefinableSetValued_iff]
  refine (DefSet.exists_ hR).of_eq ?_
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, R, X, V, Lw, Yw, Sum.elim_inl,
    Sum.elim_inr, Prod.forall]
  rw [mem_meanField_iff]
  constructor
  · rintro ⟨u, ⟨⟨hl0, hl1⟩, hy⟩, hv⟩
    refine ⟨fun j ↦ u (Sum.inl j), fun j i ↦ WithLp.toLp 2 fun c ↦ u (Sum.inr (j, i, c)),
      hl0, hl1, fun j i ↦ hy j i, ?_⟩
    ext c
    simp [hv c, Finset.mul_sum]
    rfl
  · rintro ⟨l, y, hl0, hl1, hy, hv⟩
    refine ⟨Sum.elim l fun jic ↦ y jic.1 jic.2.1 jic.2.2, ⟨⟨hl0, hl1⟩, ?_⟩, ?_⟩
    · intro j i
      simpa [Function.comp_def] using hy j i
    · intro c
      have := congrArg (fun v : 𝔼 p ↦ v c) hv
      simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr] at this ⊢
      rw [this]
      simp [Finset.mul_sum, mul_left_comm]
      rfl

/-- **Theorem 10** (t:sgd) of arXiv:1909.10300v4, definable form (the paper's statement): if the
`fᵢ : ℝ^p → ℝ` and their conservative fields `Dᵢ` are definable in an o-minimal structure, then
for the mini-batch SGD model with positive steps, `∑ α k = ∞` (added, see O2) and
`α k = o(1 / log k)`, almost surely on `{sup_k ‖w k‖ < ∞}` the set of accumulation points of
`(w k)` is nonempty, contained in `crit_J`, and `J` is constant on it. The critical values
`J(crit_J)` are finite by the nonsmooth Morse–Sard theorem (Theorem 6). -/
theorem sgd_converges_definable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Fin n → (𝔼 p) → Set (𝔼 p)}
    {f : Fin n → (𝔼 p) → ℝ} (hD : ∀ i, IsConservativeFieldFor (D i) (f i))
    (hDdef : ∀ i, IsDefinableSetValued S (D i)) (hfdef : ∀ i, IsDefinableFunIn S (f i))
    {α : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k) (hα_div : ¬ Summable α)
    (hα_log : Tendsto (fun k : ℕ ↦ α k * Real.log k) atTop (𝓝 0))
    {B : ℕ → Ω → Finset (Fin n)} {v : Fin n → ℕ → Ω → (𝔼 p)} {w : ℕ → Ω → (𝔼 p)}
    (h : IsMiniBatchSGD μ ℱ D α B v w) :
    ∀ᵐ ω ∂μ, (∃ R, ∀ k, ‖w k ω‖ ≤ R) →
      (accPts fun k ↦ w k ω).Nonempty ∧ (accPts fun k ↦ w k ω) ⊆ meanCrit D ∧
        ∃ c, ∀ x ∈ accPts fun k ↦ w k ω, meanLoss f x = c := by
  have hfin : (meanLoss f '' meanCrit D).Finite :=
    finite_criticalValues (isConservativeFieldFor_mean hD) (isDefinableSetValued_meanField hDdef)
      (isDefinableFunIn_meanLoss hfdef)
  exact sgd_converges hD (Measure.interior_eq_empty_of_null (μ := volume) (hfin.measure_zero _)) hα_pos
    hα_div hα_log h

end Definable

/-! ### Sampling schemes satisfying `batch_uniform` -/

section Sampling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sum_batchWeight {s : Finset (Fin n)} (hs : s.Nonempty) : ∑ i, batchWeight s i = 1 := by
  simp only [batchWeight, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

theorem batchWeight_map_perm (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (i : Fin n) :
    batchWeight (s.map σ.toEmbedding) (σ i) = batchWeight s i := by
  simp [batchWeight, Finset.card_map]

/-- An exchangeable random batch (law invariant under the permutations of `Fin n`, e.g. uniform
over the subsets of a fixed size) has `E[1_{i ∈ B} / |B|] = 1/n`. -/
theorem integral_batchWeight_of_perm_invariant {Bk : Ω → Finset (Fin n)} (hB : Measurable Bk)
    (hne : ∀ ω, (Bk ω).Nonempty)
    (hinv : ∀ σ : Equiv.Perm (Fin n), μ.map (fun ω ↦ (Bk ω).map σ.toEmbedding) = μ.map Bk)
    (i : Fin n) : ∫ ω, batchWeight (Bk ω) i ∂μ = 1 / n := by
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) j,
      ∫ ω, batchWeight (Bk ω) (σ j) ∂μ = ∫ ω, batchWeight (Bk ω) j ∂μ := fun σ j ↦ by
    have hmap : Measurable fun ω ↦ (Bk ω).map σ.toEmbedding :=
      (measurable_of_finite fun s : Finset (Fin n) ↦ s.map σ.toEmbedding).comp hB
    have hg : Measurable fun s : Finset (Fin n) ↦ batchWeight s (σ j) := measurable_of_finite _
    calc ∫ ω, batchWeight (Bk ω) (σ j) ∂μ
        = ∫ s, batchWeight s (σ j) ∂(μ.map Bk) :=
          (integral_map hB.aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ s, batchWeight s (σ j) ∂(μ.map fun ω ↦ (Bk ω).map σ.toEmbedding) := by rw [hinv]
      _ = ∫ ω, batchWeight ((Bk ω).map σ.toEmbedding) (σ j) ∂μ :=
          integral_map hmap.aemeasurable hg.aestronglyMeasurable
      _ = ∫ ω, batchWeight (Bk ω) j ∂μ := by simp only [batchWeight_map_perm]
  have hall : ∀ j, ∫ ω, batchWeight (Bk ω) j ∂μ = ∫ ω, batchWeight (Bk ω) i ∂μ := fun j ↦ by
    simpa using hperm (Equiv.swap i j) i
  have hsum : ∑ j, ∫ ω, batchWeight (Bk ω) j ∂μ = 1 := by
    have hint : ∀ j ∈ Finset.univ, Integrable (fun ω ↦ batchWeight (Bk ω) j) μ := fun j _ ↦
      Integrable.of_bound ((measurable_of_finite fun s : Finset (Fin n) ↦ batchWeight s j).comp
        hB).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (batchWeight_nonneg _ _)]; exact batchWeight_le_one _ _)
    rw [← integral_finsetSum _ hint]
    simp [sum_batchWeight (hne _)]
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this.ne'
  field_simp
  linarith

/-- If the batch `B k` is independent of the past `ℱ k` and `E[1_{i ∈ B k} / |B k|] = 1/n` (e.g.
`integral_batchWeight_of_perm_invariant`), the hypothesis `batch_uniform` of `IsMiniBatchSGD`
holds. -/
theorem condExp_batchWeight_eq_of_indep {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Bk : Ω → Finset (Fin n)} (hB : Measurable[mΩ] Bk)
    (hindep : Indep (MeasurableSpace.comap Bk inferInstance) m μ)
    (hmean : ∀ i, ∫ ω, batchWeight (Bk ω) i ∂μ = 1 / n) (i : Fin n) :
    μ[fun ω ↦ batchWeight (Bk ω) i | m] =ᵐ[μ] fun _ ↦ (1 / n : ℝ) := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap Bk inferInstance]
      fun ω ↦ batchWeight (Bk ω) i :=
    ((measurable_of_finite fun s : Finset (Fin n) ↦ batchWeight s i).comp
      (comap_measurable Bk)).stronglyMeasurable
  have := condExp_indep_eq (μ := μ) (m₁ := MeasurableSpace.comap Bk inferInstance) (m₂ := m)
    hB.comap_le hm hsm hindep
  rw [hmean i] at this
  exact this

end Sampling

end SVaiterLib.Conservative
