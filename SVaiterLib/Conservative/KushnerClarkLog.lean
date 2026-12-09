import Mathlib
import SVaiterLib.PaperLib.Probability.StochasticApproximation.Pseudotrajectory

/-!
# Kushner–Clark noise under `α k = o(1 / log k)`

Ingredient of the proof of Theorem 10 (t:sgd) of arXiv:1909.10300v4 (Bolte, Pauwels), which cites
M. Benaïm, *Dynamics of stochastic approximation algorithms*, Séminaire de Probabilités XXXIII
(1999), Proposition 4.4: bounded martingale differences are Kushner–Clark noise almost surely when
the steps satisfy `α k log k → 0` (no Robbins–Monro condition `∑ α k² < ∞`).

## Main results

* `integral_exp_partialSum_le_aux`, `measure_exists_ge_partialSum_le_aux`: Azuma–Hoeffding bound
  and its maximal version (Doob's maximal inequality for the submartingale `exp (t Mₖ)`), proved
  directly from conditional expectations (no standard Borel hypothesis on `Ω`).
* `ae_isKushnerClarkNoise_of_bounded_of_log`: Benaïm's Proposition 4.4 for real bounded
  martingale differences: on the window `{m | t_m ≤ t_n + T}` the variance proxy is at most
  `T · sup_{j ≥ n} α j`, the tail probability is at most `2 n⁻²` eventually, Borel–Cantelli.
* `ae_isKushnerClarkNoise_of_norm_le_of_log`: the same in a finite-dimensional inner product
  space (coordinates in an orthonormal basis, `isKushnerClarkNoise_of_inner`).
-/

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal

namespace SVaiterLib.Conservative

section Hoeffding

/-- Pointwise Hoeffding bound: for `|y| ≤ C`, `exp (s y) ≤ cosh (s C) + (y / C) sinh (s C)`
(convexity of `exp`). -/
theorem exp_mul_le_cosh_add_aux {C y : ℝ} (hC : 0 < C) (hy : |y| ≤ C) (s : ℝ) :
    exp (s * y) ≤ cosh (s * C) + y / C * sinh (s * C) := by
  have hy' := abs_le.1 hy
  set l := (C + y) / (2 * C)
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
  have hl1 : 0 ≤ 1 - l := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h := convexOn_exp.2 (mem_univ (s * C)) (mem_univ (-(s * C))) hl0 hl1 (by ring)
  have hxy : l • (s * C) + (1 - l) • (-(s * C)) = s * y := by
    simp only [smul_eq_mul, l]; field_simp; ring
  rw [hxy] at h
  refine h.trans (le_of_eq ?_)
  simp only [smul_eq_mul, l, cosh_eq, sinh_eq]
  field_simp
  ring

end Hoeffding

section Azuma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {C : ℝ} {j : ℕ}

/-- One step of the Azuma–Hoeffding bound: if `g ≥ 0` is bounded and `ℱ j`-measurable, `|Y j| ≤ C`
and `E[Y j | ℱ j] = 0`, then `∫ g exp (s Y j) ≤ exp (s² C² / 2) ∫ g`. -/
theorem integral_mul_exp_le_aux (hC : 0 < C) (hY_meas : StronglyMeasurable[mΩ] (Y j))
    (hY_bdd : ∀ ω, |Y j ω| ≤ C) (hY_mart : μ[Y j | ℱ j] =ᵐ[μ] 0)
    {g : Ω → ℝ} (hg_meas : StronglyMeasurable[ℱ j] g) (hg_nn : ∀ ω, 0 ≤ g ω) {G : ℝ}
    (hg_bdd : ∀ ω, g ω ≤ G) (s : ℝ) :
    ∫ ω, g ω * exp (s * Y j ω) ∂μ ≤ exp (s ^ 2 * C ^ 2 / 2) * ∫ ω, g ω ∂μ := by
  have hgm : StronglyMeasurable g := hg_meas.mono (ℱ.le j)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable G
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn ω)]; exact hg_bdd ω)
  have hY_int : Integrable (Y j) μ :=
    Integrable.of_bound hY_meas.aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_bdd ω)
  have hgY_int : Integrable (g * Y j) μ :=
    Integrable.of_bound (hgm.mul hY_meas).aestronglyMeasurable (G * C)
      (Eventually.of_forall fun ω ↦ by
        rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hg_nn ω), Real.norm_eq_abs]
        exact mul_le_mul (hg_bdd ω) (hY_bdd ω) (abs_nonneg _) ((hg_nn ω).trans (hg_bdd ω)))
  have hgY : ∫ ω, g ω * Y j ω ∂μ = 0 := by
    have h1 : μ[g * Y j | ℱ j] =ᵐ[μ] g * μ[Y j | ℱ j] :=
      condExp_stronglyMeasurable_mul_of_bound (ℱ.le j) hg_meas hY_int G
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn ω)]; exact hg_bdd ω)
    have h2 : ∫ ω, (g * Y j) ω ∂μ = ∫ ω, μ[g * Y j | ℱ j] ω ∂μ :=
      (integral_condExp (ℱ.le j)).symm
    rw [show (fun ω ↦ g ω * Y j ω) = g * Y j from rfl, h2, integral_congr_ae h1]
    rw [integral_congr_ae (hY_mart.mono fun ω hω ↦ by simp [Pi.mul_apply, hω] :
      g * μ[Y j | ℱ j] =ᵐ[μ] fun _ ↦ (0 : ℝ))]
    simp
  have hexp_int : Integrable (fun ω ↦ g ω * exp (s * Y j ω)) μ :=
    Integrable.of_bound (hgm.mul (continuous_exp.comp_stronglyMeasurable (hY_meas.const_mul s))).aestronglyMeasurable
      (G * exp (|s| * C))
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hg_nn ω), Real.norm_of_nonneg (exp_pos _).le]
        refine mul_le_mul (hg_bdd ω) (exp_le_exp.2 ?_) (exp_pos _).le ((hg_nn ω).trans (hg_bdd ω))
        calc s * Y j ω ≤ |s * Y j ω| := le_abs_self _
          _ = |s| * |Y j ω| := abs_mul _ _
          _ ≤ |s| * C := mul_le_mul_of_nonneg_left (hY_bdd ω) (abs_nonneg _))
  calc ∫ ω, g ω * exp (s * Y j ω) ∂μ
      ≤ ∫ ω, cosh (s * C) * g ω + sinh (s * C) / C * (g ω * Y j ω) ∂μ := by
        refine integral_mono hexp_int
          ((hg_int.const_mul _).add (hgY_int.const_mul _)) fun ω ↦ ?_
        have := mul_le_mul_of_nonneg_left (exp_mul_le_cosh_add_aux hC (hY_bdd ω) s) (hg_nn ω)
        dsimp only
        calc g ω * exp (s * Y j ω) ≤ g ω * (cosh (s * C) + Y j ω / C * sinh (s * C)) := this
          _ = _ := by field_simp
    _ = cosh (s * C) * ∫ ω, g ω ∂μ := by
        have hgY_int' : Integrable (fun ω ↦ g ω * Y j ω) μ := hgY_int
        rw [integral_add (hg_int.const_mul (cosh (s * C))) (hgY_int'.const_mul (sinh (s * C) / C)),
          integral_const_mul,
          integral_const_mul, hgY]
        simp
    _ ≤ exp (s ^ 2 * C ^ 2 / 2) * ∫ ω, g ω ∂μ := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg hg_nn)
        calc cosh (s * C) ≤ exp ((s * C) ^ 2 / 2) := cosh_le_exp_half_sq _
          _ = _ := by ring_nf

/-- The partial sums `∑_{j < k} b j Y j` are adapted. -/
theorem stronglyMeasurable_partialSum_aux (hY_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j))
    (b : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] fun ω ↦ ∑ j ∈ Finset.range k, b j * Y j ω := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
  have : j + 1 ≤ k := Finset.mem_range.1 hj
  exact ((hY_adapt j).mono (ℱ.mono this)).const_mul (b j)

theorem abs_partialSum_le_aux (hY_bdd : ∀ j ω, |Y j ω| ≤ C) (b : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    |∑ j ∈ Finset.range k, b j * Y j ω| ≤ ∑ j ∈ Finset.range k, |b j| * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hY_bdd j ω) (abs_nonneg _)

/-- **Azuma–Hoeffding** moment generating function bound for weighted sums of bounded martingale
differences. -/
theorem integral_exp_partialSum_le_aux (hC : 0 < C)
    (hY_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j)) (hY_bdd : ∀ j ω, |Y j ω| ≤ C)
    (hY_mart : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0) (b : ℕ → ℝ) (t : ℝ) (K : ℕ) :
    ∫ ω, exp (t * ∑ j ∈ Finset.range K, b j * Y j ω) ∂μ ≤
      exp (t ^ 2 * C ^ 2 * (∑ j ∈ Finset.range K, b j ^ 2) / 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hg_meas : StronglyMeasurable[ℱ K] fun ω ↦ exp (t * ∑ j ∈ Finset.range K, b j * Y j ω) :=
      continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_partialSum_aux hY_adapt b K).const_mul t)
    have hbd : ∀ ω, exp (t * ∑ j ∈ Finset.range K, b j * Y j ω) ≤
        exp (|t| * ∑ j ∈ Finset.range K, |b j| * C) := fun ω ↦ by
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_partialSum_le_aux hY_bdd b K ω) (abs_nonneg _)
    have key := integral_mul_exp_le_aux (μ := μ) (ℱ := ℱ) (j := K) hC
      ((hY_adapt K).mono (ℱ.le _)) (hY_bdd K) (hY_mart K) hg_meas (fun _ ↦ (exp_pos _).le) hbd
      (t * b K)
    have heq : ∀ ω, exp (t * ∑ j ∈ Finset.range (K + 1), b j * Y j ω) =
        exp (t * ∑ j ∈ Finset.range K, b j * Y j ω) * exp (t * b K * Y K ω) := fun ω ↦ by
      rw [← exp_add, Finset.sum_range_succ]; ring_nf
    simp_rw [heq]
    refine key.trans ?_
    calc exp ((t * b K) ^ 2 * C ^ 2 / 2) * ∫ ω, exp (t * ∑ j ∈ Finset.range K, b j * Y j ω) ∂μ
        ≤ exp ((t * b K) ^ 2 * C ^ 2 / 2) *
            exp (t ^ 2 * C ^ 2 * (∑ j ∈ Finset.range K, b j ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left ih (exp_pos _).le
      _ = _ := by rw [← exp_add, Finset.sum_range_succ]; ring_nf

/-- `exp (t ∑_{j < k} b j Y j)` is a submartingale. -/
theorem submartingale_exp_partialSum_aux (hY_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j))
    (hY_bdd : ∀ j ω, |Y j ω| ≤ C) (hY_mart : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0) (b : ℕ → ℝ) (t : ℝ) :
    Submartingale (fun k ω ↦ exp (t * ∑ j ∈ Finset.range k, b j * Y j ω)) ℱ μ := by
  set f : ℕ → Ω → ℝ := fun k ω ↦ exp (t * ∑ j ∈ Finset.range k, b j * Y j ω) with hf_def
  have hmeas : ∀ k, StronglyMeasurable[ℱ k] (f k) := fun k ↦
    continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_partialSum_aux hY_adapt b k).const_mul t)
  have hbd : ∀ k ω, f k ω ≤ exp (|t| * ∑ j ∈ Finset.range k, |b j| * C) := fun k ω ↦ by
    refine exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_partialSum_le_aux hY_bdd b k ω) (abs_nonneg _)
  have hint : ∀ k, Integrable (f k) μ := fun k ↦
    Integrable.of_bound ((hmeas k).mono (ℱ.le k)).aestronglyMeasurable _
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact hbd k ω)
  refine submartingale_of_condExp_sub_nonneg_nat hmeas hint fun k ↦ ?_
  have hYk : StronglyMeasurable (Y k) := (hY_adapt k).mono (ℱ.le _)
  have hY_int : Integrable ((t * b k) • Y k) μ :=
    (Integrable.of_bound hYk.aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_bdd k ω)).smul _
  have hc : μ[(t * b k) • Y k | ℱ k] =ᵐ[μ] 0 :=
    (condExp_smul _ _ _).trans ((hY_mart k).mono fun ω hω ↦ by simp [hω])
  have h1 : μ[f k * ((t * b k) • Y k) | ℱ k] =ᵐ[μ] f k * μ[(t * b k) • Y k | ℱ k] :=
    condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) (hmeas k) hY_int _
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact hbd k ω)
  have hle : f k * ((t * b k) • Y k) ≤ f (k + 1) - f k := fun ω ↦ by
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hf_def]
    rw [Finset.sum_range_succ, mul_add, exp_add]
    have := add_one_le_exp (t * (b k * Y k ω))
    have h0 := (exp_pos (t * ∑ j ∈ Finset.range k, b j * Y j ω)).le
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have hprod_int : Integrable (f k * ((t * b k) • Y k)) μ :=
    hY_int.bdd_mul ((hmeas k).mono (ℱ.le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact hbd k ω)
  have hmono := condExp_mono (m := ℱ k) hprod_int ((hint _).sub (hint _))
    (Eventually.of_forall hle)
  filter_upwards [h1, hc, hmono] with ω h1ω hcω hmω
  have h0 : μ[f k * ((t * b k) • Y k) | ℱ k] ω = 0 := by
    rw [h1ω, Pi.mul_apply, hcω]; simp
  rw [Pi.zero_apply, ← h0]
  exact hmω

/-- **Azuma–Hoeffding maximal inequality**: for bounded martingale differences `|Y j| ≤ C` and
`∑_{j < K} b j ² ≤ V`, `P(max_{k ≤ K} ∑_{j < k} b j Y j ≥ ε) ≤ exp (-ε² / (2 C² V))`. -/
theorem measure_exists_ge_partialSum_le_aux (hC : 0 < C)
    (hY_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j)) (hY_bdd : ∀ j ω, |Y j ω| ≤ C)
    (hY_mart : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0) (b : ℕ → ℝ) {ε V : ℝ} (hε : 0 < ε) (hV : 0 < V)
    (K : ℕ) (hK : ∑ j ∈ Finset.range K, b j ^ 2 ≤ V) :
    μ {ω | ∃ k ≤ K, ε ≤ ∑ j ∈ Finset.range k, b j * Y j ω} ≤
      ENNReal.ofReal (exp (-ε ^ 2 / (2 * C ^ 2 * V))) := by
  set t : ℝ := ε / (C ^ 2 * V) with ht_def
  have ht : 0 < t := by positivity
  set f : ℕ → Ω → ℝ := fun k ω ↦ exp (t * ∑ j ∈ Finset.range k, b j * Y j ω) with hf_def
  have hsub := submartingale_exp_partialSum_aux hY_adapt hY_bdd hY_mart b t
  let ε' : ℝ≥0 := ⟨exp (t * ε), (exp_pos _).le⟩
  have hmax := maximal_ineq hsub (fun k ω ↦ (exp_pos _).le) (ε := ε') K
  set S := {ω | (ε' : ℝ) ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ f k ω} with hS
  have hsubset : {ω | ∃ k ≤ K, ε ≤ ∑ j ∈ Finset.range k, b j * Y j ω} ⊆ S := by
    rintro ω ⟨k, hk, hkε⟩
    refine le_trans ?_ (Finset.le_sup' (fun k ↦ f k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hkε ht.le)
  have hint_le : ∫ ω in S, f K ω ∂μ ≤ exp (t ^ 2 * C ^ 2 * V / 2) := by
    refine (setIntegral_le_integral (hsub.integrable K)
      (Eventually.of_forall fun ω ↦ (exp_pos _).le)).trans ?_
    refine (integral_exp_partialSum_le_aux hC hY_adapt hY_bdd hY_mart b t K).trans ?_
    gcongr
  have hε'pos : (ε' : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.coe_eq_zero]
    intro h
    exact (exp_pos (t * ε)).ne' (congrArg NNReal.toReal h)
  have key : (ε' : ℝ≥0∞) * μ S ≤ ε' * ENNReal.ofReal (exp (-ε ^ 2 / (2 * C ^ 2 * V))) := by
    refine hmax.trans ((ENNReal.ofReal_le_ofReal hint_le).trans (le_of_eq ?_))
    rw [show (ε' : ℝ≥0∞) = ENNReal.ofReal (exp (t * ε)) by
      rw [ENNReal.ofReal_eq_coe_nnreal (exp_pos _).le]; rfl, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add]
    congr 2
    rw [ht_def]; field_simp; ring
  exact (measure_mono hsubset).trans ((ENNReal.mul_le_mul_iff_right hε'pos ENNReal.coe_ne_top).1 key)

end Azuma

section Window

variable {a : ℕ → ℝ} {T : ℝ} {n j : ℕ}

/-- Weights of the Kushner–Clark window starting at `n`: `a j` if `n ≤ j` and
`stepClock a (j + 1) ≤ stepClock a n + T`, `0` otherwise. -/
noncomputable def windowWeight (a : ℕ → ℝ) (T : ℝ) (n j : ℕ) : ℝ :=
  if n ≤ j ∧ stepClock a (j + 1) ≤ stepClock a n + T then a j else 0

theorem windowWeight_nonneg (ha : ∀ k, 0 ≤ a k) : 0 ≤ windowWeight a T n j := by
  unfold windowWeight; split_ifs <;> simp [ha]

theorem windowWeight_eq_zero_of_lt (h : j < n) : windowWeight a T n j = 0 := by
  unfold windowWeight; rw [ite_eq_right fun h' ↦ absurd h'.1 (not_le.2 h)]

/-- On a window, the weighted partial sum from `0` is the window sum. -/
theorem sum_range_windowWeight_mul (ha : ∀ k, 0 ≤ a k) {m : ℕ} (hnm : n ≤ m)
    (hm : stepClock a m ≤ stepClock a n + T) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, windowWeight a T n j * x j = ∑ j ∈ Finset.Ico n m, a j * x j := by
  rw [← Finset.sum_range_add_sum_Ico _ hnm, Finset.sum_eq_zero fun j hj ↦ by
    rw [windowWeight_eq_zero_of_lt (Finset.mem_range.1 hj), zero_mul], zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
  rw [windowWeight, ite_eq_left ⟨h1, (stepClock_mono ha h2).trans hm⟩]

/-- The total weight of a window is at most `T`. -/
theorem sum_range_windowWeight_le (ha : ∀ k, 0 ≤ a k) (hT : 0 ≤ T) (K : ℕ) :
    ∑ j ∈ Finset.range K, windowWeight a T n j ≤ T := by
  have key : ∀ K, ∑ j ∈ Finset.range K, windowWeight a T n j ≤
      max 0 (stepClock a K - stepClock a n) ∧ ∑ j ∈ Finset.range K, windowWeight a T n j ≤ T := by
    intro K
    induction K with
    | zero => simp [hT]
    | succ K ih =>
      rw [Finset.sum_range_succ]
      by_cases hc : n ≤ K ∧ stepClock a (K + 1) ≤ stepClock a n + T
      · rw [windowWeight, ite_eq_left hc]
        have hnK : stepClock a n ≤ stepClock a K := stepClock_mono ha hc.1
        rw [max_eq_right (by linarith)] at ih
        have h2 := hc.2
        rw [stepClock_succ] at h2 ⊢
        exact ⟨le_max_of_le_right (by linarith [ih.1]), by linarith [ih.1]⟩
      · rw [windowWeight, ite_eq_right hc, add_zero]
        refine ⟨ih.1.trans (max_le_max le_rfl ?_), ih.2⟩
        rw [stepClock_succ]; linarith [ha K]
  exact (key K).2

end Window

/-- Continuity from below for events of the form `∃ k, P k ω`. -/
theorem measure_exists_le_of_forall_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {P : ℕ → Ω → Prop} {B : ℝ≥0∞} (h : ∀ K, μ {ω | ∃ k ≤ K, P k ω} ≤ B) :
    μ {ω | ∃ k, P k ω} ≤ B := by
  have hU : {ω | ∃ k, P k ω} = ⋃ K, {ω | ∃ k ≤ K, P k ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have hmono : Monotone fun K ↦ {ω | ∃ k ≤ K, P k ω} :=
    fun K K' hKK' ω ⟨k, hk, hP⟩ ↦ ⟨k, hk.trans hKK', hP⟩
  rw [hU, hmono.measure_iUnion]
  exact iSup_le h

section BenaimLog

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {C : ℝ} {j : ℕ}

/-- One-sided tail bound on a window, from the Azuma–Hoeffding maximal inequality. -/
theorem measure_window_ge_le_aux (hC : 0 < C)
    (hY_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j)) (hY_bdd : ∀ j ω, |Y j ω| ≤ C)
    (hY_mart : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {T ε β : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hβ : 0 < β) {n : ℕ} (haβ : ∀ j ≥ n, a j ≤ β) :
    μ {ω | ∃ m, ε ≤ ∑ j ∈ Finset.range m, windowWeight a T n j * Y j ω} ≤
      ENNReal.ofReal (exp (-ε ^ 2 / (2 * C ^ 2 * (T * β)))) := by
  refine measure_exists_le_of_forall_aux fun K ↦
    measure_exists_ge_partialSum_le_aux hC hY_adapt hY_bdd hY_mart _ hε (by positivity) K ?_
  calc ∑ j ∈ Finset.range K, windowWeight a T n j ^ 2
      ≤ ∑ j ∈ Finset.range K, β * windowWeight a T n j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ (windowWeight_nonneg ha)
        unfold windowWeight
        split_ifs with hc
        · exact haβ j hc.1
        · exact hβ.le
    _ = β * ∑ j ∈ Finset.range K, windowWeight a T n j := (Finset.mul_sum _ _ _).symm
    _ ≤ β * T := mul_le_mul_of_nonneg_left (sum_range_windowWeight_le ha hT.le K) hβ.le
    _ = T * β := mul_comm _ _

/-- **Benaïm (1999), Proposition 4.4**, for real bounded martingale differences: if `|Y j| ≤ C`,
`E[Y j | ℱ j] = 0`, `a > 0` and `a k log k → 0`, then almost surely the noise `Y` satisfies the
Kushner–Clark condition for the steps `a`. No Robbins–Monro condition `∑ a² < ∞` is needed. -/
theorem ae_isKushnerClarkNoise_of_bounded_of_log (hC : 0 < C)
    (hY_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j)) (hY_bdd : ∀ j ω, |Y j ω| ≤ C)
    (hY_mart : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0) {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_log : Tendsto (fun k : ℕ ↦ a k * Real.log k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, IsKushnerClarkNoise a fun k ↦ Y k ω := by
  have ha : ∀ k, 0 ≤ a k := fun k ↦ (ha_pos k).le
  have hfix : ∀ T > 0, ∀ ε > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n,
      stepClock a m ≤ stepClock a n + T → |∑ k ∈ Finset.Ico n m, a k * Y k ω| < ε := by
    intro T hT ε hε
    set c : ℝ := ε ^ 2 / (4 * C ^ 2 * T) with hc_def
    have hc : 0 < c := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((ha_log.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 2))
    -- the bad events
    let A : ℕ → Set Ω := fun n ↦
      {ω | ∃ m, ε ≤ ∑ j ∈ Finset.range m, windowWeight a T n j * Y j ω} ∪
        {ω | ∃ m, ε ≤ ∑ j ∈ Finset.range m, windowWeight a T n j * (fun j ω ↦ -Y j ω) j ω}
    have hYn_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] ((fun j ω ↦ -Y j ω) j) :=
      fun j ↦ (hY_adapt j).neg
    have hYn_bdd : ∀ j ω, |(fun j ω ↦ -Y j ω) j ω| ≤ C := fun j ω ↦ by
      simpa only [abs_neg] using hY_bdd j ω
    have hYn_mart : ∀ j, μ[(fun j ω ↦ -Y j ω) j | ℱ j] =ᵐ[μ] 0 := fun j ↦
      (condExp_neg (Y j) (ℱ j)).trans ((hY_mart j).mono fun ω hω ↦ by simp [hω])
    have hA : ∀ n ≥ N₀, μ (A n) ≤ 2 * ENNReal.ofReal (1 / ((n : ℝ) ^ 2)) := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hN₀ n hn).2
      have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
      set β := c / Real.log n
      have hβ : 0 < β := div_pos hc hlogn
      have haβ : ∀ j ≥ n, a j ≤ β := fun j hj ↦ by
        have hj2 : (n : ℝ) ≤ j := by exact_mod_cast hj
        have hlogj : Real.log n ≤ Real.log j := Real.log_le_log (by linarith) hj2
        have := (hN₀ j (hn.trans hj)).1
        rw [le_div_iff₀ hlogn]
        nlinarith [ha j]
      have hexp : exp (-ε ^ 2 / (2 * C ^ 2 * (T * β))) = 1 / (n : ℝ) ^ 2 := by
        have : -ε ^ 2 / (2 * C ^ 2 * (T * β)) = -(2 * Real.log n) := by
          simp only [β, hc_def]; field_simp; norm_num
        rw [this, exp_neg, show 2 * Real.log n = Real.log n + Real.log n by ring, exp_add,
          exp_log (by linarith)]
        ring
      calc μ (A n) ≤ _ + _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) + ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
          gcongr
          · rw [← hexp]
            exact measure_window_ge_le_aux hC hY_adapt hY_bdd hY_mart ha hT hε hβ haβ
          · rw [← hexp]
            exact measure_window_ge_le_aux hC hYn_adapt hYn_bdd hYn_mart ha hT hε hβ haβ
        _ = _ := by rw [two_mul]
    have hsum : ∑' n, μ (A (n + N₀)) ≠ ∞ := by
      have hs : Summable fun n : ℕ ↦ 1 / ((n + N₀ : ℕ) : ℝ) ^ 2 :=
        (summable_nat_add_iff N₀).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ hA (n + N₀) (by omega))
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
      exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hω
    refine ⟨N₁ + N₀, fun n hn m hm hw ↦ ?_⟩
    have hnA : ω ∉ A n := by
      have := hN₁ (n - N₀) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    simp only [A, mem_union, mem_ofPred_eq, not_or, not_exists, not_le] at hnA
    have h1 := hnA.1 m
    have h2 := hnA.2 m
    rw [sum_range_windowWeight_mul ha hm hw] at h1
    rw [sum_range_windowWeight_mul ha hm hw (fun j ↦ -Y j ω)] at h2
    simp only [mul_neg, Finset.sum_neg_distrib] at h2
    exact abs_lt.2 ⟨by linarith, h1⟩
  have hall := ae_all_iff.2 fun p : ℕ × ℕ ↦
    hfix ((p.1 : ℝ) + 1) (by positivity) (1 / ((p.2 : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with ω hω
  intro T hT ε hε
  obtain ⟨p1, hp1⟩ := exists_nat_ge T
  obtain ⟨p2, hp2⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hω (p1, p2)
  refine ⟨N, fun n hn m hm hw ↦ ?_⟩
  have := hN n hn m hm (hw.trans (by linarith))
  simp only [smul_eq_mul, Real.norm_eq_abs]
  linarith

end BenaimLog

section Vector

open scoped RealInnerProductSpace

/-- Kushner–Clark noise in a finite-dimensional inner product space follows from the Kushner–Clark
property of its coordinates in an orthonormal basis. -/
theorem isKushnerClarkNoise_of_inner {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {a : ℕ → ℝ} {ζ : ℕ → E}
    (h : ∀ i, IsKushnerClarkNoise a fun k ↦ ⟪b i, ζ k⟫) : IsKushnerClarkNoise a ζ := by
  intro T hT ε hε
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hε' : 0 < ε / (d + 1) := by positivity
  choose N hN using fun i ↦ h i T hT _ hε'
  refine ⟨Finset.univ.sup N, fun n hn m hm hw ↦ ?_⟩
  set S := ∑ k ∈ Finset.Ico n m, a k • ζ k
  have hcoord : ∀ i, |⟪b i, S⟫| < ε / (d + 1) := fun i ↦ by
    have := hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn) m hm hw
    rw [Real.norm_eq_abs] at this
    convert this using 2
    simp [S, inner_sum, inner_smul_right]
  calc ‖S‖ = ‖∑ i, ⟪b i, S⟫ • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ i, ‖⟪b i, S⟫ • b i‖ := norm_sum_le _ _
    _ = ∑ i, |⟪b i, S⟫| := by simp [norm_smul]
    _ ≤ ∑ _i : ι, ε / (d + 1) := Finset.sum_le_sum fun i _ ↦ (hcoord i).le
    _ = d * (ε / (d + 1)) := by simp [d]
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Benaïm (1999), Proposition 4.4** (bounded martingale differences, `a k = o(1 / log k)`), in a
finite-dimensional inner product space: if `ζ j` is `ℱ (j + 1)`-measurable, `‖ζ j‖ ≤ C` and
`E[⟪u, ζ j⟫ | ℱ j] = 0` for every `u`, then almost surely `ζ` is Kushner–Clark noise for `a`. -/
theorem ae_isKushnerClarkNoise_of_norm_le_of_log {ζ : ℕ → Ω → E} {C : ℝ}
    (hζ_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ζ j)) (hζ_bdd : ∀ j ω, ‖ζ j ω‖ ≤ C)
    (hζ_mart : ∀ j (u : E), μ[fun ω ↦ ⟪u, ζ j ω⟫ | ℱ j] =ᵐ[μ] 0) {a : ℕ → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_log : Tendsto (fun k : ℕ ↦ a k * Real.log k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, IsKushnerClarkNoise a fun k ↦ ζ k ω := by
  let b := stdOrthonormalBasis ℝ E
  have h : ∀ i, ∀ᵐ ω ∂μ, IsKushnerClarkNoise a fun k ↦ ⟪b i, ζ k ω⟫ := fun i ↦
    ae_isKushnerClarkNoise_of_bounded_of_log (C := |C| + 1) (by positivity)
      (fun j ↦ stronglyMeasurable_const.inner (hζ_adapt j))
      (fun j ω ↦ by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.1 i, one_mul]
        linarith [hζ_bdd j ω, le_abs_self C])
      (fun j ↦ hζ_mart j (b i)) ha_pos ha_log
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact isKushnerClarkNoise_of_inner b hω

end Vector

end SVaiterLib.Conservative
