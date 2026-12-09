/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/ODE/InclusionInvariance/CesaroAveraging.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/ODE/InclusionInvariance/CesaroAveraging.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.KushnerClark

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Kushner–Yin Cesàro Averaged-Drift Reduction and ICT Theorem

This module proves the block-averaging reduction from uniformly bounded, equicontinuous drifts
satisfying uniform Cesàro convergence to a set-valued map `H` (with slowly varying step sizes) to
perturbed graphical enlargements plus Kushner–Clark noise, together with the resulting
Kushner–Yin invariance, limit-curve extraction, and internal chain transitivity theorems:

- `ODE.exists_perturbed_decomp_of_cesaro`
- `ODE.aptOmegaLimit_nonempty_and_subset_of_cesaro_perturbed`
- `ODE.tendsto_infDist_aptOmegaLimit_of_cesaro_perturbed`
- `ODE.exists_subseq_tendstoUniformlyOn_shift_of_cesaro_perturbed`
- `ODE.aptOmegaLimit_isDiffInclusionICT_of_cesaro_perturbed`
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace ODE

section KushnerYinCesaro

private lemma sum_Ico_block_split {E : Type*} [AddCommGroup E] (b : ℕ → ℕ) (hb : StrictMono b)
    (f : ℕ → E) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∑ l ∈ Finset.Ico (b m₁) (b m₂), f l =
      ∑ m ∈ Finset.Ico m₁ m₂, ∑ l ∈ Finset.Ico (b m) (b (m + 1)), f l := by
  induction m₂, hm using Nat.le_induction with
  | base => simp
  | succ m₂ hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ← ih,
      ← Finset.sum_Ico_consecutive f (hb.monotone hm) (hb.monotone (Nat.le_succ m₂))]

/-- **Kushner–Yin Cesàro block-averaging reduction**: if
`z (k + 1) = z k + η k • (-g k (z k) + ζ k)`
in a set `K`, with uniformly bounded and uniformly equicontinuous `g k` on `K`, uniform Cesàro
average convergence of `g` to `H` on `K`, `0 < η k`, `η k → 0`, slowly varying step sizes, and
Kushner–Clark noise `ζ`, then the step admits a perturbed graphical-enlargement decomposition
`z (k + 1) = z k + η k • (-d k + ζ' k)` with `d k ∈ H_{δ k}(z k)`, `δ k → 0`, and
`IsKushnerClarkNoise η ζ'`. -/
theorem exists_perturbed_decomp_of_cesaro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} (hH : ∀ x : E, (H x).Nonempty) {K : Set E}
    {z ζ : ℕ → E} {g : ℕ → E → E} {η : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_zero : Tendsto η atTop (𝓝 0))
    (hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      stepClock η j ≤ stepClock η k + Δ → |η j - η k| ≤ ε * η k)
    (hstep : ∀ k, z (k + 1) = z k + η k • (-g k (z k) + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g)
    (hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (g k x) (g k y) < ε)
    (hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (H x) < ε)
    (hζ : IsKushnerClarkNoise η ζ) :
    ∃ (d ζ' : ℕ → E) (δ : ℕ → ℝ),
      (∀ k, z (k + 1) = z k + η k • (-d k + ζ' k)) ∧
      (∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) ∧
      Tendsto δ atTop (𝓝 0) ∧ IsKushnerClarkNoise η ζ' := by
  classical
  obtain ⟨M_g0, hg_bdd0⟩ := hg_bdd
  let M_g : ℝ := max M_g0 0
  have hMg_nn : 0 ≤ M_g := le_max_right _ _
  have hg_norm : ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g := fun k x hx ↦
    (hg_bdd0 k x hx).trans (le_max_left _ _)
  choose Δ hΔ_pos Kvar hKvar using fun n : ℕ ↦ hη_var (1 / ((n : ℝ) + 1)) (by positivity)
  choose Jces Kces hKces using fun n : ℕ ↦ hg_cesaro (1 / ((n : ℝ) + 1)) (by positivity)
  let J : ℕ → ℕ := fun n ↦ max (max (Jces n) 1) (n + 1)
  have hJ_pos : ∀ n, 1 ≤ J n := fun n ↦ le_trans (le_max_right _ 1) (le_max_left _ _)
  have hJ_ces : ∀ n, Jces n ≤ J n := fun n ↦ le_trans (le_max_left _ 1) (le_max_left _ _)
  choose Kstep hKstep using fun n : ℕ ↦ eventually_atTop.mp (hη_zero.eventually (gt_mem_nhds
    (show 0 < min (Δ n / (2 * (J n : ℝ))) (1 / (((n : ℝ) + 1) * (J n : ℝ))) by
      have : (0 : ℝ) < (J n : ℝ) := Nat.cast_pos.mpr (hJ_pos n)
      exact lt_min (div_pos (hΔ_pos n) (by positivity)) (by positivity))))
  let T_start : ℕ → ℕ := Nat.rec
    (max 1 (max (Kvar 0) (max (Kces 0) (Kstep 0))))
    fun n prev ↦ max (prev + J n + 1) (max (Kvar (n + 1)) (max (Kces (n + 1)) (Kstep (n + 1))))
  have hT_strict : StrictMono T_start := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [T_start]; have := hJ_pos n; omega
  have hT_ge1 : 1 ≤ T_start 0 := le_max_left _ _
  have hT_Kvar : ∀ n, Kvar n ≤ T_start n := fun n ↦ by
    cases n with
    | zero => exact (le_max_left _ _).trans (le_max_right _ _)
    | succ n => exact (le_max_left _ _).trans (le_max_right _ _)
  have hT_Kces : ∀ n, Kces n ≤ T_start n := fun n ↦ by
    cases n with
    | zero => exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    | succ n => exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT_Kstep : ∀ n, Kstep n ≤ T_start n := fun n ↦ by
    cases n with
    | zero => exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    | succ n => exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let regime : ℕ → ℕ := fun k ↦
    Nat.rec 0 (fun n prev ↦ if T_start (n + 1) ≤ k then n + 1 else prev) k
  have hreg_spec : ∀ k, T_start 0 ≤ k → T_start (regime k) ≤ k := fun k hk ↦ by
    have hgen : ∀ m, T_start (Nat.rec 0
        (fun n prev ↦ if T_start (n + 1) ≤ k then n + 1 else prev) m) ≤ k := fun m ↦ by
      induction m with
      | zero => exact hk
      | succ m ih => dsimp only; split_ifs with h <;> assumption
    exact hgen k
  have hreg_ge : ∀ k n, T_start n ≤ k → n ≤ regime k := fun k n hn ↦ by
    have hn_le : n ≤ k := (hT_strict.id_le n).trans hn
    have hgen : ∀ m, n ≤ m → n ≤ Nat.rec 0
        (fun i prev ↦ if T_start (i + 1) ≤ k then i + 1 else prev) m := fun m hm ↦ by
      induction m with
      | zero => omega
      | succ m ih =>
        dsimp only; split_ifs with h
        · omega
        · rcases eq_or_lt_of_le hm with rfl | hlt
          · exact False.elim (h hn)
          · exact ih (Nat.lt_succ_iff.mp hlt)
    exact hgen k hn_le
  let b : ℕ → ℕ := Nat.rec 0 fun m prev ↦ if m = 0 then T_start 0 else prev + J (regime prev)
  have hb0 : b 0 = 0 := rfl
  have hb1 : b 1 = T_start 0 := rfl
  have hb_succ : ∀ m ≥ 1, b (m + 1) = b m + J (regime (b m)) := fun m hm ↦ by
    change (if m = 0 then T_start 0 else b m + J (regime (b m))) = _
    rw [ite_eq_right (Nat.ne_of_gt hm)]
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun m ↦ by
    rcases m with _ | m
    · change b 0 < b 1; rw [hb0, hb1]; exact hT_ge1
    · rw [hb_succ (m + 1) (Nat.succ_pos m)]; exact lt_add_of_pos_right _ (hJ_pos _)
  have hb_ge_T0 : ∀ m ≥ 1, T_start 0 ≤ b m := fun m hm ↦ by
    rw [← hb1]; exact hb_strict.monotone hm
  have hb_top : Tendsto b atTop atTop := hb_strict.tendsto_atTop
  let blk : ℕ → ℕ := fun k ↦
    Nat.rec 0 (fun m prev ↦ if b (m + 1) ≤ k then m + 1 else prev) k
  have hblk_le : ∀ k, b (blk k) ≤ k := fun k ↦ by
    have hgen : ∀ m, b (Nat.rec 0
        (fun i prev ↦ if b (i + 1) ≤ k then i + 1 else prev) m) ≤ k := fun m ↦ by
      induction m with
      | zero => simp [hb0]
      | succ m ih => dsimp only; split_ifs with h <;> assumption
    exact hgen k
  have hblk_ge : ∀ k m, b m ≤ k → m ≤ blk k := fun k m hm ↦ by
    have hm_le : m ≤ k := (hb_strict.id_le m).trans hm
    have hgen : ∀ r, m ≤ r → m ≤ Nat.rec 0
        (fun i prev ↦ if b (i + 1) ≤ k then i + 1 else prev) r := fun r hr ↦ by
      induction r with
      | zero => omega
      | succ r ih =>
        dsimp only; split_ifs with h
        · omega
        · rcases eq_or_lt_of_le hr with rfl | hlt
          · exact False.elim (h hm)
          · exact ih (Nat.lt_succ_iff.mp hlt)
    exact hgen k hm_le
  have hblk_spec : ∀ k, b (blk k) ≤ k ∧ k < b (blk k + 1) := fun k ↦
    ⟨hblk_le k, not_le.mp fun hle ↦ by linarith [hblk_ge k (blk k + 1) hle]⟩
  have hblk_mono : Monotone blk := fun k₁ k₂ hk ↦
    hblk_ge k₂ (blk k₁) ((hblk_le k₁).trans hk)
  have hblk_top : Tendsto blk atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    refine ⟨b M, fun k hk ↦ ?_⟩
    exact not_lt.mp fun hlt ↦ not_le_of_gt (hblk_spec k).2 ((hb_strict.monotone hlt).trans hk)
  have hblk_ge1 : ∀ k, T_start 0 ≤ k → 1 ≤ blk k := fun k hk ↦ by
    by_contra h0; push Not at h0
    have h0' : blk k = 0 := by omega
    have hlt := (hblk_spec k).2
    rw [h0', zero_add, hb1] at hlt; omega
  have hblk_eq : ∀ m l, b m ≤ l → l < b (m + 1) → blk l = m := fun m l h1 h2 ↦ by
    refine le_antisymm ?_ ?_
    · exact Nat.lt_succ_iff.mp (hb_strict.lt_iff_lt.mp ((hblk_spec l).1.trans_lt h2))
    · exact Nat.lt_succ_iff.mp (hb_strict.lt_iff_lt.mp (h1.trans_lt (hblk_spec l).2))
  have hex_d_blk : ∀ m : ℕ, ∃ w ∈ H (z (b m)),
      1 ≤ m → dist (((J (regime (b m)) : ℕ) : ℝ)⁻¹ •
        ∑ l ∈ Finset.Ico (b m) (b (m + 1)), g l (z (b m))) w <
        1 / ((Nat.cast (regime (b m)) : ℝ) + 1) := fun m ↦ by
    by_cases hm : 1 ≤ m
    · set n := regime (b m)
      have hn_T : T_start n ≤ b m := hreg_spec (b m) (hb_ge_T0 m hm)
      have hinf_lt : Metric.infDist (((J n : ℕ) : ℝ)⁻¹ •
          ∑ l ∈ Finset.Ico (b m) (b m + J n), g l (z (b m))) (H (z (b m))) <
          1 / ((Nat.cast n : ℝ) + 1) :=
        hKces n (b m) (hn_T.trans' (hT_Kces n)) (J n) (hJ_ces n) (z (b m)) (hzK (b m))
      obtain ⟨w, hwH, hw_dist⟩ := (Metric.infDist_lt_iff (hH (z (b m)))).mp hinf_lt
      refine ⟨w, hwH, fun _ ↦ ?_⟩
      rw [hb_succ m hm]; exact hw_dist
    · obtain ⟨w, hwH⟩ := hH (z (b m))
      exact ⟨w, hwH, fun h ↦ False.elim (hm h)⟩
  choose d_blk hd_blk_H hd_blk_dist using hex_d_blk
  have hd_blk_norm : ∀ m ≥ 1, ‖d_blk m‖ ≤ M_g + 1 := fun m hm ↦ by
    set n := regime (b m)
    let v_m := (J n : ℝ)⁻¹ • ∑ l ∈ Finset.Ico (b m) (b (m + 1)), g l (z (b m))
    have hv_norm : ‖v_m‖ ≤ M_g := by
      have hJ_pos_r : (0 : ℝ) < (J n : ℝ) := Nat.cast_pos.mpr (hJ_pos n)
      calc ‖v_m‖ = (J n : ℝ)⁻¹ * ‖∑ l ∈ Finset.Ico (b m) (b (m + 1)), g l (z (b m))‖ := by
            dsimp only [v_m]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ_pos_r.le)]
        _ ≤ (J n : ℝ)⁻¹ * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), ‖g l (z (b m))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hJ_pos_r.le)
        _ ≤ (J n : ℝ)⁻¹ * ∑ _l ∈ Finset.Ico (b m) (b (m + 1)), M_g :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hg_norm _ _ (hzK _))
              (inv_nonneg.mpr hJ_pos_r.le)
        _ = M_g := by
            rw [Finset.sum_const, Nat.card_Ico, hb_succ m hm, Nat.add_sub_cancel_left, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hJ_pos_r.ne', one_mul]
    have hd_dist := hd_blk_dist m hm
    have hd_le1 : dist (d_blk m) v_m < 1 := by
      rw [dist_comm]
      exact hd_dist.trans_le (div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [dist_eq_norm] at hd_le1
    linarith [norm_sub_norm_le (d_blk m) v_m]
  have hblk_clock_le : ∀ m ≥ 1,
      ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l ≤
        1 / ((Nat.cast (regime (b m)) : ℝ) + 1) := fun m hm ↦ by
    set n := regime (b m)
    have hn_T : T_start n ≤ b m := hreg_spec (b m) (hb_ge_T0 m hm)
    have hstep_le : ∀ l ∈ Finset.Ico (b m) (b (m + 1)),
        η l ≤ 1 / (((Nat.cast n : ℝ) + 1) * (J n : ℝ)) := fun l hl ↦
      (hKstep n l ((hT_Kstep n).trans (hn_T.trans (Finset.mem_Ico.mp hl).1))).le.trans
        (min_le_right _ _)
    calc ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l
        ≤ ∑ _l ∈ Finset.Ico (b m) (b (m + 1)), (1 / (((Nat.cast n : ℝ) + 1) * (J n : ℝ))) :=
          Finset.sum_le_sum hstep_le
      _ = 1 / ((Nat.cast n : ℝ) + 1) := by
          have hJn_ne : (J n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hJ_pos n; omega)
          rw [Finset.sum_const, Nat.card_Ico, hb_succ m hm, Nat.add_sub_cancel_left, nsmul_eq_mul]
          change (J n : ℝ) * (1 / (((Nat.cast n : ℝ) + 1) * (J n : ℝ))) =
            1 / ((Nat.cast n : ℝ) + 1)
          field_simp [hJn_ne]
  have hblk_var : ∀ m ≥ 1, ∀ l ∈ Finset.Ico (b m) (b (m + 1)),
      |η l - η (b m)| ≤ (1 / ((Nat.cast (regime (b m)) : ℝ) + 1)) * η (b m) := fun m hm l hl ↦ by
    set n := regime (b m)
    have hn_T : T_start n ≤ b m := hreg_spec (b m) (hb_ge_T0 m hm)
    have hclk : stepClock η l ≤ stepClock η (b m) + Δ n := by
      have hl_ge : b m ≤ l := (Finset.mem_Ico.mp hl).1
      rw [← sub_le_iff_le_add', stepClock_sub_of_le hl_ge]
      have hcard : l - b m ≤ J n := by
        have hthis := (Finset.mem_Ico.mp hl).2
        rw [hb_succ m hm] at hthis
        change l < b m + J n at hthis
        omega
      have hle_step : ∀ i ∈ Finset.Ico (b m) l, η i ≤ Δ n / (2 * (J n : ℝ)) := fun i hi ↦
        (hKstep n i ((hT_Kstep n).trans (hn_T.trans (Finset.mem_Ico.mp hi).1))).le.trans
          (min_le_left _ _)
      have hJn_pos : (0 : ℝ) < (J n : ℝ) := Nat.cast_pos.mpr (hJ_pos n)
      calc ∑ i ∈ Finset.Ico (b m) l, η i
          ≤ ∑ _i ∈ Finset.Ico (b m) l, Δ n / (2 * (J n : ℝ)) := Finset.sum_le_sum hle_step
        _ = ((l - b m : ℕ) : ℝ) * (Δ n / (2 * (J n : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (J n : ℝ) * (Δ n / (2 * (J n : ℝ))) := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr hcard) (div_nonneg (hΔ_pos n).le (by positivity))
        _ = Δ n / 2 := by field_simp [hJn_pos.ne']
        _ ≤ Δ n := half_le_self (hΔ_pos n).le
    exact hKvar n (b m) ((hT_Kvar n).trans hn_T) l (Finset.mem_Ico.mp hl).1 hclk
  let d : ℕ → E := fun k ↦
    match blk k with
    | 0 => (hH (z k)).some
    | m + 1 => d_blk (m + 1)
  let δ : ℕ → ℝ := fun k ↦
    match blk k with
    | 0 => 0
    | m + 1 => dist (z (b (m + 1))) (z k)
  have hd_of_pos : ∀ k, 1 ≤ blk k → d k = d_blk (blk k) := fun k hk ↦ by
    dsimp only [d]
    rcases h : blk k with _ | m
    · omega
    · rfl
  have hδ_of_pos : ∀ k, 1 ≤ blk k → δ k = dist (z (b (blk k))) (z k) := fun k hk ↦ by
    dsimp only [δ]
    rcases h : blk k with _ | m
    · omega
    · rfl
  let e : ℕ → E := fun k ↦ g k (z k) - d k
  let ζ' : ℕ → E := fun k ↦ ζ k - e k
  have hz_step' : ∀ k, z (k + 1) = z k + η k • (-d k + ζ' k) := fun k ↦ by
    rw [hstep k]; congr 2; dsimp only [ζ', e]; abel_nf
  have hd_mem' : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k) := fun k ↦ by
    dsimp only [d, δ]
    rcases blk k with _ | m
    · exact subset_setValuedEnlargement le_rfl (z k) (hH (z k)).some_mem
    · exact ⟨z (b (m + 1)), le_rfl, d_blk (m + 1), hd_blk_H (m + 1), by
        rw [dist_self]; exact dist_nonneg⟩
  have hreg_top : Tendsto (fun m ↦ regime (b m)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro n
    obtain ⟨M', hM'⟩ := eventually_atTop.mp (hb_top.eventually_ge_atTop (T_start n))
    exact ⟨M', fun m hm ↦ hreg_ge (b m) n (hM' m hm)⟩
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Nζ, hNζ⟩ := isKushnerClarkNoise_iff.mp hζ 1 zero_lt_one (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hreg_top).eventually
        (gt_mem_nhds (show 0 < min 1 (ε / (2 * (M_g + 1))) by positivity)))
    have hK_ev : ∀ᶠ k in atTop, T_start 0 ≤ k ∧ max Nζ (b (max 1 N₁)) ≤ b (blk k) :=
      (eventually_ge_atTop (T_start 0)).and
        ((hb_top.comp hblk_top).eventually_ge_atTop (max Nζ (b (max 1 N₁))))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hK_ev
    refine ⟨K₀, fun k hk ↦ ?_⟩
    obtain ⟨hkT0, hbk⟩ := hK₀ k hk
    have hblk1 : 1 ≤ blk k := hblk_ge1 k hkT0
    have hbm_ge : max 1 N₁ ≤ blk k :=
      hb_strict.le_iff_le.mp ((le_max_right Nζ _).trans hbk)
    have hclk_m : ∑ l ∈ Finset.Ico (b (blk k)) (b (blk k + 1)), η l <
        min 1 (ε / (2 * (M_g + 1))) :=
      (hblk_clock_le (blk k) hblk1).trans_lt (hN₁ (blk k) ((le_max_right 1 N₁).trans hbm_ge))
    have hz_diff : z k - z (b (blk k)) =
        ∑ l ∈ Finset.Ico (b (blk k)) k, η l • (-g l (z l) + ζ l) := by
      have hrec_diff : ∀ j, b (blk k) ≤ j → z j - z (b (blk k)) =
          ∑ l ∈ Finset.Ico (b (blk k)) j, η l • (-g l (z l) + ζ l) := fun j hj ↦ by
        induction j, hj using Nat.le_induction with
        | base => simp
        | succ j hj ih =>
          rw [Finset.sum_Ico_succ_top hj, ← ih, hstep j]; abel
      exact hrec_diff k (hblk_spec k).1
    have hIco_sub : Finset.Ico (b (blk k)) k ⊆ Finset.Ico (b (blk k)) (b (blk k + 1)) :=
      Finset.Ico_subset_Ico_right (hblk_spec k).2.le
    have hsum_η_le : ∑ l ∈ Finset.Ico (b (blk k)) k, η l < ε / (2 * (M_g + 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun l _ _ ↦ (hη_pos l).le).trans_lt
        (hclk_m.trans_le (min_le_right _ _))
    have hsum_η_1 : ∑ l ∈ Finset.Ico (b (blk k)) k, η l ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun l _ _ ↦ (hη_pos l).le).trans
        (hclk_m.le.trans (min_le_left _ _))
    have hclk_1 : stepClock η k ≤ stepClock η (b (blk k)) + 1 := by
      rw [← sub_le_iff_le_add', stepClock_sub_of_le (hblk_spec k).1]; exact hsum_η_1
    have hζ_norm : ‖∑ l ∈ Finset.Ico (b (blk k)) k, η l • ζ l‖ < ε / 2 :=
      hNζ (b (blk k)) ((le_max_left _ _).trans hbk) k (hblk_spec k).1 hclk_1
    have hg_norm_sum : ‖∑ l ∈ Finset.Ico (b (blk k)) k, η l • (-g l (z l))‖ < ε / 2 := by
      calc ‖∑ l ∈ Finset.Ico (b (blk k)) k, η l • (-g l (z l))‖
          ≤ ∑ l ∈ Finset.Ico (b (blk k)) k, ‖η l • (-g l (z l))‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Ico (b (blk k)) k, η l * M_g := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [norm_smul, norm_neg, Real.norm_of_nonneg (hη_pos l).le]
            exact mul_le_mul_of_nonneg_left (hg_norm l (z l) (hzK l)) (hη_pos l).le
        _ = (∑ l ∈ Finset.Ico (b (blk k)) k, η l) * M_g := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ l ∈ Finset.Ico (b (blk k)) k, η l) * (M_g + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (Finset.sum_nonneg fun l _ ↦ (hη_pos l).le)
        _ < (ε / (2 * (M_g + 1))) * (M_g + 1) :=
            mul_lt_mul_of_pos_right hsum_η_le (by positivity)
        _ = ε / 2 := by field_simp [show M_g + 1 ≠ 0 by positivity]
    have hsplit_sum : ∑ l ∈ Finset.Ico (b (blk k)) k, η l • (-g l (z l) + ζ l) =
        (∑ l ∈ Finset.Ico (b (blk k)) k, η l • (-g l (z l))) +
          ∑ l ∈ Finset.Ico (b (blk k)) k, η l • ζ l := by
      simp_rw [smul_add, Finset.sum_add_distrib]
    have hδ_eq : δ k = dist (z (b (blk k))) (z k) := hδ_of_pos k hblk1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [hδ_eq]; exact dist_nonneg), hδ_eq,
      dist_comm, dist_eq_norm, hz_diff, hsplit_sum]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hg_norm_sum hζ_norm).trans_eq (add_halves ε))
  have he_kc : IsKushnerClarkNoise η e := by
    rw [isKushnerClarkNoise_iff]
    intro T hT ε hε
    obtain ⟨ρ_eq, hρ_eq, hEqui⟩ := hg_equi (ε / (6 * T)) (div_pos hε (by positivity))
    let M_e : ℝ := 2 * M_g + 1
    have hMe_pos : 0 < M_e := by positivity
    obtain ⟨Nδ, hNδ⟩ := Metric.tendsto_atTop.mp hδ_zero ρ_eq hρ_eq
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
      hreg_top).eventually (gt_mem_nhds (show 0 < min (1 / 2)
        (min (ε / (3 * M_e)) (ε / (6 * T * (2 * M_e + 2)))) by positivity)))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (max (T_start 0) Nδ)).and
      (hblk_top.eventually_ge_atTop (max 1 M₁)))
    refine ⟨N₀, fun p hp q hpq hqT ↦ ?_⟩
    have hT_nn : 0 ≤ T := hT.le
    have hblk_p1 : 1 ≤ blk p := hblk_ge1 p ((le_max_left _ _).trans (hN₀ p hp).1)
    have hblk_le : blk p ≤ blk q := hblk_mono hpq
    have hm_bound : ∀ m, max 1 M₁ ≤ m →
        1 / ((Nat.cast (regime (b m)) : ℝ) + 1) <
          min (1 / 2) (min (ε / (3 * M_e)) (ε / (6 * T * (2 * M_e + 2)))) :=
      fun m hm ↦ hM₁ m ((le_max_right 1 M₁).trans hm)
    have hpart_norm : ∀ m a c, max 1 M₁ ≤ m → b m ≤ a → a ≤ c → c ≤ b (m + 1) →
        ‖∑ l ∈ Finset.Ico a c, η l • e l‖ < ε / 3 := fun m a c hm ha hac hc ↦ by
      have hm1 : 1 ≤ m := (le_max_left 1 M₁).trans hm
      have hIco_sub : Finset.Ico a c ⊆ Finset.Ico (b m) (b (m + 1)) :=
        Finset.Ico_subset_Ico ha hc
      have he_le : ∀ l ∈ Finset.Ico a c, ‖e l‖ ≤ M_e := fun l hl ↦ by
        have hl_blk : blk l = m := hblk_eq m l (ha.trans (Finset.mem_Ico.mp hl).1)
          ((Finset.mem_Ico.mp hl).2.trans_le hc)
        have hd_eq : d l = d_blk m := by
          rw [hd_of_pos l (hl_blk.symm ▸ hm1), hl_blk]
        calc ‖e l‖ ≤ ‖g l (z l)‖ + ‖d l‖ := norm_sub_le _ _
          _ ≤ M_g + (M_g + 1) := add_le_add (hg_norm l (z l) (hzK l)) (hd_eq ▸ hd_blk_norm m hm1)
          _ = M_e := by dsimp only [M_e]; ring
      have hclk_lt : ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l < ε / (3 * M_e) :=
        (hblk_clock_le m hm1).trans_lt ((hm_bound m hm).trans_le
          ((min_le_right _ _).trans (min_le_left _ _)))
      calc ‖∑ l ∈ Finset.Ico a c, η l • e l‖
          ≤ ∑ l ∈ Finset.Ico a c, ‖η l • e l‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Ico a c, η l * M_e := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hη_pos l).le]
            exact mul_le_mul_of_nonneg_left (he_le l hl) (hη_pos l).le
        _ = (∑ l ∈ Finset.Ico a c, η l) * M_e := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l) * M_e :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun l _ _ ↦ (hη_pos l).le)
              hMe_pos.le
        _ < (ε / (3 * M_e)) * M_e := mul_lt_mul_of_pos_right hclk_lt hMe_pos
        _ = ε / 3 := by field_simp [hMe_pos.ne']
    have hfull_blk : ∀ m, max 1 M₁ ≤ m → p ≤ b m →
        ‖∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l • e l‖ ≤
          (ε / (3 * T)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := fun m hm hpm ↦ by
      have hm1 : 1 ≤ m := (le_max_left 1 M₁).trans hm
      set n := regime (b m)
      have hn_small : 1 / ((Nat.cast n : ℝ) + 1) <
          min (1 / 2) (min (ε / (3 * M_e)) (ε / (6 * T * (2 * M_e + 2)))) := hm_bound m hm
      have hhalf : 1 / ((Nat.cast n : ℝ) + 1) ≤ 1 / 2 := hn_small.le.trans (min_le_left _ _)
      have hn_nn : (0 : ℝ) ≤ (Nat.cast n : ℝ) + 1 := by positivity
      have hη_bm_le : ∀ l ∈ Finset.Ico (b m) (b (m + 1)), η (b m) ≤ 2 * η l := fun l hl ↦ by
        have hv := hblk_var m hm1 l hl
        have hsub_le : η (b m) - η l ≤ (1 / ((Nat.cast n : ℝ) + 1)) * η (b m) := by
          linarith [(abs_le.mp hv).1]
        have h12 : (1 / 2 : ℝ) * η (b m) ≤ η l := by
          nlinarith [hη_pos (b m)]
        linarith
      let S1 := ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l • (g l (z l) - g l (z (b m)))
      let S2 := ∑ l ∈ Finset.Ico (b m) (b (m + 1)), (η l - η (b m)) • (g l (z (b m)) - d_blk m)
      let S3 := ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η (b m) • (g l (z (b m)) - d_blk m)
      have hdecomp : ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l • e l = S1 + S2 + S3 := by
        dsimp only [S1, S2, S3]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_blk : blk l = m := hblk_eq m l (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2
        have hdl : d l = d_blk m := by
          rw [hd_of_pos l (hl_blk.symm ▸ hm1), hl_blk]
        have hel : e l = g l (z l) - d_blk m := by dsimp only [e]; rw [hdl]
        rw [hel, smul_sub, smul_sub, sub_smul, smul_sub]; abel
      have hS1 : ‖S1‖ ≤ (ε / (6 * T)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
        calc ‖S1‖ ≤ ∑ l ∈ Finset.Ico (b m) (b (m + 1)), ‖η l • (g l (z l) - g l (z (b m)))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l * (ε / (6 * T)) := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hη_pos l).le]
              have hl_blk : blk l = m :=
                hblk_eq m l (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2
              have hδl : dist (z l) (z (b m)) < ρ_eq := by
                have hlt := hNδ l ((le_max_right (T_start 0) Nδ).trans
                  ((hN₀ p hp).1.trans (hpm.trans (Finset.mem_Ico.mp hl).1)))
                have hδ_eq : δ l = dist (z (b m)) (z l) := by
                  rw [hδ_of_pos l (hl_blk.symm ▸ hm1), hl_blk]
                rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [hδ_eq]; exact dist_nonneg),
                  hδ_eq, dist_comm] at hlt
              exact mul_le_mul_of_nonneg_left
                ((dist_eq_norm (g l (z l)) (g l (z (b m)))).symm.trans_lt
                  (hEqui l (z l) (hzK l) (z (b m)) (hzK (b m)) hδl)).le (hη_pos l).le
          _ = (ε / (6 * T)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
              rw [← Finset.sum_mul, mul_comm]
      have hS2 : ‖S2‖ ≤
          ((2 * M_e) / ((Nat.cast n : ℝ) + 1)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
        calc ‖S2‖ ≤ ∑ l ∈ Finset.Ico (b m) (b (m + 1)),
              ‖(η l - η (b m)) • (g l (z (b m)) - d_blk m)‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ Finset.Ico (b m) (b (m + 1)), ((2 * M_e) / ((Nat.cast n : ℝ) + 1)) * η l := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hvar := hblk_var m hm1 l hl
              have hdiff_le : |η l - η (b m)| ≤ (2 / ((Nat.cast n : ℝ) + 1)) * η l := by
                calc |η l - η (b m)| ≤ (1 / ((Nat.cast n : ℝ) + 1)) * η (b m) := hvar
                  _ ≤ (1 / ((Nat.cast n : ℝ) + 1)) * (2 * η l) :=
                      mul_le_mul_of_nonneg_left (hη_bm_le l hl) (div_nonneg zero_le_one hn_nn)
                  _ = (2 / ((Nat.cast n : ℝ) + 1)) * η l := by ring
              have hnorm_gd : ‖g l (z (b m)) - d_blk m‖ ≤ M_e := by
                calc ‖g l (z (b m)) - d_blk m‖ ≤ ‖g l (z (b m))‖ + ‖d_blk m‖ := norm_sub_le _ _
                  _ ≤ M_g + (M_g + 1) := add_le_add (hg_norm l _ (hzK _)) (hd_blk_norm m hm1)
                  _ = M_e := by dsimp only [M_e]; ring
              calc |η l - η (b m)| * ‖g l (z (b m)) - d_blk m‖
                  ≤ ((2 / ((Nat.cast n : ℝ) + 1)) * η l) * M_e :=
                    mul_le_mul hdiff_le hnorm_gd (norm_nonneg _)
                      (mul_nonneg (div_nonneg zero_le_two hn_nn) (hη_pos l).le)
                _ = ((2 * M_e) / ((Nat.cast n : ℝ) + 1)) * η l := by ring
          _ = ((2 * M_e) / ((Nat.cast n : ℝ) + 1)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
              rw [← Finset.mul_sum]
      have hS3 : ‖S3‖ ≤
          (2 / ((Nat.cast n : ℝ) + 1)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
        have hS3_eq : S3 = (η (b m) * (J n : ℝ)) • ((J n : ℝ)⁻¹ •
            ∑ l ∈ Finset.Ico (b m) (b (m + 1)), g l (z (b m)) - d_blk m) := by
          dsimp only [S3]
          rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
            hb_succ m hm1, Nat.add_sub_cancel_left, smul_sub, smul_sub]
          have hJn_ne : (J n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hJ_pos n; omega)
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hJn_ne, mul_one,
            ← Nat.cast_smul_eq_nsmul ℝ (J n) (d_blk m), smul_smul]
        have hηJ_le : η (b m) * (J n : ℝ) ≤ 2 * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
          calc η (b m) * (J n : ℝ) = ∑ _l ∈ Finset.Ico (b m) (b (m + 1)), η (b m) := by
                rw [Finset.sum_const, Nat.card_Ico, hb_succ m hm1, Nat.add_sub_cancel_left,
                  nsmul_eq_mul, mul_comm]
            _ ≤ ∑ l ∈ Finset.Ico (b m) (b (m + 1)), 2 * η l :=
                Finset.sum_le_sum fun l hl ↦ hη_bm_le l hl
            _ = 2 * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := (Finset.mul_sum _ _ _).symm
        rw [hS3_eq, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (hη_pos (b m)).le (Nat.cast_nonneg _)), ← dist_eq_norm]
        calc η (b m) * (J n : ℝ) * dist ((J n : ℝ)⁻¹ •
                ∑ l ∈ Finset.Ico (b m) (b (m + 1)), g l (z (b m))) (d_blk m)
            ≤ (2 * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l) * (1 / ((Nat.cast n : ℝ) + 1)) :=
              mul_le_mul hηJ_le (hd_blk_dist m hm1).le dist_nonneg
                (mul_nonneg zero_le_two (Finset.sum_nonneg fun l _ ↦ (hη_pos l).le))
          _ = (2 / ((Nat.cast n : ℝ) + 1)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by ring
      have hcoef : (2 * M_e + 2) / ((Nat.cast n : ℝ) + 1) ≤ ε / (6 * T) := by
        have hlt := hn_small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hpos_T : 0 < 6 * T := by positivity
        have hpos_C : 0 < 2 * M_e + 2 := by positivity
        rw [show (2 * M_e + 2) / ((Nat.cast n : ℝ) + 1) =
          (2 * M_e + 2) * (1 / ((Nat.cast n : ℝ) + 1)) by ring]
        calc (2 * M_e + 2) * (1 / ((Nat.cast n : ℝ) + 1))
            ≤ (2 * M_e + 2) * (ε / (6 * T * (2 * M_e + 2))) :=
              mul_le_mul_of_nonneg_left hlt.le hpos_C.le
          _ = ε / (6 * T) := by field_simp [hpos_T.ne', hpos_C.ne']
      calc ‖∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l • e l‖
          = ‖S1 + S2 + S3‖ := by rw [hdecomp]
        _ ≤ ‖S1‖ + ‖S2‖ + ‖S3‖ := by linarith [norm_add_le (S1 + S2) S3, norm_add_le S1 S2]
        _ ≤ (ε / (6 * T) + (2 * M_e + 2) / ((Nat.cast n : ℝ) + 1)) *
              ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
            rw [show ε / (6 * T) + (2 * M_e + 2) / ((Nat.cast n : ℝ) + 1) =
              ε / (6 * T) + (2 * M_e) / ((Nat.cast n : ℝ) + 1) +
              2 / ((Nat.cast n : ℝ) + 1) by ring, add_mul, add_mul]
            linarith
        _ ≤ (ε / (6 * T) + ε / (6 * T)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l :=
            mul_le_mul_of_nonneg_right (add_le_add_right hcoef (ε / (6 * T)))
              (Finset.sum_nonneg fun l _ ↦ (hη_pos l).le)
        _ = (ε / (3 * T)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by ring
    rcases eq_or_lt_of_le hblk_le with hmeq | hmlt
    · have hp_ge : max 1 M₁ ≤ blk p := (hN₀ p hp).2
      have h1 := hpart_norm (blk p) p q hp_ge (hblk_spec p).1 hpq (hmeq ▸ (hblk_spec q).2.le)
      linarith [half_lt_self hε]
    · have hp_ge : max 1 M₁ ≤ blk p := (hN₀ p hp).2
      have hq_ge : max 1 M₁ ≤ blk q := hp_ge.trans hblk_le
      have hbp1_le : b (blk p + 1) ≤ b (blk q) := hb_strict.monotone hmlt
      have hsplit : ∑ l ∈ Finset.Ico p q, η l • e l =
          (∑ l ∈ Finset.Ico p (b (blk p + 1)), η l • e l) +
            (∑ l ∈ Finset.Ico (b (blk p + 1)) (b (blk q)), η l • e l) +
            (∑ l ∈ Finset.Ico (b (blk q)) q, η l • e l) := by
        rw [Finset.sum_Ico_consecutive _ (hblk_spec p).2.le hbp1_le,
          Finset.sum_Ico_consecutive _ ((hblk_spec p).2.le.trans hbp1_le) (hblk_spec q).1]
      have hmid : ‖∑ l ∈ Finset.Ico (b (blk p + 1)) (b (blk q)), η l • e l‖ ≤ ε / 3 := by
        rw [sum_Ico_block_split b hb_strict (fun l ↦ η l • e l) hmlt]
        calc ‖∑ m ∈ Finset.Ico (blk p + 1) (blk q), ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l • e l‖
            ≤ ∑ m ∈ Finset.Ico (blk p + 1) (blk q),
                ‖∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l • e l‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Ico (blk p + 1) (blk q),
                (ε / (3 * T)) * ∑ l ∈ Finset.Ico (b m) (b (m + 1)), η l := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_gt : blk p < m := (Finset.mem_Ico.mp hm).1
              exact hfull_blk m (hp_ge.trans hm_gt.le)
                ((hblk_spec p).2.le.trans (hb_strict.monotone hm_gt))
          _ = (ε / (3 * T)) * ∑ l ∈ Finset.Ico (b (blk p + 1)) (b (blk q)), η l := by
              rw [← Finset.mul_sum, ← sum_Ico_block_split b hb_strict η hmlt]
          _ ≤ (ε / (3 * T)) * ∑ l ∈ Finset.Ico p q, η l := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico (hblk_spec p).2.le (hblk_spec q).1) fun l _ _ ↦ (hη_pos l).le
          _ ≤ (ε / (3 * T)) * T := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← stepClock_sub_of_le hpq]; linarith
          _ = ε / 3 := by field_simp [hT.ne']
      have hleft := hpart_norm (blk p) p (b (blk p + 1)) hp_ge (hblk_spec p).1
        (hblk_spec p).2.le le_rfl
      have hright := hpart_norm (blk q) (b (blk q)) q hq_ge le_rfl (hblk_spec q).1
        (hblk_spec q).2.le
      rw [hsplit]
      linarith [norm_add_le ((∑ l ∈ Finset.Ico p (b (blk p + 1)), η l • e l) +
          ∑ l ∈ Finset.Ico (b (blk p + 1)) (b (blk q)), η l • e l)
          (∑ l ∈ Finset.Ico (b (blk q)) q, η l • e l),
        norm_add_le (∑ l ∈ Finset.Ico p (b (blk p + 1)), η l • e l)
          (∑ l ∈ Finset.Ico (b (blk p + 1)) (b (blk q)), η l • e l)]
  exact ⟨d, ζ', δ, hz_step', hd_mem', hδ_zero, isKushnerClarkNoise_sub hζ he_kc⟩

section CesaroConsequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under Kushner–Yin Cesàro averaged-drift hypotheses in a compact set `K`, `aptOmegaLimit` is a
nonempty compact subset of `K`. -/
theorem aptOmegaLimit_nonempty_and_subset_of_cesaro_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z ζ : ℕ → E} {g : ℕ → E → E} {η : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η) (hη_zero : Tendsto η atTop (𝓝 0))
    (hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      stepClock η j ≤ stepClock η k + Δ → |η j - η k| ≤ ε * η k)
    (hstep : ∀ k, z (k + 1) = z k + η k • (-g k (z k) + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g)
    (hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (g k x) (g k y) < ε)
    (hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (H x) < ε)
    (hζ : IsKushnerClarkNoise η ζ) :
    let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)
    L.Nonempty ∧ L ⊆ K ∧ IsCompact L := by
  obtain ⟨d, ζ', δ, hstep', hd_pert, hδ_zero, hζ'⟩ :=
    exists_perturbed_decomp_of_cesaro hH.nonempty hη_pos hη_zero hη_var hstep hzK hg_bdd
      hg_equi hg_cesaro hζ
  exact aptOmegaLimit_nonempty_and_subset_of_perturbed hH hK hη_pos hη_div hη_zero hstep' hzK
    hd_pert hδ_zero hζ'

/-- Distance convergence to `aptOmegaLimit` under Kushner–Yin Cesàro averaged-drift hypotheses. -/
theorem tendsto_infDist_aptOmegaLimit_of_cesaro_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z ζ : ℕ → E} {g : ℕ → E → E} {η : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η) (hη_zero : Tendsto η atTop (𝓝 0))
    (hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      stepClock η j ≤ stepClock η k + Δ → |η j - η k| ≤ ε * η k)
    (hstep : ∀ k, z (k + 1) = z k + η k • (-g k (z k) + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g)
    (hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (g k x) (g k y) < ε)
    (hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (H x) < ε)
    (hζ : IsKushnerClarkNoise η ζ) :
    let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)
    Tendsto (fun k ↦ Metric.infDist (z k) L) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        Metric.infDist (ProbabilityTheory.interpolatedPath η z t) L) atTop (𝓝 0) := by
  obtain ⟨d, ζ', δ, hstep', hd_pert, hδ_zero, hζ'⟩ :=
    exists_perturbed_decomp_of_cesaro hH.nonempty hη_pos hη_zero hη_var hstep hzK hg_bdd
      hg_equi hg_cesaro hζ
  exact tendsto_infDist_aptOmegaLimit_of_perturbed hH hK hη_pos hη_div hη_zero hstep' hzK hd_pert
    hδ_zero hζ'

/-- Limit-curve extraction along shifted interpolants under Kushner–Yin Cesàro averaged-drift
hypotheses. -/
theorem exists_subseq_tendstoUniformlyOn_shift_of_cesaro_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z ζ : ℕ → E} {g : ℕ → E → E} {η : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η) (hη_zero : Tendsto η atTop (𝓝 0))
    (hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      stepClock η j ≤ stepClock η k + Δ → |η j - η k| ≤ ε * η k)
    (hstep : ∀ k, z (k + 1) = z k + η k • (-g k (z k) + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g)
    (hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (g k x) (g k y) < ε)
    (hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (H x) < ε)
    (hζ : IsKushnerClarkNoise η ζ) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ IsDiffInclusionSol H γ_lim ∧
      (∀ s ≥ (0 : ℝ),
        γ_lim s ∈ ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)) ∧
      ∀ T ≥ (0 : ℝ),
        TendstoUniformlyOn (fun m s ↦ ProbabilityTheory.interpolatedPath η z (τ (φ m) + s))
          γ_lim atTop (Set.Icc 0 T) := by
  obtain ⟨d, ζ', δ, hstep', hd_pert, hδ_zero, hζ'⟩ :=
    exists_perturbed_decomp_of_cesaro hH.nonempty hη_pos hη_zero hη_var hstep hzK hg_bdd
      hg_equi hg_cesaro hζ
  exact exists_subseq_tendstoUniformlyOn_shift_of_perturbed hH hK hη_pos hη_div hη_zero hstep' hzK
    hd_pert hδ_zero hζ' hτ

/-- **Kushner–Yin internal chain transitivity theorem**: under uniformly bounded, equicontinuous
drifts with uniform Cesàro convergence to a Marchaud map `H` on a compact set `K`, diminishing
slowly varying step sizes `η`, and Kushner–Clark noise `ζ`, `aptOmegaLimit (interpolatedPath η z)`
is internally chain transitive for $\dot{\gamma} \in -H(\gamma)$. -/
theorem aptOmegaLimit_isDiffInclusionICT_of_cesaro_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z ζ : ℕ → E} {g : ℕ → E → E} {η : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η) (hη_zero : Tendsto η atTop (𝓝 0))
    (hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      stepClock η j ≤ stepClock η k + Δ → |η j - η k| ≤ ε * η k)
    (hstep : ∀ k, z (k + 1) = z k + η k • (-g k (z k) + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g)
    (hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (g k x) (g k y) < ε)
    (hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (H x) < ε)
    (hζ : IsKushnerClarkNoise η ζ) :
    IsDiffInclusionICT H
      (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)) := by
  obtain ⟨d, ζ', δ, hstep', hd_pert, hδ_zero, hζ'⟩ :=
    exists_perturbed_decomp_of_cesaro hH.nonempty hη_pos hη_zero hη_var hstep hzK hg_bdd
      hg_equi hg_cesaro hζ
  exact aptOmegaLimit_isDiffInclusionICT_of_perturbed hH hK hη_pos hη_div hη_zero hstep' hzK hd_pert
    hδ_zero hζ'

end CesaroConsequences

end KushnerYinCesaro

end ODE
