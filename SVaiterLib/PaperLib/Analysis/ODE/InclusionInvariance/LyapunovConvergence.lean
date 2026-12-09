/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/ODE/InclusionInvariance/LyapunovConvergence.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/ODE/InclusionInvariance/LyapunovConvergence.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.CesaroAveraging

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Set-Valued Benaïm–Hofbauer–Sorin–Davis Lyapunov Convergence Principle

This module establishes the set-valued Benaïm–Hofbauer–Sorin–Davis invariance and Lyapunov
convergence principle for internally chain transitive (ICT) sets of Marchaud differential
inclusions, together with discrete-iterate convergence corollaries for perturbed Kushner–Clark and
Kushner–Yin Cesàro schemes and separating witnesses on `ℝ`, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `ODE.IsDiffInclusionICT.exists_isDiffInclusionSolOn_mem`: weak invariance of ICT sets—every point
  `x ∈ L` of an internally chain transitive set starts a finite-horizon solution on `[0, T]` staying
  in `L`.
- `ODE.IsDiffInclusionICT.const_and_subset_of_lyapunov`: set-valued Benaïm–Hofbauer–Sorin–Davis
  theorem—if `L` is ICT for a Marchaud map `H`, `L ⊆ X`, `Ψ` is a Lyapunov function on `X` relative
  to `A`, and `interior (Ψ '' (A ∩ L)) = ∅`, then `Ψ` is constant on `L` and `L ⊆ A`.
- `ODE.tendsto_infDist_and_value_of_perturbed_lyapunov`: discrete-iterate convergence
  `Metric.infDist (z k) A → 0` and `Ψ (z k) → c` for perturbed Kushner–Clark differential-inclusion
  schemes in a compact set `K ⊆ X` with `interior (Ψ '' (A ∩ K)) = ∅`.
- `ODE.tendsto_infDist_and_value_of_cesaro_lyapunov`: discrete-iterate convergence for Kushner–Yin
  Cesàro averaged-drift schemes under slowly varying step sizes and equicontinuous drifts.
- `ODE.exists_isDiffInclusionICT_and_not`, `ODE.exists_cesaro_perturbed_lyapunov_witness`: positive
  and negative witnesses on `ℝ` for ICT sets, Lyapunov functions, and oscillating Cesàro schemes.

## References

* J.-P. Aubin and A. Cellina, *Differential Inclusions*, Grundlehren der mathematischen
  Wissenschaften 264, Springer, Berlin, 1984, doi:10.1007/978-3-642-69512-4, ISBN 978-3-642-69514-8.
* M. Benaïm, J. Hofbauer, and S. Sorin, *Stochastic Approximations and Differential Inclusions*,
  SIAM J. Control Optim. 44 (2005), no. 1, 328–348, doi:10.1137/S0363012904439301.
* M. Benaïm, J. Hofbauer, and S. Sorin, *Stochastic Approximations and Differential Inclusions,
  Part II: Applications*, Math. Oper. Res. 31 (2006), no. 4, 673–695,
  doi:10.1287/moor.1060.0213.
* H. J. Kushner and D. S. Clark, *Stochastic Approximation Methods for Constrained and
  Unconstrained Systems*, Applied Mathematical Sciences 26, Springer, New York, 1978,
  doi:10.1007/978-1-4684-9352-8, ISBN 978-0-387-90341-5.
* G. Roth and W. H. Sandholm, *Stochastic Approximations with Constant Step Size and Differential
  Inclusions*, SIAM J. Control Optim. 51 (2013), no. 1, 525–555, doi:10.1137/110844192.
* G. V. Smirnov, *Introduction to the Theory of Differential Inclusions*, Graduate Studies in
  Mathematics 41, American Mathematical Society, Providence, RI, 2001, doi:10.1090/gsm/041,
  ISBN 978-0-8218-2977-6.

## Tags

differential inclusion, Marchaud map, internally chain transitive, Lyapunov function,
Benaïm–Hofbauer–Sorin theorem, Kushner–Clark, Cesàro averaging, stochastic approximation
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

public section

namespace ODE

/-! ## Set-Valued Benaïm–Hofbauer–Sorin–Davis Lyapunov Convergence Principle -/

section SetValuedBHS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Weak invariance of internally chain transitive sets**: every point `x ∈ L` of a set `L` that
is internally chain transitive for a Marchaud map `H` starts a finite-horizon solution on `[0, T]`
remaining inside `L`. -/
theorem IsDiffInclusionICT.exists_isDiffInclusionSolOn_mem
    {H : E → Set E} (hH : IsMarchaudMap H) {L : Set E} (hL : IsDiffInclusionICT H L)
    {x : E} (hx : x ∈ L) {T : ℝ} (hT : 0 < T) :
    ∃ γ : ℝ → E, IsDiffInclusionSolOn H T γ ∧ γ 0 = x ∧ ∀ s ∈ Set.Icc 0 T, γ s ∈ L := by
  obtain ⟨_, hcomp, hchain⟩ := hL
  have hex : ∀ n : ℕ, ∃ γ_n : ℝ → E, IsDiffInclusionSolOn H T γ_n ∧
      (∀ s ∈ Set.Icc 0 T, γ_n s ∈ L) ∧ dist (γ_n 0) x ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨k, γ, t, ht, hsol, hmem, hstart, -, -⟩ :=
      hchain (show 0 < 1 / ((n : ℝ) + 1) by positivity) hT x hx x hx
    exact ⟨γ 0, (hsol 0).mono hT.le (ht 0).le,
      fun s hs ↦ hmem 0 s ⟨hs.1, hs.2.trans (ht 0).le⟩, hstart⟩
  choose γs hsol hmem hdist using hex
  obtain ⟨M, hM0, hM⟩ := hH.isLocallyBounded.exists_bound_on_isCompact hcomp
  obtain ⟨φ, γ_lim, hφ_mono, _, _, hunif⟩ := exists_subseq_tendstoUniformlyOn_Icc_fixed hT.le
    hcomp hmem fun n ↦
      lipschitzOnWith_of_isDiffInclusionSolOn_compact (M := ⟨M, hM0⟩) hM (hsol n) (hmem n)
  obtain ⟨hlim_sol, hlim_mem⟩ := isDiffInclusionSolOn_of_tendstoUniformlyOn hH hcomp hT
    (fun n ↦ hsol (φ n)) (fun n ↦ hmem (φ n)) hunif
  have h0_lim : Tendsto (fun n ↦ γs (φ n) 0) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hdist (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have h0_eq : γ_lim 0 = x :=
    tendsto_nhds_unique (hunif.tendsto_at ⟨le_rfl, hT.le⟩) h0_lim
  exact ⟨γ_lim, hlim_sol, h0_eq, hlim_mem⟩

/-- Compactness upgrade of pointwise Lyapunov decrease: if `c ∉ Ψ '' (A ∩ L)`, then all unit-time
solutions in the compact set `L ⊆ X` starting at level `≤ c` drop below a uniform level `c' < c`. -/
private lemma exists_uniform_unit_time_drop
    {H : E → Set E} (hH : IsMarchaudMap H) {X A L : Set E} {Ψ : E → ℝ}
    (hcomp : IsCompact L) (hLX : L ⊆ X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    {c : ℝ} (hc_nmem : c ∉ Ψ '' (A ∩ L)) :
    ∃ c' < c, ∀ γ : ℝ → E, IsDiffInclusionSolOn H 1 γ →
      (∀ s ∈ Set.Icc 0 1, γ s ∈ L) → γ 0 ∈ L → Ψ (γ 0) ≤ c → Ψ (γ 1) ≤ c' := by
  by_contra hno
  push Not at hno
  choose γs hsol hmem h0L hΨ0_le hgt using fun n : ℕ ↦
    hno (c - 1 / ((n : ℝ) + 1)) (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
  obtain ⟨M, hM0, hM⟩ := hH.isLocallyBounded.exists_bound_on_isCompact hcomp
  obtain ⟨φ, γ_lim, hφ_mono, _, _, hunif⟩ := exists_subseq_tendstoUniformlyOn_Icc_fixed
    zero_le_one hcomp hmem fun n ↦
      lipschitzOnWith_of_isDiffInclusionSolOn_compact (M := ⟨M, hM0⟩) hM (hsol n) (hmem n)
  obtain ⟨hlim_sol, hlim_mem⟩ := isDiffInclusionSolOn_of_tendstoUniformlyOn hH hcomp zero_lt_one
    (fun n ↦ hsol (φ n)) (fun n ↦ hmem (φ n)) hunif
  have hΨ_cont : ContinuousOn Ψ L := hΨ.2.1.mono hLX
  have h0_lim : Tendsto (fun n ↦ Ψ (γs (φ n) 0)) atTop (𝓝 (Ψ (γ_lim 0))) :=
    (hΨ_cont (γ_lim 0) (hlim_mem 0 ⟨le_rfl, zero_le_one⟩)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hunif.tendsto_at ⟨le_rfl, zero_le_one⟩)
        (Eventually.of_forall fun n ↦ h0L (φ n)))
  have h1_lim : Tendsto (fun n ↦ Ψ (γs (φ n) 1)) atTop (𝓝 (Ψ (γ_lim 1))) :=
    (hΨ_cont (γ_lim 1) (hlim_mem 1 ⟨zero_le_one, le_rfl⟩)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hunif.tendsto_at ⟨zero_le_one, le_rfl⟩)
        (Eventually.of_forall fun n ↦ hmem (φ n) 1 ⟨zero_le_one, le_rfl⟩))
  have hlim0_le : Ψ (γ_lim 0) ≤ c :=
    le_of_tendsto h0_lim (Eventually.of_forall fun n ↦ hΨ0_le (φ n))
  have hinv_zero : Tendsto (fun n : ℕ ↦ c - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := c)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hlim1_ge : c ≤ Ψ (γ_lim 1) :=
    le_of_tendsto_of_tendsto hinv_zero h1_lim (Eventually.of_forall fun n ↦ (hgt (φ n)).le)
  rcases lt_or_eq_of_le hlim0_le with hlt | heq
  · have hanti := hΨ.antitone hlim_sol (fun s hs ↦ hLX (hlim_mem s hs)) le_rfl zero_le_one le_rfl
    linarith
  · have hnotA : γ_lim 0 ∉ A := fun hA ↦
      hc_nmem ⟨γ_lim 0, ⟨hA, hlim_mem 0 ⟨le_rfl, zero_le_one⟩⟩, heq⟩
    have hstrict := hΨ.2.2.1 1 zero_lt_one γ_lim hlim_sol (fun s hs ↦ hLX (hlim_mem s hs)) hnotA
    linarith

/-- **Set-valued Benaïm–Hofbauer–Sorin–Davis invariance principle**: if `L` is internally chain
transitive for a Marchaud map `H`, `L ⊆ X`, `Ψ` is a Lyapunov function on `X` relative to `A`,
and `interior (Ψ '' (A ∩ L)) = ∅`, then `Ψ` is constant on `L` and `L ⊆ A`. -/
theorem IsDiffInclusionICT.const_and_subset_of_lyapunov
    {H : E → Set E} (hH : IsMarchaudMap H) {X A L : Set E} {Ψ : E → ℝ}
    (hL : IsDiffInclusionICT H L) (hLX : L ⊆ X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    (hSard : interior (Ψ '' (A ∩ L)) = ∅) :
    (∃ c : ℝ, ∀ x ∈ L, Ψ x = c) ∧ L ⊆ A := by
  have ⟨hne, hcomp, hchain⟩ := hL
  obtain ⟨xMin, hxMin_mem, hxMin⟩ := hcomp.exists_isMinOn hne (hΨ.2.1.mono hLX)
  obtain ⟨xMax, hxMax_mem, hxMax⟩ := hcomp.exists_isMaxOn hne (hΨ.2.1.mono hLX)
  have hconst : ∀ x ∈ L, Ψ x = Ψ xMin := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnot
    -- Step 1: Pick a regular value `c ∈ (Ψ xMin, Ψ xMax) \ Ψ '' (A ∩ L)`.
    have hmin_lt_max : Ψ xMin < Ψ xMax :=
      lt_of_le_of_ne (hxMin hxMax_mem) fun heq ↦
        hx₀_ne (le_antisymm ((hxMax hx₀_mem).trans_eq heq.symm) (hxMin hx₀_mem))
    have hnot_sub : ¬ Set.Ioo (Ψ xMin) (Ψ xMax) ⊆ Ψ '' (A ∩ L) := by
      intro hsub
      have hopen_sub : Set.Ioo (Ψ xMin) (Ψ xMax) ⊆ interior (Ψ '' (A ∩ L)) :=
        interior_maximal hsub isOpen_Ioo
      rw [hSard, subset_empty_iff] at hopen_sub
      obtain ⟨c, hc⟩ := exists_between hmin_lt_max
      have hc_in : c ∈ Set.Ioo (Ψ xMin) (Ψ xMax) := hc
      rw [hopen_sub] at hc_in
      exact hc_in
    rw [Set.not_subset] at hnot_sub
    obtain ⟨c, hc_Ioo, hc_nmem⟩ := hnot_sub
    -- Step 2: Obtain a uniform unit-time drop `c' < c` on `{x ∈ L | Ψ x ≤ c}`.
    obtain ⟨c', hc'_lt, hdrop⟩ := exists_uniform_unit_time_drop hH hcomp hLX hΨ hc_nmem
    -- Step 3: Induct along a tight `(δ / 2, 1)`-chain from `xMin` to `xMax` for a contradiction.
    let ε_gap : ℝ := min (c - Ψ xMin) ((c - c') / 2)
    have hε_gap : 0 < ε_gap := lt_min (sub_pos.mpr hc_Ioo.1) (by linarith)
    have hΨ_unif : UniformContinuousOn Ψ L :=
      hcomp.uniformContinuousOn_of_continuous (hΨ.2.1.mono hLX)
    obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hΨ_unif ε_gap hε_gap
    obtain ⟨k, γ, t, ht_gt, hsol, hmem, hstart, hend, hjump⟩ :=
      hchain (half_pos hδ_pos) zero_lt_one xMin hxMin_mem xMax hxMax_mem
    have hγ0_le : ∀ i : Fin (k + 1), γ i 0 ∈ L ∧ Ψ (γ i 0) ≤ c := fun i ↦ by
      induction i using Fin.induction with
      | zero =>
        have hmem0 : γ 0 0 ∈ L := hmem 0 0 ⟨le_rfl, by linarith [ht_gt 0]⟩
        have hd := hδ_unif (γ 0 0) hmem0 xMin hxMin_mem (hstart.trans_lt (half_lt_self hδ_pos))
        rw [Real.dist_eq] at hd
        exact ⟨hmem0, by linarith [(abs_lt.mp hd).2, min_le_left (c - Ψ xMin) ((c - c') / 2)]⟩
      | succ j ih =>
        have ht1 : 1 ≤ t j.castSucc := (ht_gt j.castSucc).le
        have hdrop_j : Ψ (γ j.castSucc 1) ≤ c' :=
          hdrop (γ j.castSucc) ((hsol j.castSucc).mono zero_le_one ht1)
            (fun s hs ↦ hmem j.castSucc s ⟨hs.1, hs.2.trans ht1⟩) ih.1 ih.2
        have hanti_j : Ψ (γ j.castSucc (t j.castSucc)) ≤ Ψ (γ j.castSucc 1) :=
          hΨ.antitone (hsol j.castSucc) (fun s hs ↦ hLX (hmem j.castSucc s hs))
            zero_le_one ht1 le_rfl
        have hmem_succ0 : γ j.succ 0 ∈ L := hmem j.succ 0 ⟨le_rfl, by linarith [ht_gt j.succ]⟩
        have hmem_cast : γ j.castSucc (t j.castSucc) ∈ L :=
          hmem j.castSucc (t j.castSucc) ⟨by linarith [ht_gt j.castSucc], le_rfl⟩
        have hd := hδ_unif (γ j.succ 0) hmem_succ0 (γ j.castSucc (t j.castSucc)) hmem_cast
          ((dist_comm _ _).trans_lt ((hjump j).trans_lt (half_lt_self hδ_pos)))
        rw [Real.dist_eq] at hd
        exact ⟨hmem_succ0, by linarith [(abs_lt.mp hd).2, min_le_right (c - Ψ xMin) ((c - c') / 2)]⟩
    have ht1_last : 1 ≤ t (Fin.last k) := (ht_gt (Fin.last k)).le
    have hdrop_last : Ψ (γ (Fin.last k) 1) ≤ c' :=
      hdrop (γ (Fin.last k)) ((hsol (Fin.last k)).mono zero_le_one ht1_last)
        (fun s hs ↦ hmem (Fin.last k) s ⟨hs.1, hs.2.trans ht1_last⟩)
        (hγ0_le (Fin.last k)).1 (hγ0_le (Fin.last k)).2
    have hanti_last : Ψ (γ (Fin.last k) (t (Fin.last k))) ≤ Ψ (γ (Fin.last k) 1) :=
      hΨ.antitone (hsol (Fin.last k)) (fun s hs ↦ hLX (hmem (Fin.last k) s hs))
        zero_le_one ht1_last le_rfl
    have hmem_last : γ (Fin.last k) (t (Fin.last k)) ∈ L :=
      hmem (Fin.last k) (t (Fin.last k)) ⟨by linarith [ht_gt (Fin.last k)], le_rfl⟩
    have hd_end := hδ_unif xMax hxMax_mem (γ (Fin.last k) (t (Fin.last k))) hmem_last
      ((dist_comm _ _).trans_lt (hend.trans_lt (half_lt_self hδ_pos)))
    rw [Real.dist_eq] at hd_end
    linarith [(abs_lt.mp hd_end).2, min_le_right (c - Ψ xMin) ((c - c') / 2), hc_Ioo.2]
  -- Step 4: Weak invariance together with constancy of `Ψ` on `L` forces `L ⊆ A`.
  refine ⟨⟨Ψ xMin, hconst⟩, fun x hx ↦ ?_⟩
  obtain ⟨γ, hsol, h0, hmem⟩ :=
    IsDiffInclusionICT.exists_isDiffInclusionSolOn_mem hH hL hx zero_lt_one
  by_contra hxA
  have hnotA : γ 0 ∉ A := h0.symm ▸ hxA
  have hstrict := hΨ.2.2.1 1 zero_lt_one γ hsol (fun s hs ↦ hLX (hmem s hs)) hnotA
  have h0_eq : Ψ (γ 0) = Ψ xMin := hconst (γ 0) (hmem 0 ⟨le_rfl, zero_le_one⟩)
  have h1_eq : Ψ (γ 1) = Ψ xMin := hconst (γ 1) (hmem 1 ⟨zero_le_one, le_rfl⟩)
  linarith

/-- **Perturbed Kushner–Clark Lyapunov convergence**: under perturbed Marchaud inclusion dynamics
with Kushner–Clark noise staying in compact `K ⊆ X`, if `Ψ` is a Lyapunov function on `X` relative
to `A` with `interior (Ψ '' (A ∩ K)) = ∅`, then `Metric.infDist (z k) A → 0` and `Ψ (z k) → c` for
some constant `c : ℝ`. -/
theorem tendsto_infDist_and_value_of_perturbed_lyapunov
    {H : E → Set E} (hH : IsMarchaudMap H) {X A K : Set E} {Ψ : E → ℝ}
    (hK : IsCompact K) (hKX : K ⊆ X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    (hSard : interior (Ψ '' (A ∩ K)) = ∅)
    {z d ζ : ℕ → E} {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0))
    (hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k)) (hzK : ∀ k, z k ∈ K)
    (hd_pert : ∀ k, d k ∈ setValuedEnlargement H (δ k) (z k)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ : IsKushnerClarkNoise η ζ) :
    Tendsto (fun k ↦ Metric.infDist (z k) A) atTop (𝓝 0) ∧
      ∃ c : ℝ, Tendsto (Ψ ∘ z) atTop (𝓝 c) := by
  let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)
  obtain ⟨hL_ne, hLK, _⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_perturbed hH hK hη_pos hη_div hη_zero hstep hzK hd_pert
      hδ_zero hζ
  obtain ⟨hdisc_L, _⟩ :=
    tendsto_infDist_aptOmegaLimit_of_perturbed hH hK hη_pos hη_div hη_zero hstep hzK hd_pert
      hδ_zero hζ
  have hICT : IsDiffInclusionICT H L :=
    aptOmegaLimit_isDiffInclusionICT_of_perturbed hH hK hη_pos hη_div hη_zero hstep hzK hd_pert
      hδ_zero hζ
  have hSard_L : interior (Ψ '' (A ∩ L)) = ∅ := by
    rw [← subset_empty_iff, ← hSard]
    exact interior_mono (image_mono (inter_subset_inter_right A hLK))
  obtain ⟨⟨c, hc⟩, hLA⟩ :=
    hICT.const_and_subset_of_lyapunov hH (hLK.trans hKX) hΨ hSard_L
  have hdisc_A : Tendsto (fun k ↦ Metric.infDist (z k) A) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun _ ↦ Metric.infDist_le_infDist_of_subset hLA hL_ne) hdisc_L
  have hΨ_tendsto : Tendsto (Ψ ∘ z) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hΨ_unif : UniformContinuousOn Ψ K := hK.uniformContinuousOn_of_continuous (hΨ.2.1.mono hKX)
    obtain ⟨ρ, hρ, hρ_unif⟩ := Metric.uniformContinuousOn_iff.mp hΨ_unif ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdisc_L ρ hρ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
    obtain ⟨y, hyL, hy_dist⟩ := (Metric.infDist_lt_iff hL_ne).mp hlt
    have hres := hρ_unif (z k) (hzK k) y (hLK hyL) hy_dist
    rw [hc y hyL] at hres
    simpa only [Function.comp_apply] using hres
  exact ⟨hdisc_A, c, hΨ_tendsto⟩

/-- **Kushner–Yin Cesàro averaged-drift Lyapunov convergence**: under uniformly bounded,
equicontinuous drifts with uniform Cesàro convergence to `H` on compact `K ⊆ X`, diminishing slowly
varying step sizes `η`, Kushner–Clark noise `ζ`, and a Lyapunov function `Ψ` relative to `A` with
`interior (Ψ '' (A ∩ K)) = ∅`, both `Metric.infDist (z k) A → 0` and `Ψ (z k) → c`. -/
theorem tendsto_infDist_and_value_of_cesaro_lyapunov
    {H : E → Set E} (hH : IsMarchaudMap H) {X A K : Set E} {Ψ : E → ℝ}
    (hK : IsCompact K) (hKX : K ⊆ X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    (hSard : interior (Ψ '' (A ∩ K)) = ∅)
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
    Tendsto (fun k ↦ Metric.infDist (z k) A) atTop (𝓝 0) ∧
      ∃ c : ℝ, Tendsto (Ψ ∘ z) atTop (𝓝 c) := by
  obtain ⟨d, ζ', δ, hstep', hd_pert, hδ_zero, hζ'⟩ :=
    exists_perturbed_decomp_of_cesaro hH.nonempty hη_pos hη_zero hη_var hstep hzK hg_bdd
      hg_equi hg_cesaro hζ
  exact tendsto_infDist_and_value_of_perturbed_lyapunov hH hK hKX hΨ hSard hη_pos hη_div hη_zero
    hstep' hzK hd_pert hδ_zero hζ'

end SetValuedBHS

/-! ## Non-Vacuity and Negative Witnesses -/

section Witnesses

private lemma interior_sq_image_singleton_inter_eq_empty (S : Set ℝ) :
    interior ((fun x : ℝ ↦ x ^ 2) '' ({0} ∩ S)) = ∅ := by
  rw [← subset_empty_iff, ← interior_singleton (0 : ℝ)]
  exact interior_mono fun y ⟨x, ⟨hx0, _⟩, hy⟩ ↦ by
    rw [← hy, mem_singleton_iff.mp hx0]
    simp

/-- Concrete positive and negative witnesses on `ℝ` for `ODE.IsDiffInclusionICT` and
`ODE.IsDiffInclusionLyapunov`: for `H x = {x}`, `Ψ x = x ^ 2`, `A = {0}`, and `L = {0}`, `H` is
Marchaud, `Ψ` is a global Lyapunov function relative to `A`, `L` is internally chain transitive with
`interior (Ψ '' (A ∩ L)) = ∅`, whereas `{0, 1}` is not internally chain transitive for `H`. -/
theorem exists_isDiffInclusionICT_and_not :
    let H : ℝ → Set ℝ := fun x ↦ {x}
    let Ψ : ℝ → ℝ := fun x ↦ x ^ 2
    let A : Set ℝ := {0}
    let L : Set ℝ := {0}
    IsMarchaudMap H ∧ IsDiffInclusionLyapunov H A Ψ ∧ IsDiffInclusionICT H L ∧
      interior (Ψ '' (A ∩ L)) = ∅ ∧ ¬ IsDiffInclusionICT H ({0, 1} : Set ℝ) := by
  intro H Ψ A L
  have hH : IsMarchaudMap H := isMarchaudMap_singleton_of_continuous continuous_id
  -- Step 1: Verify `Ψ(x) = x ^ 2` is a global Lyapunov function for `H(x) = {x}` relative to `{0}`.
  have hcons : IsConservativeField Ψ (fun x ↦ {2 * x}) :=
    isConservativeField_of_hasGradientAt (fun x ↦ by
      have hd : HasDerivAt Ψ (2 * x) x := by
        simpa [Ψ] using hasDerivAt_pow 2 x
      simpa using hd.hasGradientAt) (by fun_prop)
  have hLyapOn : IsDiffInclusionLyapunovOn H Set.univ A Ψ := by
    refine isDiffInclusionLyapunovOn_of_integral_dissipation (φ := fun x ↦ 2 * x ^ 2)
      isClosed_singleton (by fun_prop) (by fun_prop) (fun x _ ↦ by positivity)
      (fun x _ hxA ↦ by
        have hx0 : x ≠ 0 := by simpa [A] using hxA
        positivity)
      fun T hT γ hγ _ ↦ ?_
    obtain ⟨v, hv_int, hrep, hae⟩ := hγ
    obtain ⟨M, hlip⟩ :=
      (isDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, hae⟩).lipschitzOnWith_of_isLocallyBounded
        hH.isLocallyBounded hT.le
    have hcont : ContinuousOn γ (Set.Icc 0 T) := hlip.continuousOn
    have hv_eq : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t = -γ t :=
      hae.mono fun t ht ↦ by rw [Set.mem_singleton_iff] at ht; linarith
    have hM_bound : ∃ M₀ : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M₀ := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
      refine ⟨C, ?_⟩
      filter_upwards [hv_eq, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rw [ht, norm_neg]
      have hc := hC (Set.mem_image_of_mem γ htmem)
      rwa [Metric.mem_closedBall, dist_zero_right] at hc
    obtain ⟨_, hrep_Ψ⟩ := hcons.integral_eq_sub hT hM_bound hv_int hrep
      (Eventually.of_forall fun t ↦ Set.mem_singleton (2 * γ t))
    have hcongr_int : (∫ s in (0 : ℝ)..T, inner ℝ (2 * γ s) (v s)) =
        - ∫ s in (0 : ℝ)..T, 2 * (γ s) ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hv_eq
      filter_upwards [hv_eq] with s hs hsmem
      rw [Set.uIoc_of_le hT.le] at hsmem
      rw [hs ⟨hsmem.1.le, hsmem.2⟩, show inner ℝ (2 * γ s) (-γ s) = (-γ s) * (2 * γ s) from rfl]
      ring
    have hT_eq := hrep_Ψ T ⟨hT.le, le_rfl⟩
    rw [hcongr_int] at hT_eq
    linarith
  have hLyap : IsDiffInclusionLyapunov H A Ψ := isDiffInclusionLyapunov_iff_on_univ.mpr hLyapOn
  have hICT : IsDiffInclusionICT H L := isDiffInclusionICT_singleton (by simp [H])
  have hSard : interior (Ψ '' (A ∩ L)) = ∅ := interior_sq_image_singleton_inter_eq_empty L
  -- Step 2: Disprove ICT for `{0, 1}` via connectedness (IVT) on each chain segment.
  have hnotICT : ¬ IsDiffInclusionICT H ({0, 1} : Set ℝ) := by
    intro hbad
    obtain ⟨k, γ, t, ht_gt, hsol, hmem, hstart, hend, hjump⟩ :=
      hbad.2.2 (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one 0 (Or.inl rfl) 1 (Or.inr rfl)
    have hconst_seg : ∀ i : Fin (k + 1), ∀ s ∈ Set.Icc 0 (t i), γ i s = γ i 0 := by
      intro i s hs
      obtain ⟨v, hv_int, hrep, -⟩ := hsol i
      have hcont : ContinuousOn (γ i) (Set.Icc 0 s) :=
        (IsAbsolutelyContinuousOn.continuousOn (by linarith [ht_gt i]) ⟨v, hv_int, hrep⟩).mono
          (Set.Icc_subset_Icc_right hs.2)
      rcases hmem i 0 ⟨le_rfl, by linarith [ht_gt i]⟩ with h0 | h0 <;>
      rcases hmem i s hs with hs' | hs'
      · rw [hs', h0]
      · rw [mem_singleton_iff] at hs'
        obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hs.1 hcont
          (show (1 / 2 : ℝ) ∈ Set.Icc (γ i 0) (γ i s) by rw [h0, hs']; norm_num)
        rcases hmem i u ⟨hu.1, hu.2.trans hs.2⟩ with h | h
        · linarith
        · rw [mem_singleton_iff] at h; linarith
      · rw [mem_singleton_iff] at h0
        obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' hs.1 hcont
          (show (1 / 2 : ℝ) ∈ Set.Icc (γ i s) (γ i 0) by rw [h0, hs']; norm_num)
        rcases hmem i u ⟨hu.1, hu.2.trans hs.2⟩ with h | h
        · linarith
        · rw [mem_singleton_iff] at h; linarith
      · rw [mem_singleton_iff.mp hs', mem_singleton_iff.mp h0]
    have hzero_all : ∀ i : Fin (k + 1), γ i 0 = 0 := fun i ↦ by
      induction i using Fin.induction with
      | zero =>
        have h0_mem : 0 ∈ Set.Icc 0 (t 0) := ⟨le_rfl, by linarith [ht_gt 0]⟩
        rcases hmem 0 0 h0_mem with h0 | h1
        · exact h0
        · rw [mem_singleton_iff.mp h1, Real.dist_eq, sub_zero, abs_one] at hstart; linarith
      | succ j ih =>
        have hti_mem : t j.castSucc ∈ Set.Icc 0 (t j.castSucc) :=
          ⟨by linarith [ht_gt j.castSucc], le_rfl⟩
        have hcast_eq : γ j.castSucc (t j.castSucc) = 0 :=
          (hconst_seg j.castSucc (t j.castSucc) hti_mem).trans ih
        have h0_mem : 0 ∈ Set.Icc 0 (t j.succ) := ⟨le_rfl, by linarith [ht_gt j.succ]⟩
        rcases hmem j.succ 0 h0_mem with h0 | h1
        · exact h0
        · have hj := hjump j
          rw [hcast_eq, mem_singleton_iff.mp h1, Real.dist_eq, zero_sub, abs_neg, abs_one] at hj
          linarith
    have hlast_eq : γ (Fin.last k) (t (Fin.last k)) = 0 :=
      (hconst_seg (Fin.last k) (t (Fin.last k)) ⟨by linarith [ht_gt (Fin.last k)], le_rfl⟩).trans
        (hzero_all (Fin.last k))
    rw [hlast_eq, Real.dist_eq, zero_sub, abs_neg, abs_one] at hend
    linarith
  exact ⟨hH, hLyap, hICT, hSard, hnotICT⟩

private lemma sum_neg_one_pow_Ico (k j : ℕ) :
    ∑ l ∈ Finset.Ico k (k + j), (-1 : ℝ) ^ l = if Even j then 0 else (-1 : ℝ) ^ k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k + (j + 1) = (k + j) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
    rcases Nat.even_or_odd j with hev | hodd
    · have hnot : ¬ Even (j + 1) := fun h ↦ absurd (Nat.even_add_one.mp h) (by simpa using hev)
      rw [ite_eq_left hev, ite_eq_right hnot, zero_add, pow_add, hev.neg_one_pow, mul_one]
    · have hev1 : Even (j + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hodd)
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), ite_eq_left hev1, pow_add,
        hodd.neg_one_pow, mul_neg_one, add_neg_cancel]

/-- Concrete oscillating Cesàro averaged-drift witness on `ℝ`: for `H x = {x}`, `Ψ x = x ^ 2`,
`A = {0}`, `K = Set.Icc (-1) 1`, step sizes `η k = 1 / (k + 1)`, and oscillating drift
`g k x = (1 + (-1 : ℝ) ^ k) * x`, the trajectory `z (k + 1) = z k + η k • (-g k (z k))` stays in
`K`, satisfies all Kushner–Yin Cesàro and Lyapunov hypotheses, has
`IsDiffInclusionICT H (aptOmegaLimit (interpolatedPath η z))`, and converges to `0`. -/
theorem exists_cesaro_perturbed_lyapunov_witness :
    let H : ℝ → Set ℝ := fun x ↦ {x}
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let g : ℕ → ℝ → ℝ := fun k x ↦ (1 + (-1 : ℝ) ^ k) * x
    let z : ℕ → ℝ := Nat.rec 1 fun k prev ↦ prev + η k • (-g k prev)
    z 0 = 1 ∧ (∀ k, z k ∈ K) ∧ IsDiffInclusionICT H
      (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z)) ∧
      Tendsto z atTop (𝓝 0) := by
  intro H K η g z
  let Ψ : ℝ → ℝ := fun x ↦ x ^ 2
  let A : Set ℝ := {0}
  obtain ⟨hH, hLyap, _, _, _⟩ := exists_isDiffInclusionICT_and_not
  -- Step 1: Verify step-size positivity, divergence, convergence to `0`, and slow variation.
  have hη_rm := isRobbinsMonroStepSize_one_div_succ
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_div : ¬ Summable η := hη_rm.not_summable
  have hη_zero : Tendsto η atTop (𝓝 0) := hη_rm.tendsto_zero
  have hη_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      stepClock η j ≤ stepClock η k + Δ → |η j - η k| ≤ ε * η k := fun ε hε ↦ by
    refine ⟨ε, hε, 0, fun k _ j hkj hclk ↦ ?_⟩
    have hanti : ∀ l ∈ Finset.Ico k j, η j ≤ η l := fun l hl ↦ by
      dsimp only [η]
      exact one_div_le_one_div_of_le (by positivity)
        (by gcongr; exact (Finset.mem_Ico.mp hl).2.le)
    have hsum_ge : ((j - k : ℕ) : ℝ) * η j ≤ stepClock η j - stepClock η k := by
      rw [stepClock_sub_of_le hkj]
      calc ((j - k : ℕ) : ℝ) * η j = ∑ _l ∈ Finset.Ico k j, η j := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ l ∈ Finset.Ico k j, η l := Finset.sum_le_sum hanti
    have hdiff_le : ((j - k : ℕ) : ℝ) * η j ≤ ε := by linarith
    have hη_le : η j ≤ η k := by
      dsimp only [η]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [abs_of_nonpos (sub_nonpos.mpr hη_le), neg_sub]
    have heq : η k - η j = (((j - k : ℕ) : ℝ) * η j) * η k := by
      dsimp only [η]
      rw [Nat.cast_sub hkj]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiff_le (hη_pos k).le
  -- Step 2: Verify compact invariance `z k ∈ [-1, 1]` for all `k`.
  have hpow_bounds : ∀ k : ℕ, -1 ≤ (-1 : ℝ) ^ k ∧ (-1 : ℝ) ^ k ≤ 1 := fun k ↦ by
    rcases Nat.even_or_odd k with hev | hodd <;>
      [rw [hev.neg_one_pow]; rw [hodd.neg_one_pow]] <;> constructor <;> norm_num
  have hpow_abs : ∀ k : ℕ, |1 + (-1 : ℝ) ^ k| ≤ 2 := fun k ↦ by
    obtain ⟨hl, hu⟩ := hpow_bounds k
    rw [abs_le]
    constructor <;> linarith
  have hzK : ∀ k, z k ∈ K := fun k ↦ by
    induction k with
    | zero => norm_num [z, K]
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num [z, η, g, K]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        obtain ⟨hl, hu⟩ := hpow_bounds k
        have hcoef_nn : 0 ≤ 1 - (1 + (-1 : ℝ) ^ k) / ((k : ℝ) + 1) := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hcoef_le : 1 - (1 + (-1 : ℝ) ^ k) / ((k : ℝ) + 1) ≤ 1 := by
          rw [sub_le_self_iff]
          exact div_nonneg (by linarith) (by positivity)
        have hrec_eq : z (k + 1) = (1 - (1 + (-1 : ℝ) ^ k) / ((k : ℝ) + 1)) * z k := by
          change z k + η k • (-g k (z k)) = _
          dsimp only [η, g, smul_eq_mul]
          ring
        rw [hrec_eq]
        exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩
  have hstep : ∀ k, z (k + 1) = z k + η k • (-g k (z k) + 0) := fun k ↦ by
    change z k + η k • (-g k (z k)) = _
    simp
  -- Step 3: Verify uniform boundedness, equicontinuity, and uniform Cesàro averaging of `g`.
  have hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g := by
    refine ⟨2, fun k x hx ↦ ?_⟩
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hpow_abs k, abs_nonneg (1 + (-1 : ℝ) ^ k), abs_nonneg x]
  have hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (g k x) (g k y) < ε := fun ε hε ↦ by
    refine ⟨ε / 3, by positivity, fun k x _ y _ hxy ↦ ?_⟩
    rw [Real.dist_eq, show g k x - g k y = (1 + (-1 : ℝ) ^ k) * (x - y) by dsimp only [g]; ring,
      abs_mul]
    rw [Real.dist_eq] at hxy
    nlinarith [hpow_abs k, abs_nonneg (x - y)]
  have hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (H x) < ε := fun ε hε ↦ by
    refine ⟨Nat.ceil (1 / ε) + 1, 0, fun k _ j hj x hx ↦ ?_⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have : 1 ≤ j := le_trans (Nat.le_add_left 1 _) hj
      exact Nat.cast_pos.mpr this
    have hj_gt : 1 / ε < (j : ℝ) := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hsum_g : (j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x =
        x + ((j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), (-1 : ℝ) ^ l) * x := by
      have heq : ∑ l ∈ Finset.Ico k (k + j), g l x =
          ((j : ℝ) + ∑ l ∈ Finset.Ico k (k + j), (-1 : ℝ) ^ l) * x := by
        calc ∑ l ∈ Finset.Ico k (k + j), (1 + (-1 : ℝ) ^ l) * x
            = (∑ l ∈ Finset.Ico k (k + j), (1 + (-1 : ℝ) ^ l)) * x := (Finset.sum_mul _ _ _).symm
          _ = ((j : ℝ) + ∑ l ∈ Finset.Ico k (k + j), (-1 : ℝ) ^ l) * x := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
                nsmul_eq_mul, mul_one]
      rw [smul_eq_mul, heq, add_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hj_pos.ne', one_mul,
        mul_assoc]
    have hsum_alt : |∑ l ∈ Finset.Ico k (k + j), (-1 : ℝ) ^ l| ≤ 1 := by
      rw [sum_neg_one_pow_Ico]
      split_ifs
      · norm_num
      · simp
    have hdist_x : dist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) x < ε := by
      rw [hsum_g, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hj_pos.le)]
      have h1 : (j : ℝ)⁻¹ < ε := by rw [inv_lt_comm₀ hj_pos hε, ← one_div]; exact hj_gt
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      calc (j : ℝ)⁻¹ * |∑ l ∈ Finset.Ico k (k + j), (-1 : ℝ) ^ l| * |x|
          ≤ (j : ℝ)⁻¹ * 1 * 1 := by gcongr
        _ = (j : ℝ)⁻¹ := by ring
        _ < ε := h1
    rw [Metric.infDist_lt_iff (Set.singleton_nonempty x)]
    exact ⟨x, Set.mem_singleton x, hdist_x⟩
  -- Step 4: Conclude ICT of the ω-limit set and convergence `z k → 0`.
  have hζ : IsKushnerClarkNoise η (fun _ ↦ (0 : ℝ)) :=
    isKushnerClarkNoise_of_tendsto_zero (fun k ↦ (hη_pos k).le) tendsto_const_nhds
  have hICT := aptOmegaLimit_isDiffInclusionICT_of_cesaro_perturbed hH isCompact_Icc hη_pos hη_div
    hη_zero hη_var hstep hzK hg_bdd hg_equi hg_cesaro hζ
  have hSard : interior (Ψ '' (A ∩ K)) = ∅ := interior_sq_image_singleton_inter_eq_empty K
  obtain ⟨hdist, -⟩ := tendsto_infDist_and_value_of_cesaro_lyapunov hH isCompact_Icc (subset_univ K)
    (hLyap.isDiffInclusionLyapunovOn Set.univ) hSard hη_pos hη_div hη_zero hη_var hstep hzK
    hg_bdd hg_equi hg_cesaro hζ
  have htend0 : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hdist.congr fun k ↦ by simp [Metric.infDist_singleton]
  exact ⟨rfl, hzK, hICT, htend0⟩

end Witnesses

end ODE
