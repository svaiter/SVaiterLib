/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/ODE/InclusionLaSalle.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/ODE/InclusionLaSalle.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.ODE.DifferentialInclusion
public import SVaiterLib.PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import SVaiterLib.PaperLib.Analysis.ODE.PerturbedInclusion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Conservative Steepest-Descent Inclusions, Nonsmooth LaSalle Invariance, and PL Decay

This module develops global existence, exact energy dissipation, nonsmooth LaSalle invariance
convergence, and Polyak–Łojasiewicz exponential decay for steepest-descent differential inclusions
$\dot{\gamma}(t) \in -\alpha G(\gamma(t))$ driven by conservative set-valued fields on real Hilbert
spaces (following Filippov 1988, Clarke 1983, Shevitz–Paden 1994, and Bolte–Pauwels 2021):

1. **Marchaud closure rules** (`ODE.IsLocallyBoundedSetValued.smul`, `ODE.IsMarchaudMap.smul`,
   `ODE.IsMarchaudMap.neg`, `ODE.IsMarchaudMap.comp_continuous`, `ODE.IsMarchaudMap.add`): closure
   of locally bounded and Marchaud set-valued maps under scalar multiplication, negation,
   continuous precomposition, and Minkowski addition on proper spaces.
2. **Scaled conservative steepest-descent dissipation**
   (`ODE.intervalIntegrable_norm_deriv_sq_of_isDiffInclusionSolOn`,
   `ODE.energy_sub_eq_neg_inv_smul_integral_norm_sq`,
   `ODE.IsDiffInclusionSol.energy_sub_eq_neg_inv_smul_integral_norm_sq`,
   `ODE.antitoneOn_comp_of_isConservativeField_on`, `ODE.antitoneOn_comp_of_isConservativeField`,
   `ODE.le_init_of_isConservativeField`): exact integral identity
   $V(\gamma(b)) - V(\gamma(a)) = -\alpha^{-1} \int_a^b \|\dot{\gamma}(s)\|^2\,ds$ along solutions
   of $\dot{\gamma} \in -\alpha G(\gamma)$ and monotonic sublevel invariance.
3. **Global existence via compact sublevel trapping**
   (`ODE.exists_isDiffInclusionSol_of_isMarchaudMap_of_isCompact_sublevel`): global forward
   existence and sublevel invariance on finite-dimensional real Hilbert spaces via continuous
   radial retraction, bounded Filippov existence, and first-exit energy contradiction.
4. **Nonsmooth LaSalle invariance convergence**
   (`ODE.IsDiffInclusionSol.lipschitzOnWith_Ici_of_mem_isCompact`,
   `ODE.tendsto_of_isConservativeField_unique_zero`,
   `ODE.exists_isDiffInclusionSol_and_tendsto_of_isCompact_sublevel`): asymptotic convergence
   $\gamma(t) \to x^\star$ for precompact trajectories when $x^\star$ is the unique point in $K$
   with $0 \in G(y)$, proved via diagonal Arzelà–Ascoli limit-curve extraction and zero-dissipation
   arrest under standard Lean axioms.
5. **Polyak–Łojasiewicz exponential decay and sharpness witnesses**
   (`ODE.le_exp_mul_of_isConservativeField_pl`, `ODE.tendsto_comp_of_isConservativeField_pl`,
   `ODE.isConservativeField_abs_sub_setValuedSgn`, `ODE.isConservativeField_abs_setValuedSgn`,
   `ODE.exists_isDiffInclusionSol_setValuedSgn_and_tendsto_zero`,
   `ODE.exists_isDiffInclusionSol_pl_decay_witness`,
   `ODE.exists_isDiffInclusionSol_plateau_not_tendsto_zero`): global exponential energy decay
   $V(\gamma(t)) - V(x^\star) \le e^{-2\alpha\mu t}(V(\gamma(0)) - V(x^\star))$ under a set-valued
   Polyak–Łojasiewicz inequality, nonsmooth Filippov signum convergence to $0$, quadratic PL
   witness, and a flat-plateau sharpness counterexample refuting convergence to $0$ without
   uniqueness of $0 \in G(y)$.

## Main declarations

- `ODE.IsLocallyBoundedSetValued.smul`, `ODE.IsMarchaudMap.smul`, `ODE.IsMarchaudMap.neg`,
  `ODE.IsMarchaudMap.comp_continuous`, `ODE.IsMarchaudMap.add`: closure properties for locally
  bounded and Marchaud set-valued maps.
- `ODE.intervalIntegrable_norm_deriv_sq_of_isDiffInclusionSolOn`,
  `ODE.energy_sub_eq_neg_inv_smul_integral_norm_sq`,
  `ODE.IsDiffInclusionSol.energy_sub_eq_neg_inv_smul_integral_norm_sq`: exact squared-speed energy
  dissipation along scaled conservative steepest-descent inclusions.
- `ODE.antitoneOn_comp_of_isConservativeField_on`, `ODE.antitoneOn_comp_of_isConservativeField`,
  `ODE.le_init_of_isConservativeField`: monotonic energy decay and sublevel trapping.
- `ODE.exists_isDiffInclusionSol_of_isMarchaudMap_of_isCompact_sublevel`: global existence from
  compact initial sublevel sets.
- `ODE.IsDiffInclusionSol.lipschitzOnWith_Ici_of_mem_isCompact`,
  `ODE.tendsto_of_isConservativeField_unique_zero`,
  `ODE.exists_isDiffInclusionSol_and_tendsto_of_isCompact_sublevel`: nonsmooth LaSalle convergence
  under unique equilibrium in a compact trapping set.
- `ODE.le_exp_mul_of_isConservativeField_pl`, `ODE.tendsto_comp_of_isConservativeField_pl`:
  exponential energy decay under the set-valued Polyak–Łojasiewicz condition.
- `ODE.isConservativeField_abs_sub_setValuedSgn`, `ODE.isConservativeField_abs_setValuedSgn`,
  `ODE.exists_isDiffInclusionSol_setValuedSgn_and_tendsto_zero`,
  `ODE.exists_isDiffInclusionSol_pl_decay_witness`,
  `ODE.exists_isDiffInclusionSol_plateau_not_tendsto_zero`: Filippov signum conservative fields,
  non-vacuity witnesses, and uniqueness-sharpness counterexample.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## 1. Marchaud Set-Valued Closure Operations -/

section MarchaudClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise scalar multiplication by `c : ℝ` preserves `ODE.IsLocallyBoundedSetValued`. -/
theorem IsLocallyBoundedSetValued.smul {G : E → Set E}
    (hG : IsLocallyBoundedSetValued G) (c : ℝ) :
    IsLocallyBoundedSetValued (fun x ↦ c • G x) := by
  rw [isLocallyBoundedSetValued_iff] at hG ⊢
  intro x
  obtain ⟨U, hU, M, hM⟩ := hG x
  refine ⟨U, hU, |c| * max 0 M, fun y hy v hv ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hM y hy w hw).trans (le_max_right _ _)) (abs_nonneg c)

/-- Pointwise scalar multiplication by `c : ℝ` preserves `ODE.IsMarchaudMap`. -/
theorem IsMarchaudMap.smul {G : E → Set E} (hG : IsMarchaudMap G) (c : ℝ) :
    IsMarchaudMap (fun x ↦ c • G x) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun x ↦ (hG.nonempty x).smul_set, fun x ↦ (hG.convex x).smul c, ?_,
    hG.isLocallyBounded.smul c⟩
  rw [hasClosedGraphSetValued_iff]
  by_cases hc : c = 0
  · subst hc
    have heq : {p : E × E | p.2 ∈ (0 : ℝ) • G p.1} = {p : E × E | p.2 = 0} := by
      ext ⟨x, v⟩
      obtain ⟨w, hw⟩ := hG.nonempty x
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set, zero_smul]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨w, hw, h.symm⟩⟩
    rw [heq]
    exact isClosed_eq continuous_snd continuous_const
  · have hcont : Continuous (fun p : E × E ↦ (p.1, c⁻¹ • p.2)) :=
      continuous_fst.prodMk (continuous_const.smul continuous_snd)
    have heq : {p : E × E | p.2 ∈ c • G p.1} =
        (fun p : E × E ↦ (p.1, c⁻¹ • p.2)) ⁻¹' {q : E × E | q.2 ∈ G q.1} := by
      ext ⟨x, v⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_smul_set]
      exact ⟨fun ⟨w, hw, hwv⟩ ↦ by simpa [← hwv, inv_smul_smul₀ hc] using hw,
        fun h ↦ ⟨c⁻¹ • v, h, smul_inv_smul₀ hc v⟩⟩
    rw [heq]
    exact (hasClosedGraphSetValued_iff.mp hG.hasClosedGraph).preimage hcont

/-- Pointwise negation preserves `ODE.IsMarchaudMap`. -/
theorem IsMarchaudMap.neg {G : E → Set E} (hG : IsMarchaudMap G) :
    IsMarchaudMap (fun x ↦ -G x) := by
  have heq : (fun x ↦ -G x) = (fun x ↦ (-1 : ℝ) • G x) := by
    funext x; ext v
    simp only [Set.mem_neg, Set.mem_smul_set, neg_one_smul]
    exact ⟨fun h ↦ ⟨-v, h, neg_neg v⟩, fun ⟨w, hw, hwv⟩ ↦ by simpa [← hwv] using hw⟩
  rw [heq]
  exact hG.smul (-1)

/-- Precomposing a Marchaud set-valued map with a continuous map `φ : E → E` yields a Marchaud map.
-/
theorem IsMarchaudMap.comp_continuous {G : E → Set E} (hG : IsMarchaudMap G)
    {φ : E → E} (hφ : Continuous φ) :
    IsMarchaudMap (fun x ↦ G (φ x)) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun x ↦ hG.nonempty (φ x), fun x ↦ hG.convex (φ x), ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff]
    exact (hasClosedGraphSetValued_iff.mp hG.hasClosedGraph).preimage
      ((hφ.comp continuous_fst).prodMk continuous_snd)
  · rw [isLocallyBoundedSetValued_iff]
    intro x
    obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedSetValued_iff.mp hG.isLocallyBounded (φ x)
    exact ⟨φ ⁻¹' U, hφ.continuousAt.preimage_mem_nhds hU, M, fun y hy v hv ↦ hM (φ y) hy v hv⟩

/-- On a proper real normed space, pointwise Minkowski addition preserves `ODE.IsMarchaudMap`. -/
theorem IsMarchaudMap.add [ProperSpace E] {G₁ G₂ : E → Set E}
    (h₁ : IsMarchaudMap G₁) (h₂ : IsMarchaudMap G₂) :
    IsMarchaudMap (fun x ↦ G₁ x + G₂ x) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun x ↦ (h₁.nonempty x).add (h₂.nonempty x),
    fun x ↦ (h₁.convex x).add (h₂.convex x), ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff]
    refine IsSeqClosed.isClosed fun ps p hps_mem hps_lim ↦ ?_
    have hx_lim : Tendsto (fun n ↦ (ps n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto
      |>.comp hps_lim
    have hv_lim : Tendsto (fun n ↦ (ps n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto
      |>.comp hps_lim
    have hmem_n : ∀ n, ∃ u ∈ G₁ (ps n).1, ∃ w ∈ G₂ (ps n).1, u + w = (ps n).2 := fun n ↦
      Set.mem_add.mp (hps_mem n)
    choose us hus ws hws huw using hmem_n
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := isLocallyBoundedSetValued_iff.mp h₁.isLocallyBounded p.1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hU₁)
    have hus_ball : ∀ k : ℕ, us (k + N) ∈ closedBall (0 : E) M₁ := fun k ↦ by
      simpa [mem_closedBall, dist_zero_right] using
        hM₁ _ (hN (k + N) (Nat.le_add_left N k)) _ (hus (k + N))
    obtain ⟨u, _, φ, hφ_mono, hu_lim⟩ := (isCompact_closedBall (0 : E) M₁).tendsto_subseq hus_ball
    have hidx : Tendsto (fun k ↦ φ k + N) atTop atTop :=
      (StrictMono.tendsto_atTop fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) N)
    have hu_mem : u ∈ G₁ p.1 :=
      h₁.hasClosedGraph.mem_of_tendsto (hx_lim.comp hidx) hu_lim fun k ↦ hus (φ k + N)
    have hw_lim : Tendsto (fun k ↦ ws (φ k + N)) atTop (𝓝 (p.2 - u)) := by
      have heq : (fun k ↦ ws (φ k + N)) = fun k ↦ (ps (φ k + N)).2 - us (φ k + N) := by
        ext k; exact eq_sub_of_add_eq' (huw (φ k + N))
      rw [heq]
      exact (hv_lim.comp hidx).sub hu_lim
    have hw_mem : p.2 - u ∈ G₂ p.1 :=
      h₂.hasClosedGraph.mem_of_tendsto (hx_lim.comp hidx) hw_lim fun k ↦ hws (φ k + N)
    exact Set.mem_add.mpr ⟨u, hu_mem, p.2 - u, hw_mem, add_sub_cancel u p.2⟩
  · rw [isLocallyBoundedSetValued_iff]
    intro x
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := isLocallyBoundedSetValued_iff.mp h₁.isLocallyBounded x
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := isLocallyBoundedSetValued_iff.mp h₂.isLocallyBounded x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, M₁ + M₂, fun y ⟨hy₁, hy₂⟩ v hv ↦ ?_⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_add.mp hv
    exact (norm_add_le u w).trans (add_le_add (hM₁ y hy₁ u hu) (hM₂ y hy₂ w hw))

end MarchaudClosure

/-! ## 2. Scaled Conservative Steepest-Descent Dissipation -/

section ConservativeDissipation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ae_bounded_and_selector_of_isDiffInclusionSolOn
    {G : H → Set H} {α T : ℝ} {γ v : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hα : 0 < α) (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -v t ∈ α • G (γ t)) :
    (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -(α⁻¹ • v t) ∈ G (γ t) := by
  have hcont : ContinuousOn γ (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT ⟨v, hv, hrep⟩
  obtain ⟨M, _, hM⟩ := (hG.smul α).exists_bound_on_isCompact
    (isCompact_Icc.image_of_continuousOn hcont)
  refine ⟨⟨M, ?_⟩, ?_⟩
  · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    rw [← norm_neg]
    exact hM (γ t) (Set.mem_image_of_mem γ htmem) (-v t) ht
  · filter_upwards [hae] with t ht
    obtain ⟨ξ, hξ, hξ_eq⟩ := Set.mem_smul_set.mp ht
    have heq : -(α⁻¹ • v t) = ξ := by
      calc -(α⁻¹ • v t) = α⁻¹ • (-v t) := (smul_neg α⁻¹ (v t)).symm
        _ = α⁻¹ • (α • ξ) := by rw [← hξ_eq]
        _ = ξ := inv_smul_smul₀ hα.ne' ξ
    rwa [heq]

/-- Along any finite-horizon steepest-descent solution of $\dot{\gamma} \in -\alpha G(\gamma)$ on
a complete real Hilbert space with locally bounded conservative field `G`, the squared speed
`s ↦ ‖deriv γ s‖ ^ 2` is interval-integrable on every subinterval `[a, b] ⊆ [0, T]`. -/
theorem intervalIntegrable_norm_deriv_sq_of_isDiffInclusionSolOn [CompleteSpace H]
    {V : H → ℝ} {G : H → Set H} {α T a b : ℝ} {γ : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (hγ : IsDiffInclusionSolOn (fun x ↦ α • G x) T γ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    IntervalIntegrable (fun s ↦ ‖deriv γ s‖ ^ 2) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hT : 0 < T := ha.trans_lt (hlt.trans_le hbT)
    obtain ⟨v, hv, hrep, hae⟩ := isDiffInclusionSolOn_iff.mp hγ
    obtain ⟨hM, hd⟩ := ae_bounded_and_selector_of_isDiffInclusionSolOn hG hα hT.le hv hrep hae
    obtain ⟨hint, _⟩ := hG_cons.integral_eq_sub hT hM hv hrep hd
    have hsub : Set.uIcc a b ⊆ Set.uIcc 0 T := by
      rw [uIcc_of_le hab, uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc ha hbT
    have hint_ab := (hint.mono_set hsub).const_mul (-α)
    refine hint_ab.congr_ae ?_
    have hae_d := IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep
    rw [ae_restrict_iff' measurableSet_Icc] at hae_d
    rw [uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hae_d] with s hs hsmem
    have hsIcc : s ∈ Set.Icc 0 T := ⟨ha.trans hsmem.1.le, hsmem.2.trans hbT⟩
    rw [(hs hsIcc).deriv, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hα.ne']

/-- **Exact conservative steepest-descent energy-dissipation identity** on `[0, T]`: for any
solution `γ` of $\dot{\gamma} \in -\alpha G(\gamma)$ with `0 < α` and `0 ≤ a ≤ b ≤ T`,
`V (γ b) - V (γ a) = -(1 / α) * ∫ s in a..b, ‖deriv γ s‖ ^ 2`. -/
theorem energy_sub_eq_neg_inv_smul_integral_norm_sq [CompleteSpace H]
    {V : H → ℝ} {G : H → Set H} {α T a b : ℝ} {γ : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (hγ : IsDiffInclusionSolOn (fun x ↦ α • G x) T γ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    V (γ b) - V (γ a) = -(1 / α) * ∫ s in a..b, ‖deriv γ s‖ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hT : 0 < T := ha.trans_lt (hlt.trans_le hbT)
    obtain ⟨v, hv, hrep, hae⟩ := isDiffInclusionSolOn_iff.mp hγ
    obtain ⟨hM, hd⟩ := ae_bounded_and_selector_of_isDiffInclusionSolOn hG hα hT.le hv hrep hae
    obtain ⟨hint, hV_rep⟩ := hG_cons.integral_eq_sub hT hM hv hrep hd
    have ha_mem : a ∈ Set.Icc 0 T := ⟨ha, hab.trans hbT⟩
    have hb_mem : b ∈ Set.Icc 0 T := ⟨ha.trans hab, hbT⟩
    have hint_0a : IntervalIntegrable (fun s ↦ ⟪-(α⁻¹ • v s), v s⟫_ℝ) volume 0 a :=
      hint.mono_set (by
        rw [uIcc_of_le ha, uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_right ha_mem.2)
    have hint_ab : IntervalIntegrable (fun s ↦ ⟪-(α⁻¹ • v s), v s⟫_ℝ) volume a b :=
      hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc ha hbT)
    have hdiff : V (γ b) - V (γ a) = ∫ s in a..b, ⟪-(α⁻¹ • v s), v s⟫_ℝ := by
      have hsum := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
      linarith [hV_rep a ha_mem, hV_rep b hb_mem]
    rw [hdiff]
    have hcongr : ∫ s in a..b, ⟪-(α⁻¹ • v s), v s⟫_ℝ =
        ∫ s in a..b, -(1 / α) * ‖deriv γ s‖ ^ 2 := by
      have hae_d := IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep
      rw [ae_restrict_iff' measurableSet_Icc] at hae_d
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_d] with s hs hsmem
      rw [uIoc_of_le hab] at hsmem
      have hsIcc : s ∈ Set.Icc 0 T := ⟨ha.trans hsmem.1.le, hsmem.2.trans hbT⟩
      rw [(hs hsIcc).deriv, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        one_div]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]

/-- Global version of `ODE.energy_sub_eq_neg_inv_smul_integral_norm_sq` along any global forward
solution `γ` of $\dot{\gamma} \in -\alpha G(\gamma)$ for `0 ≤ a ≤ b`. -/
theorem IsDiffInclusionSol.energy_sub_eq_neg_inv_smul_integral_norm_sq [CompleteSpace H]
    {V : H → ℝ} {G : H → Set H} {α a b : ℝ} {γ : ℝ → H}
    (hγ : IsDiffInclusionSol (fun x ↦ α • G x) γ)
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    V (γ b) - V (γ a) = -(1 / α) * ∫ s in a..b, ‖deriv γ s‖ ^ 2 :=
  ODE.energy_sub_eq_neg_inv_smul_integral_norm_sq hG hG_cons hα
    (isDiffInclusionSolOn_iff.mpr ((isDiffInclusionSol_iff.mp hγ).2 (b + 1) (by linarith)))
    ha hab (by linarith)

/-- Along any finite-horizon conservative steepest-descent solution on `[0, T]`, `V ∘ γ` is
antitone on `Set.Icc 0 T`. -/
theorem antitoneOn_comp_of_isConservativeField_on [CompleteSpace H]
    {V : H → ℝ} {G : H → Set H} {α T : ℝ} {γ : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (hγ : IsDiffInclusionSolOn (fun x ↦ α • G x) T γ) :
    AntitoneOn (V ∘ γ) (Set.Icc 0 T) := by
  intro a ha b hb hab
  have hsub := energy_sub_eq_neg_inv_smul_integral_norm_sq hG hG_cons hα hγ ha.1 hab hb.2
  have hint_nn : 0 ≤ ∫ s in a..b, ‖deriv γ s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hnonpos : -(1 / α) * ∫ s in a..b, ‖deriv γ s‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr hα.le)) hint_nn
  dsimp only [Function.comp_apply]
  linarith

/-- Along any global conservative steepest-descent solution of $\dot{\gamma} \in -\alpha G(\gamma)$,
the objective composition `V ∘ γ` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_comp_of_isConservativeField [CompleteSpace H]
    {V : H → ℝ} {G : H → Set H} {α : ℝ} {γ : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (hγ : IsDiffInclusionSol (fun x ↦ α • G x) γ) :
    AntitoneOn (V ∘ γ) (Set.Ici 0) := by
  intro a ha b _ hab
  have hsub := hγ.energy_sub_eq_neg_inv_smul_integral_norm_sq hG hG_cons hα ha hab
  have hint_nn : 0 ≤ ∫ s in a..b, ‖deriv γ s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hnonpos : -(1 / α) * ∫ s in a..b, ‖deriv γ s‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr hα.le)) hint_nn
  dsimp only [Function.comp_apply]
  linarith

/-- Forward sublevel invariance `V (γ t) ≤ V (γ 0)` (`t ≥ 0`) along any global conservative
steepest-descent solution. -/
theorem le_init_of_isConservativeField [CompleteSpace H]
    {V : H → ℝ} {G : H → Set H} {α : ℝ} {γ : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (hγ : IsDiffInclusionSol (fun x ↦ α • G x) γ) :
    ∀ t ≥ 0, V (γ t) ≤ V (γ 0) := fun _ ht ↦
  antitoneOn_comp_of_isConservativeField hG hG_cons hα hγ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

end ConservativeDissipation

/-! ## 3. Global Existence via Compact Sublevel Trapping -/

section GlobalExistence

private noncomputable def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma radialRetract_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialRetract R x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma radialRetract_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x : E) : radialRetract R x ∈ Metric.closedBall (0 : E) R := by
  dsimp only [radialRetract]
  split_ifs with hx
  · simpa [mem_closedBall, dist_zero_right] using hx
  · have hx_pos : 0 < ‖x‖ := hR.trans (not_le.mp hx)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hx_pos), div_mul_cancel₀ R hx_pos.ne']

private lemma continuous_radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) : Continuous (radialRetract R : E → E) := by
  let S₁ : Set E := {x : E | ‖x‖ ≤ R}
  let S₂ : Set E := {x : E | R ≤ ‖x‖}
  have hS₁_closed : IsClosed S₁ := isClosed_le continuous_norm continuous_const
  have hS₂_closed : IsClosed S₂ := isClosed_le continuous_const continuous_norm
  have hunion : S₁ ∪ S₂ = Set.univ := by
    ext x; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total ‖x‖ R
  have hcont₁ : ContinuousOn (radialRetract R : E → E) S₁ :=
    continuousOn_id.congr fun x hx ↦ radialRetract_of_norm_le hx
  have hcont₂ : ContinuousOn (radialRetract R : E → E) S₂ := by
    have hform : ContinuousOn (fun x : E ↦ (R / ‖x‖) • x) S₂ :=
      (continuousOn_const.div continuous_norm.continuousOn
        fun x hx ↦ (hR.trans_le hx).ne').smul continuousOn_id
    refine hform.congr fun x hx ↦ ?_
    dsimp only [radialRetract]
    split_ifs with hle
    · have heq : ‖x‖ = R := le_antisymm hle hx
      rw [heq, div_self hR.ne', one_smul]
    · rfl
  rw [← continuousOn_univ, ← hunion]
  exact ContinuousOn.union_of_isClosed hcont₁ hcont₂ hS₁_closed hS₂_closed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Global existence and sublevel trapping for conservative Marchaud steepest-descent
inclusions**: if `G : H → Set H` is a Marchaud conservative field for `V : H → ℝ` on a
finite-dimensional real Hilbert space `H`, `0 < α`, and the initial sublevel set
`{x : H | V x ≤ V x₀}` is compact, then there exists a global forward solution `γ : ℝ → H` of
$\dot{\gamma}(t) \in -\alpha G(\gamma(t))$ starting at `γ 0 = x₀` such that `V (γ t) ≤ V x₀` for
all `t ≥ 0`. -/
theorem exists_isDiffInclusionSol_of_isMarchaudMap_of_isCompact_sublevel
    {V : H → ℝ} {G : H → Set H} {α : ℝ}
    (hG : IsMarchaudMap G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (x₀ : H) (hK : IsCompact {x : H | V x ≤ V x₀}) :
    ∃ γ : ℝ → H, γ 0 = x₀ ∧ IsDiffInclusionSol (fun x ↦ α • G x) γ ∧
      ∀ t ≥ 0, V (γ t) ≤ V x₀ := by
  obtain ⟨R₀, hR₀_sub⟩ := hK.isBounded.subset_ball (0 : H)
  set R : ℝ := max 1 (max R₀ (‖x₀‖ + 1))
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hx₀_lt : ‖x₀‖ < R :=
    (lt_add_one ‖x₀‖).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hsub_lt : ∀ y : H, V y ≤ V x₀ → ‖y‖ < R := fun y hy ↦ by
    have hy_ball : y ∈ Metric.ball (0 : H) R₀ := hR₀_sub hy
    rw [mem_ball, dist_zero_right] at hy_ball
    exact hy_ball.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  let K_map : H → Set H := fun x ↦ -(α • G (radialRetract R x))
  have hK_mar : IsMarchaudMap K_map :=
    ((hG.comp_continuous (continuous_radialRetract hR_pos)).smul α).neg
  obtain ⟨M, hM0, hM⟩ :=
    (hG.smul α).isLocallyBounded.exists_bound_on_isCompact (isCompact_closedBall (0 : H) R)
  have hK_bdd : ∀ x : H, ∀ w ∈ K_map x, ‖w‖ ≤ M := fun x w hw ↦ by
    rw [← norm_neg]
    exact hM (radialRetract R x) (radialRetract_mem_closedBall hR_pos x) (-w)
      (Set.mem_neg.mp hw)
  obtain ⟨γ, hγ0, hγ_nonaut⟩ := exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : H →L[ℝ] H) hK_mar hM0 hK_bdd (t₀ := 0) (g := fun _ ↦ 0)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Filter.Eventually.of_forall fun _ ↦ by simp⟩) x₀
  have hγ_ret : IsDiffInclusionSol (fun x ↦ α • G (radialRetract R x)) γ := by
    rw [isDiffInclusionSol_iff_isNonautDiffInclusionSolFrom]
    refine hγ_nonaut.mono_field fun _ _ x y hy ↦ ?_
    obtain ⟨w, hw, rfl⟩ := hy
    simpa [K_map] using hw
  have hγ_cont : ContinuousOn γ (Set.Ici 0) := (isDiffInclusionSol_iff.mp hγ_ret).1
  have htrap : ∀ t ≥ 0, ‖γ t‖ < R := by
    intro t₁ ht₁
    by_contra hnot
    push Not at hnot
    let γ_ext : ℝ → H := fun t ↦ γ (max 0 t)
    have hγ_ext_cont : Continuous γ_ext :=
      hγ_cont.comp_continuous (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t
    let S : Set ℝ := Set.Icc 0 t₁ ∩ {t : ℝ | R ≤ ‖γ_ext t‖}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const (continuous_norm.comp hγ_ext_cont))
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, by simpa [γ_ext, max_eq_right ht₁] using hnot⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
    set tStar : ℝ := sInf S
    have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htStar_nn : 0 ≤ tStar := htStar_mem.1.1
    have htStar_ge : R ≤ ‖γ tStar‖ := by
      simpa [γ_ext, max_eq_right htStar_nn] using htStar_mem.2
    have htStar_pos : 0 < tStar := by
      rcases eq_or_lt_of_le htStar_nn with hzero | hpos
      · have hge0 : R ≤ ‖x₀‖ := by rw [← hγ0, hzero]; exact htStar_ge
        linarith
      · exact hpos
    have hlt_before : ∀ s ∈ Set.Ioo 0 tStar, ‖γ s‖ < R := fun s hs ↦ by
      by_contra hs_ge
      push Not at hs_ge
      have hs_mem : s ∈ S :=
        ⟨⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩,
          by simpa [γ_ext, max_eq_right hs.1.le] using hs_ge⟩
      exact absurd (csInf_le hS_bdd hs_mem) (not_le_of_gt hs.2)
    have htStar_le : ‖γ tStar‖ ≤ R := by
      have hlim : Tendsto (fun s ↦ ‖γ_ext s‖) (𝓝[<] tStar) (𝓝 ‖γ_ext tStar‖) :=
        (continuous_norm.comp hγ_ext_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[<] tStar, ‖γ_ext s‖ ≤ R := by
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with s hs
        simpa [γ_ext, max_eq_right hs.1.le] using (hlt_before s hs).le
      simpa [γ_ext, max_eq_right htStar_nn] using le_of_tendsto hlim hev
    have hle_Icc : ∀ s ∈ Set.Icc 0 tStar, ‖γ s‖ ≤ R := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · exact htStar_le
      · rcases eq_or_lt_of_le hs.1 with rfl | hspos
        · simpa [hγ0] using hx₀_lt.le
        · exact (hlt_before s ⟨hspos, hslt⟩).le
    have hsol_tStar : IsDiffInclusionSolOn (fun x ↦ α • G x) tStar γ := by
      obtain ⟨v, hv, hrep, hae⟩ := (isDiffInclusionSol_iff.mp hγ_ret).2 tStar htStar_pos
      rw [isDiffInclusionSolOn_iff]
      refine ⟨v, hv, hrep, ?_⟩
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
      rwa [radialRetract_of_norm_le (hle_Icc s hsmem)] at hs
    have hV_le : V (γ tStar) ≤ V x₀ := by
      have hanti := antitoneOn_comp_of_isConservativeField_on hG.isLocallyBounded hG_cons hα
        hsol_tStar (left_mem_Icc.mpr htStar_pos.le) (right_mem_Icc.mpr htStar_pos.le) htStar_pos.le
      simpa [Function.comp_apply, hγ0] using hanti
    exact absurd (hsub_lt (γ tStar) hV_le) (not_lt_of_ge htStar_ge)
  have hγ_sol : IsDiffInclusionSol (fun x ↦ α • G x) γ := by
    rw [isDiffInclusionSol_iff]
    refine ⟨hγ_cont, fun T hT ↦ ?_⟩
    obtain ⟨v, hv, hrep, hae⟩ := (isDiffInclusionSol_iff.mp hγ_ret).2 T hT
    refine ⟨v, hv, hrep, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
    rwa [radialRetract_of_norm_le (htrap s hsmem.1).le] at hs
  exact ⟨γ, hγ0, hγ_sol, fun t ht ↦ by
    simpa [hγ0] using le_init_of_isConservativeField hG.isLocallyBounded hG_cons hα hγ_sol t ht⟩

end GlobalExistence

/-! ## 4. Nonsmooth LaSalle Invariance Convergence -/

section LaSalleConvergence

/-- Any global solution `γ` of $\dot{\gamma} \in -H(\gamma)$ for a locally bounded set-valued map
`H` that stays in a compact set `K` for all `t ≥ 0` is globally `M`-Lipschitz on `Set.Ici 0`, with
`M` depending only on `H` and `K`. -/
theorem IsDiffInclusionSol.lipschitzOnWith_Ici_of_mem_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} (hH : IsLocallyBoundedSetValued H) {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ≥0, ∀ γ : ℝ → E, IsDiffInclusionSol H γ → (∀ t ≥ 0, γ t ∈ K) →
      LipschitzOnWith M γ (Set.Ici 0) := by
  obtain ⟨M, hM0, hM⟩ := hH.exists_bound_on_isCompact hK
  refine ⟨⟨M, hM0⟩, fun γ hγ hγK ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_⟩
  let T : ℝ := max a b + 1
  have hT : 0 < T := by dsimp only [T]; linarith [le_max_left a b, Set.mem_Ici.mp ha]
  obtain ⟨v, hv, hrep, hae⟩ := (isDiffInclusionSol_iff.mp hγ).2 T hT
  have hlip_T : LipschitzOnWith ⟨M, hM0⟩ γ (Set.Icc 0 T) := by
    refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
    change ‖v s‖ ≤ M
    rw [← norm_neg]
    exact hM (γ s) (hγK s hsmem.1) (-v s) hs
  exact (lipschitzOnWith_iff_dist_le_mul.mp hlip_T)
    a ⟨ha, (le_max_left a b).trans (by linarith)⟩
    b ⟨hb, (le_max_right a b).trans (by linarith)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma mem_zero_of_constant_energy_solOn
    {V : H → ℝ} {G : H → Set H} {α : ℝ} {γ_lim : ℝ → H} {c : ℝ}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (hsol : IsDiffInclusionSolOn (fun x ↦ α • G x) 1 γ_lim)
    (hconst : ∀ s ∈ Set.Icc (0 : ℝ) 1, V (γ_lim s) = c) :
    (0 : H) ∈ G (γ_lim 0) := by
  have hdiss := energy_sub_eq_neg_inv_smul_integral_norm_sq hG hG_cons hα hsol
    le_rfl zero_le_one le_rfl
  rw [hconst 1 (right_mem_Icc.mpr zero_le_one), hconst 0 (left_mem_Icc.mpr zero_le_one),
    sub_self] at hdiss
  have hint_zero : ∫ s in (0 : ℝ)..1, ‖deriv γ_lim s‖ ^ 2 = 0 := by
    have hne : -(1 / α) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hα.ne')
    exact (mul_eq_zero.mp hdiss.symm).resolve_left hne
  have hint_int := intervalIntegrable_norm_deriv_sq_of_isDiffInclusionSolOn hG hG_cons hα hsol
    le_rfl zero_le_one le_rfl
  rw [intervalIntegral.integral_of_le zero_le_one] at hint_zero
  have hae_sq_zero : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖deriv γ_lim s‖ ^ 2 = 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_int.1).mp hint_zero
  obtain ⟨v, hv, hrep, hae_inc⟩ := isDiffInclusionSolOn_iff.mp hsol
  have hae_d := IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hv hrep
  have hae_v_zero : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), v s = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_d,
      hae_sq_zero] with s hds hsq
    rw [hds.deriv] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hγ_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ_lim u = γ_lim 0 := by
    intro u hu
    rw [hrep u hu]
    have hzero_u : ∫ s in (0 : ℝ)..u, v s = 0 := by
      rcases eq_or_lt_of_le hu.1 with rfl | hpos
      · simp
      · have hcongr : ∫ s in (0 : ℝ)..u, v s = ∫ s in (0 : ℝ)..u, (0 : H) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [ae_restrict_iff' measurableSet_Ioc] at hae_v_zero
          filter_upwards [hae_v_zero] with s hs hsmem
          rw [uIoc_of_le hu.1] at hsmem
          exact hs ⟨hsmem.1, hsmem.2.trans hu.2⟩
        rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero_u, add_zero]
  have hae_mem0 : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), (0 : H) ∈ α • G (γ_lim 0) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_inc,
      hae_v_zero, ae_restrict_mem measurableSet_Ioc] with s hinc hv0 hsmem
    rw [hv0, neg_zero, hγ_eq s (Set.Ioc_subset_Icc_self hsmem)] at hinc
    exact hinc
  have hneBot : Filter.NeBot (ae (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    norm_num
  obtain ⟨_, hmem_smul⟩ := hae_mem0.exists
  obtain ⟨ξ, hξ, hξ_eq⟩ := Set.mem_smul_set.mp hmem_smul
  rcases smul_eq_zero.mp hξ_eq with hα0 | rfl
  · exact absurd hα0 hα.ne'
  · exact hξ

/-- **Nonsmooth LaSalle invariance convergence** for conservative steepest-descent inclusions on
finite-dimensional real Hilbert spaces: if `G` is a Marchaud conservative field for continuous
`V : H → ℝ`, `0 < α`, `γ` solves $\dot{\gamma} \in -\alpha G(\gamma)$ and stays inside a compact
set `K` on `[0, ∞)`, and `xStar` is the unique point `y ∈ K` with `0 ∈ G y`, then
`γ t → xStar` as `t → ∞`. -/
theorem tendsto_of_isConservativeField_unique_zero
    {V : H → ℝ} {G : H → Set H} {α : ℝ} {γ : ℝ → H} {K : Set H} {xStar : H}
    (hG : IsMarchaudMap G) (hV_cont : Continuous V) (hG_cons : IsConservativeField V G)
    (hα : 0 < α) (hγ : IsDiffInclusionSol (fun x ↦ α • G x) γ)
    (hK : IsCompact K) (hγK : ∀ t ≥ 0, γ t ∈ K)
    (huniq : ∀ y ∈ K, (0 : H) ∈ G y → y = xStar) :
    Tendsto γ atTop (𝓝 xStar) := by
  have hanti : AntitoneOn (V ∘ γ) (Set.Ici 0) :=
    antitoneOn_comp_of_isConservativeField hG.isLocallyBounded hG_cons hα hγ
  obtain ⟨m, hm⟩ := (hK.image hV_cont).bddBelow
  let g : ℝ → ℝ := fun t ↦ V (γ (max 0 t))
  have hg_anti : Antitone g := fun a b hab ↦
    hanti (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)
  have hg_bdd : BddBelow (Set.range g) :=
    ⟨m, by rintro _ ⟨t, rfl⟩; exact hm (Set.mem_image_of_mem V (hγK _ (le_max_left 0 t)))⟩
  set V_inf : ℝ := ⨅ t, g t
  have hV_lim : Tendsto (V ∘ γ) atTop (𝓝 V_inf) :=
    (tendsto_atTop_ciInf hg_anti hg_bdd).congr'
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by simp [g, max_eq_right ht])
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  choose ts hts_ge hts_dist using fun n : ℕ ↦ hfar (n : ℝ)
  have hts_nn : ∀ n : ℕ, 0 ≤ ts n := fun n ↦ (Nat.cast_nonneg n).trans (hts_ge n)
  have hts_atTop : Tendsto ts atTop atTop :=
    tendsto_atTop_mono hts_ge tendsto_natCast_atTop_atTop
  let γs : ℕ → ℝ → H := fun n s ↦ γ (s + ts n)
  have hγs_sol : ∀ n : ℕ, IsDiffInclusionSol (fun x ↦ α • G x) (γs n) := fun n ↦
    hγ.shift (hts_nn n)
  have hγs_mem : ∀ n : ℕ, ∀ s ≥ (0 : ℝ), γs n s ∈ K := fun n s hs ↦
    hγK (s + ts n) (add_nonneg hs (hts_nn n))
  obtain ⟨M, hM_lip⟩ :=
    IsDiffInclusionSol.lipschitzOnWith_Ici_of_mem_isCompact (hG.smul α).isLocallyBounded hK
  have hγs_lip : ∀ n : ℕ, LipschitzOnWith M (γs n) (Set.Ici 0) := fun n ↦
    hM_lip (γs n) (hγs_sol n) (hγs_mem n)
  obtain ⟨φ, γ_lim, hφ_mono, hlim_mem, _, hlim_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK hγs_mem hγs_lip
  have hunif1 : TendstoUniformlyOn (fun k ↦ γs (φ k)) γ_lim atTop (Set.Icc 0 1) :=
    hlim_unif 1 zero_le_one
  obtain ⟨hlim_sol, _⟩ := isDiffInclusionSolOn_of_tendstoUniformlyOn (hG.smul α) hK zero_lt_one
    (fun k ↦ isDiffInclusionSolOn_iff.mpr ((isDiffInclusionSol_iff.mp (hγs_sol (φ k))).2
      1 zero_lt_one))
    (fun k s hs ↦ hγs_mem (φ k) s hs.1) hunif1
  have hV_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, V (γ_lim s) = V_inf := by
    intro s hs
    have h1 : Tendsto (fun k ↦ V (γs (φ k) s)) atTop (𝓝 (V (γ_lim s))) :=
      hV_cont.continuousAt.tendsto.comp (hunif1.tendsto_at hs)
    have hshift_top : Tendsto (fun k ↦ s + ts (φ k)) atTop atTop :=
      tendsto_atTop_add_const_left atTop s (hts_atTop.comp hφ_mono.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ V (γs (φ k) s)) atTop (𝓝 V_inf) := hV_lim.comp hshift_top
    exact tendsto_nhds_unique h1 h2
  have hzero_mem : (0 : H) ∈ G (γ_lim 0) :=
    mem_zero_of_constant_energy_solOn hG.isLocallyBounded hG_cons hα hlim_sol hV_const
  have hlim_eq : γ_lim 0 = xStar := huniq (γ_lim 0) (hlim_mem 0 le_rfl) hzero_mem
  have hdist_lim : Tendsto (fun k ↦ dist (γ (ts (φ k))) xStar) atTop (𝓝 0) := by
    have h0 := (hunif1.tendsto_at (left_mem_Icc.mpr zero_le_one)).dist
      (tendsto_const_nhds (x := xStar))
    simpa [γs, zero_add, hlim_eq] using h0
  have hε_le_zero : ε ≤ 0 :=
    ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun k ↦ hts_dist (φ k))
  linarith

/-- Combined global existence and LaSalle convergence when `{x | V x ≤ V x₀}` is compact and
`xStar` is the unique critical point `0 ∈ G y` in `{x | V x ≤ V x₀}`. -/
theorem exists_isDiffInclusionSol_and_tendsto_of_isCompact_sublevel
    {V : H → ℝ} {G : H → Set H} {α : ℝ} {x₀ xStar : H}
    (hG : IsMarchaudMap G) (hV_cont : Continuous V) (hG_cons : IsConservativeField V G)
    (hα : 0 < α) (hK : IsCompact {x : H | V x ≤ V x₀})
    (huniq : ∀ y : H, V y ≤ V x₀ → (0 : H) ∈ G y → y = xStar) :
    ∃ γ : ℝ → H, γ 0 = x₀ ∧ IsDiffInclusionSol (fun x ↦ α • G x) γ ∧
      (∀ t ≥ 0, V (γ t) ≤ V x₀) ∧ Tendsto γ atTop (𝓝 xStar) := by
  obtain ⟨γ, hγ0, hγ, htrap⟩ :=
    exists_isDiffInclusionSol_of_isMarchaudMap_of_isCompact_sublevel hG hG_cons hα x₀ hK
  exact ⟨γ, hγ0, hγ, htrap,
    tendsto_of_isConservativeField_unique_zero hG hV_cont hG_cons hα hγ hK htrap
      fun y hy h0 ↦ huniq y hy h0⟩

end LaSalleConvergence

/-! ## 5. Polyak–Łojasiewicz Exponential Decay -/

section PolyakLojasiewicz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Set-valued Polyak–Łojasiewicz exponential energy decay**: if `G` is a locally bounded
conservative field for `V : H → ℝ` satisfying `2 * μ * (V x - V xStar) ≤ ‖ξ‖ ^ 2` for every `x`
and `ξ ∈ G x`, and `γ` solves $\dot{\gamma} \in -\alpha G(\gamma)$ with `0 < α`, then
`V (γ t) - V xStar ≤ Real.exp (-2 * α * μ * t) * (V (γ 0) - V xStar)` for all `t ≥ 0`. -/
theorem le_exp_mul_of_isConservativeField_pl
    {V : H → ℝ} {G : H → Set H} {α μ : ℝ} {xStar : H} {γ : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G) (hα : 0 < α)
    (hPL : ∀ x : H, ∀ ξ ∈ G x, 2 * μ * (V x - V xStar) ≤ ‖ξ‖ ^ 2)
    (hγ : IsDiffInclusionSol (fun x ↦ α • G x) γ) :
    ∀ t ≥ 0, V (γ t) - V xStar ≤ Real.exp (-2 * α * μ * t) * (V (γ 0) - V xStar) := by
  let f : ℝ → ℝ := fun t ↦ V (γ t) - V xStar
  have hf_ac_and_deriv : ∀ T > (0 : ℝ), IsAbsolutelyContinuousOn f 0 T ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), deriv f s ≤ -(2 * α * μ) * f s := by
    intro T hT
    obtain ⟨v, hv, hrep, hae⟩ := (isDiffInclusionSol_iff.mp hγ).2 T hT
    obtain ⟨hM, hd⟩ := ae_bounded_and_selector_of_isDiffInclusionSolOn hG hα hT.le hv hrep hae
    obtain ⟨hint, hV_rep⟩ := hG_cons.integral_eq_sub hT hM hv hrep hd
    have hf_rep : ∀ t ∈ Set.Icc 0 T, f t = f 0 + ∫ s in (0 : ℝ)..t, ⟪-(α⁻¹ • v s), v s⟫_ℝ :=
      fun t ht ↦ by dsimp only [f]; linarith [hV_rep t ht]
    refine ⟨⟨_, hint, hf_rep⟩, ?_⟩
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hint hf_rep, hd] with s hds hds_mem
    rw [hds.deriv, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hpl_s := hPL (γ s) (-(α⁻¹ • v s)) hds_mem
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow] at hpl_s
    have hmul := mul_le_mul_of_nonneg_left hpl_s hα.le
    have hsimp : α * (α⁻¹ ^ 2 * ‖v s‖ ^ 2) = α⁻¹ * ‖v s‖ ^ 2 := by
      field_simp [hα.ne']
    rw [hsimp] at hmul
    dsimp only [f]
    linarith
  intro t ht
  have hdecay := le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le (t₀ := 0) (ρ := 2 * α * μ)
    (fun T hT ↦ (hf_ac_and_deriv T hT).1) (fun T hT ↦ (hf_ac_and_deriv T hT).2) t ht
  simpa only [f, sub_zero, neg_mul, mul_comm (V (γ 0) - V xStar)] using hdecay

/-- Exponential convergence `V (γ t) → V xStar` as `t → ∞` under the set-valued Polyak–Łojasiewicz
condition when `0 < α`, `0 < μ`, and `xStar` is a global minimizer of `V`. -/
theorem tendsto_comp_of_isConservativeField_pl
    {V : H → ℝ} {G : H → Set H} {α μ : ℝ} {xStar : H} {γ : ℝ → H}
    (hG : IsLocallyBoundedSetValued G) (hG_cons : IsConservativeField V G)
    (hα : 0 < α) (hμ : 0 < μ) (hV_nn : ∀ x : H, V xStar ≤ V x)
    (hPL : ∀ x : H, ∀ ξ ∈ G x, 2 * μ * (V x - V xStar) ≤ ‖ξ‖ ^ 2)
    (hγ : IsDiffInclusionSol (fun x ↦ α • G x) γ) :
    Tendsto (V ∘ γ) atTop (𝓝 (V xStar)) := by
  have hdecay := le_exp_mul_of_isConservativeField_pl hG hG_cons hα hPL hγ
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-2 * α * μ * t) * (V (γ 0) - V xStar))
      atTop (𝓝 0) := by
    have hneg : -2 * α * μ < 0 := by nlinarith
    have htop : Tendsto (fun t : ℝ ↦ -2 * α * μ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp htop).mul_const (V (γ 0) - V xStar)
  have hsub_lim : Tendsto (fun t : ℝ ↦ V (γ t) - V xStar) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ sub_nonneg.mpr (hV_nn (γ t)))
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hdecay t ht)
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using hsub_lim.add_const (V xStar)

end PolyakLojasiewicz

/-! ## 6. Filippov Signum Conservative Fields, Non-Vacuity, and Sharpness Witnesses -/

section Witnesses

/-- For every shift `c : ℝ`, `x ↦ setValuedSgn (x - c)` is a conservative set-valued field for the
nonsmooth absolute-value potential `x ↦ |x - c|` on `ℝ`. -/
theorem isConservativeField_abs_sub_setValuedSgn (c : ℝ) :
    IsConservativeField (fun x : ℝ ↦ |x - c|) (fun x : ℝ ↦ setValuedSgn (x - c)) := by
  have hlip : ∀ x : ℝ, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (fun z : ℝ ↦ |z - c|) (Metric.ball x r) := fun x ↦
    ⟨1, zero_lt_one, 1, lipschitzOnWith_iff_dist_le_mul.mpr fun y _ z _ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact (abs_abs_sub_abs_le_abs_sub (y - c) (z - c)).trans_eq (by ring_nf)⟩
  refine (isConservativeField_subdifferential_of_convex hlip).mono fun x η hη ↦ ?_
  obtain ⟨hη_le, hη_mul⟩ := mem_setValuedSgn_iff.mp hη
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  have hinner : innerₗ ℝ (y - x) η = (y - c) * η - (x - c) * η := by
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner, hη_mul]
  have hprod : (y - c) * η ≤ |y - c| := by
    calc (y - c) * η ≤ |(y - c) * η| := le_abs_self _
      _ = |y - c| * |η| := abs_mul (y - c) η
      _ ≤ |y - c| * 1 := mul_le_mul_of_nonneg_left hη_le (abs_nonneg _)
      _ = |y - c| := mul_one _
  linarith

/-- Filippov's `ODE.setValuedSgn` is a conservative set-valued field for `x ↦ |x|` on `ℝ`. -/
theorem isConservativeField_abs_setValuedSgn :
    IsConservativeField (fun x : ℝ ↦ |x|) setValuedSgn := by
  simpa only [sub_zero] using isConservativeField_abs_sub_setValuedSgn 0

/-- **Nonsmooth non-vacuity witness**: for every `α > 0` and `x₀ : ℝ`, the nonsmooth steepest
descent inclusion $\dot{\gamma} \in -\alpha\,\mathrm{Sgn}(\gamma)$ for `V x = |x|` admits a global
solution starting at `x₀` that satisfies `|γ t| ≤ |x₀|` for all `t ≥ 0` and converges to `0`. -/
theorem exists_isDiffInclusionSol_setValuedSgn_and_tendsto_zero
    {α : ℝ} (hα : 0 < α) (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ, γ 0 = x₀ ∧ IsDiffInclusionSol (fun x ↦ α • setValuedSgn x) γ ∧
      (∀ t ≥ 0, |γ t| ≤ |x₀|) ∧ Tendsto γ atTop (𝓝 0) := by
  have hcomp : IsCompact {x : ℝ | |x| ≤ |x₀|} := by
    have heq : {x : ℝ | |x| ≤ |x₀|} = Metric.closedBall (0 : ℝ) |x₀| := by
      ext x; simp [mem_closedBall]
    rw [heq]; exact isCompact_closedBall 0 |x₀|
  refine exists_isDiffInclusionSol_and_tendsto_of_isCompact_sublevel
    isMarchaudMap_setValuedSgn continuous_abs isConservativeField_abs_setValuedSgn hα hcomp ?_
  intro y _ h0
  obtain ⟨_, hy0⟩ := mem_setValuedSgn_iff.mp h0
  rw [mul_zero] at hy0
  exact abs_eq_zero.mp hy0.symm

/-- **Polyak–Łojasiewicz witness**: on `ℝ`, the quadratic potential `V x = (1 / 2) * x ^ 2` with
`G x = {x}`, `μ = 1`, `α = 1`, and `γ t = Real.exp (-t)` satisfies all hypotheses of
`ODE.le_exp_mul_of_isConservativeField_pl` with sharp exponential decay
`V (γ t) = (1 / 2) * e^{-2t}`. -/
theorem exists_isDiffInclusionSol_pl_decay_witness :
    let V : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let G : ℝ → Set ℝ := fun x ↦ {x}
    let γ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsMarchaudMap G ∧ IsConservativeField V G ∧
      (∀ x : ℝ, ∀ ξ ∈ G x, 2 * (1 : ℝ) * (V x - V 0) ≤ ‖ξ‖ ^ 2) ∧
      IsDiffInclusionSol (fun x ↦ (1 : ℝ) • G x) γ ∧
      ∀ t ≥ 0, V (γ t) - V 0 ≤ Real.exp (-2 * (1 : ℝ) * 1 * t) * (V (γ 0) - V 0) := by
  dsimp only
  have hmar : IsMarchaudMap (fun x : ℝ ↦ ({x} : Set ℝ)) :=
    isMarchaudMap_singleton_of_continuous continuous_id
  have hcons : IsConservativeField (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (fun x ↦ {x}) := by
    refine isConservativeField_of_hasGradientAt (fun x ↦ ?_) continuous_id
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x x := by
      have hid : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id' x
      exact (((hid.mul hid).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp only [Pi.mul_apply]; ring)
    refine hd.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y ↦ ?_
    simp [InnerProductSpace.toDual_apply_apply, mul_comm]
  have hPL : ∀ x : ℝ, ∀ ξ ∈ ({x} : Set ℝ),
      2 * (1 : ℝ) * ((1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * 0 ^ 2) ≤ ‖ξ‖ ^ 2 := by
    intro x ξ hξ
    rw [Set.mem_singleton_iff.mp hξ, Real.norm_eq_abs, sq_abs]
    linarith
  have hsol : IsDiffInclusionSol (fun x : ℝ ↦ (1 : ℝ) • ({x} : Set ℝ))
      (fun t ↦ Real.exp (-t)) := by
    rw [isDiffInclusionSol_iff]
    refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn, fun T hT ↦ ?_⟩
    have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-s)) s := fun s ↦ by
      simpa using (hasDerivAt_neg s).exp
    refine ⟨fun s ↦ -Real.exp (-s),
      (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 T, fun t _ ↦ ?_, ?_⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 t)
      linarith
    · exact Filter.Eventually.of_forall fun s ↦ by simp
  exact ⟨hmar, hcons, hPL, hsol,
    le_exp_mul_of_isConservativeField_pl (V := fun x ↦ (1 / 2 : ℝ) * x ^ 2)
      hmar.isLocallyBounded hcons zero_lt_one hPL hsol⟩

/-- **Sharpness counterexample for LaSalle uniqueness**: for the nonsmooth flat-plateau potential
`V x = max (|x| - 1) 0` on `ℝ` with conservative Marchaud subdifferential
`G x = (1 / 2) • (setValuedSgn (x - 1) + setValuedSgn (x + 1))`, `0 ∈ G 0` and `0 ∈ G 1` both lie
in the compact sublevel `K = Set.Icc (-2) 2`, and the steepest-descent trajectory starting at
`γ 0 = 2` (`γ t = max (2 - t) 1` on `[0, ∞)`) stays in `K`, solves `IsDiffInclusionSol G γ`, yet
converges to `1` rather than `0`. -/
theorem exists_isDiffInclusionSol_plateau_not_tendsto_zero :
    let V : ℝ → ℝ := fun x ↦ max (|x| - 1) 0
    let G : ℝ → Set ℝ := fun x ↦ (1 / 2 : ℝ) • (setValuedSgn (x - 1) + setValuedSgn (x + 1))
    let K : Set ℝ := Set.Icc (-2) 2
    let γ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 2 - t else 1
    IsMarchaudMap G ∧ Continuous V ∧ IsConservativeField V G ∧ IsCompact K ∧
      (0 : ℝ) ∈ K ∧ (0 : ℝ) ∈ G 0 ∧ (1 : ℝ) ∈ K ∧ (0 : ℝ) ∈ G 1 ∧
      γ 0 = 2 ∧ IsDiffInclusionSol (fun x ↦ (1 : ℝ) • G x) γ ∧
      (∀ t ≥ 0, γ t ∈ K) ∧ ¬ Tendsto γ atTop (𝓝 0) := by
  dsimp only
  let G : ℝ → Set ℝ := fun x ↦ (1 / 2 : ℝ) • (setValuedSgn (x - 1) + setValuedSgn (x + 1))
  have hmar : IsMarchaudMap G :=
    ((isMarchaudMap_setValuedSgn.comp_continuous (continuous_id.sub continuous_const)).add
      (isMarchaudMap_setValuedSgn.comp_continuous (continuous_id.add continuous_const))).smul
      (1 / 2 : ℝ)
  have hV_cont : Continuous (fun x : ℝ ↦ max (|x| - 1) 0) :=
    (continuous_abs.sub continuous_const).max continuous_const
  have hV_eq : ∀ x : ℝ,
      max (|x| - 1) 0 = (1 / 2 : ℝ) * (|x - 1| + |x + 1|) - 1 := fun x ↦ by
    rcases lt_trichotomy x (-1) with hx | rfl | hx
    · have h1 : x - 1 < 0 := by linarith
      have h2 : x + 1 < 0 := by linarith
      have h3 : x < 0 := by linarith
      rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h3, max_eq_left (by linarith)]
      ring
    · norm_num
    · rcases le_or_gt x 1 with hx1 | hx1
      · have h1 : x - 1 ≤ 0 := by linarith
        have h2 : 0 ≤ x + 1 := by linarith
        have h3 : |x| ≤ 1 := abs_le.mpr ⟨hx.le, hx1⟩
        rw [abs_of_nonpos h1, abs_of_nonneg h2, max_eq_right (by linarith)]
        ring
      · have h1 : 0 < x - 1 := by linarith
        have h2 : 0 < x + 1 := by linarith
        have h3 : 0 < x := by linarith
        rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3, max_eq_left (by linarith)]
        ring
  have hcons : IsConservativeField (fun x : ℝ ↦ max (|x| - 1) 0) G := by
    have h1 : IsConservativeField (fun x : ℝ ↦ |x + 1|) (fun x ↦ setValuedSgn (x + 1)) := by
      simpa only [sub_neg_eq_add] using isConservativeField_abs_sub_setValuedSgn (-1)
    have hsum := ((isConservativeField_abs_sub_setValuedSgn 1).add h1).smul (1 / 2 : ℝ)
    rw [isConservativeField_iff] at hsum ⊢
    intro T hT γ' v hM hv hrep
    obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hsum T hT γ' v hM hv hrep
    exact ⟨g, hg_int, fun t ht ↦ by rw [hV_eq (γ' t), hV_eq (γ' 0), hg_rep t ht]; ring, hg_ae⟩
  have h0_mem : (0 : ℝ) ∈ G 0 := by
    refine Set.mem_smul_set.mpr ⟨0, Set.mem_add.mpr ⟨-1, ?_, 1, ?_, by ring⟩, by simp⟩
    · rw [setValuedSgn_of_neg (show (0 : ℝ) - 1 < 0 by norm_num)]; rfl
    · rw [setValuedSgn_of_pos (show (0 : ℝ) < 0 + 1 by norm_num)]; rfl
  have h1_mem : (0 : ℝ) ∈ G 1 := by
    refine Set.mem_smul_set.mpr ⟨0, Set.mem_add.mpr ⟨-1, ?_, 1, ?_, by ring⟩, by simp⟩
    · simp [setValuedSgn_zero]
    · rw [setValuedSgn_of_pos (show (0 : ℝ) < 1 + 1 by norm_num)]; rfl
  let γ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 2 - t else 1
  have hγ_cont : Continuous γ := by
    have h1 : ContinuousOn (fun t : ℝ ↦ 2 - t) (Set.Iic 1) :=
      (continuous_const.sub continuous_id).continuousOn
    have h2 : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici 1) := continuousOn_const
    have hunion : Set.Iic (1 : ℝ) ∪ Set.Ici 1 = Set.univ := Set.Iic_union_Ici
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed
      (h1.congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h)
      (h2.congr fun t (ht : 1 ≤ t) ↦ ?_) isClosed_Iic isClosed_Ici
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ]; norm_num
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hlt)
  have hγ_sol : IsDiffInclusionSol (fun x : ℝ ↦ (1 : ℝ) • G x) γ := by
    rw [isDiffInclusionSol_iff]
    refine ⟨hγ_cont.continuousOn, fun T hT ↦ ?_⟩
    let v : ℝ → ℝ := fun s ↦ if s ≤ 1 then -1 else 0
    have hv_meas : Measurable v :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hv_ioc : ∀ a b : ℝ, IntegrableOn v (Set.Ioc a b) volume := fun a b ↦
      Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne hv_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ by dsimp only [v]; split_ifs <;> norm_num)
    have hv_int : ∀ a b : ℝ, IntervalIntegrable v volume a b := fun a b ↦
      ⟨hv_ioc a b, hv_ioc b a⟩
    refine ⟨v, hv_int 0 T, fun t ht ↦ ?_, ?_⟩
    · have hγ0 : γ 0 = 2 := by simp [γ]
      rw [hγ0]
      rcases le_or_gt t 1 with ht1 | ht1
      · have hgt : γ t = 2 - t := ite_eq_left_iff.mpr fun h ↦ absurd ht1 h
        have hint : ∫ s in (0 : ℝ)..t, v s = ∫ s in (0 : ℝ)..t, (-1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le ht.1] at hs
          exact ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans ht1) h
        rw [hgt, hint, intervalIntegral.integral_const]
        simp [smul_eq_mul]; ring
      · have hgt : γ t = 1 := ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt ht1)
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hv_int 0 1)
          (hv_int 1 t)).symm
        have hint1 : ∫ s in (0 : ℝ)..1, v s = -1 := by
          have hc : ∫ s in (0 : ℝ)..1, v s = ∫ s in (0 : ℝ)..1, (-1 : ℝ) := by
            refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
            rw [uIoc_of_le zero_le_one] at hs
            exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
          rw [hc, intervalIntegral.integral_const]; norm_num
        have hint2 : ∫ s in (1 : ℝ)..t, v s = 0 := by
          have hc : ∫ s in (1 : ℝ)..t, v s = ∫ s in (1 : ℝ)..t, (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
            rw [uIoc_of_le ht1.le] at hs
            exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hs.1)
          rw [hc, intervalIntegral.integral_zero]
        rw [hgt, hsplit, hint1, hint2]; ring
    · have hae_ne1 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), s ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ 1 by simp [ae_iff, measure_singleton]] with s hs _
        exact hs
      filter_upwards [hae_ne1, ae_restrict_mem measurableSet_Icc] with s hs1 _
      rw [one_smul]
      rcases lt_or_gt_of_ne hs1 with hslt | hsgt
      · have hv_s : -v s = 1 := by simp [v, hslt.le]
        have hγ_s : γ s = 2 - s := by simp [γ, hslt.le]
        rw [hv_s, hγ_s]
        refine Set.mem_smul_set.mpr ⟨2, Set.mem_add.mpr ⟨1, ?_, 1, ?_, by norm_num⟩, by norm_num⟩
        · rw [setValuedSgn_of_pos (show (0 : ℝ) < (2 - s) - 1 by linarith)]; rfl
        · rw [setValuedSgn_of_pos (show (0 : ℝ) < (2 - s) + 1 by linarith)]; rfl
      · have hv_s : -v s = 0 := by simp [v, not_le_of_gt hsgt]
        have hγ_s : γ s = 1 := by simp [γ, not_le_of_gt hsgt]
        rw [hv_s, hγ_s]
        exact h1_mem
  have hγ_mem : ∀ t ≥ (0 : ℝ), γ t ∈ Set.Icc (-2 : ℝ) 2 := fun t ht ↦ by
    dsimp only [γ]
    split_ifs with ht1
    · exact ⟨by linarith, by linarith⟩
    · norm_num
  have hγ_lim1 : Tendsto γ atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_gt_atTop (1 : ℝ) |>.mono fun t ht ↦ by
      simp [γ, not_le_of_gt ht])
  have hnot_lim0 : ¬ Tendsto γ atTop (𝓝 0) := fun h0 ↦ by
    have heq := tendsto_nhds_unique hγ_lim1 h0
    norm_num at heq
  exact ⟨hmar, hV_cont, hcons, isCompact_Icc, by norm_num, h0_mem, by norm_num, h1_mem,
    by simp, hγ_sol, hγ_mem, hnot_lim0⟩

end Witnesses

end ODE
