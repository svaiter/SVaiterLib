/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/ProxRegularity.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/ProxRegularity.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Optimization.FirstOrder.Smoothness
public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Prox-Regularity, Upper Directional Derivatives, and Smooth Composition

Local prox-regularity of extended-real functionals on real inner product spaces, upper Dini
directional derivatives, subdifferential and directional-derivative representations for locally
Lipschitz prox-regular functions, invariance under $C^{1,1}$ addition and Bernard–Thibault convex
composition, finite pointwise maxima of affine functionals, and positive and negative witnesses.

## Main declarations

- `VariationalAnalysis.IsProxRegularAtFor`, `VariationalAnalysis.IsProxRegularAt`,
  `VariationalAnalysis.IsProxRegularAtFor.mem_innerFrechetSubdiff`,
  `VariationalAnalysis.IsProxRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff`.
- `VariationalAnalysis.upperDirDeriv`, `VariationalAnalysis.upperDirDeriv_smul_right_of_nonneg`,
  `VariationalAnalysis.upperDirDeriv_add_le`,
  `VariationalAnalysis.upperDirDeriv_add_of_hasFDerivAt`.
- `VariationalAnalysis.IsProxRegularAt.innerLimitingSubdiff_eq_clarkeGradSubdiff`,
  `VariationalAnalysis.IsProxRegularAt.convexHull_innerLimitingSubdiff_neg`,
  `VariationalAnalysis.IsProxRegularAt.upperDirDeriv_neg_eq_sInf_innerLimitingSubdiff_neg`,
  `VariationalAnalysis.IsProxRegularAt.upperDirDeriv_neg_eq_sInf_neg_innerLimitingSubdiff`.
- `VariationalAnalysis.isProxRegularAt_of_convexOn_continuousOn`,
  `VariationalAnalysis.isProxRegularAt_of_localLipschitzGrad`,
  `VariationalAnalysis.IsProxRegularAt.add_of_localLipschitzGrad`,
  `VariationalAnalysis.isProxRegularAt_convex_comp_of_localLipschitz_fderiv`,
  `VariationalAnalysis.isProxRegularAt_iSup_affine`,
  `VariationalAnalysis.innerLimitingSubdiff_neg_iSup_affine_subset`.
- `VariationalAnalysis.isProxRegularAt_abs_zero`,
  `VariationalAnalysis.upperDirDeriv_neg_abs_zero_one`, `VariationalAnalysis.failureFun`,
  `VariationalAnalysis.isLocallyLipschitzAt_failureFun`,
  `VariationalAnalysis.innerFrechetSubdiff_failureFun_empty`,
  `VariationalAnalysis.mem_innerLimitingSubdiff_failureFun`,
  `VariationalAnalysis.not_isProxRegularAt_failureFun`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_; rw [limsup_eq, limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b); rw [limsup_eq, limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [limsup_eq, limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_coe_pos_mul_inv_cancel {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * z) = z := by
  induction z with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hc)),
      EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hc)),
      EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h1 := DFunLike.congr_fun hxy (x - y); simp only [innerSL_apply_apply] at h1
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [show innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) =
    InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ξ) from by ext v; rfl,
    LinearIsometryEquiv.apply_symm_apply]

private lemma hasFDerivAt_mem_frechetSubdiff_coe {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f L x) :
    L ∈ frechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [mem_frechetSubdiff_coe_iff]; intro ε hε; filter_upwards [hf.isLittleO.bound hε] with y hy
  rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]

private lemma hasFDerivAt_norm_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {y : H} (hy : y ≠ 0) :
    HasFDerivAt (fun w : H ↦ ‖w‖) ((‖y‖)⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hcomp := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_pos hpos 2).ne'
  rw [show (fun w : H ↦ √(‖w‖ ^ 2)) = fun w ↦ ‖w‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv ?_; ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [hpos.ne']; ring

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab; simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  exact (by simpa [smul_eq_mul] using hf.2 (mem_univ p.1) (mem_univ q.1) ha hb hab :
    f (a • p.1 + b • q.1) ≤ a * f p.1 + b * f q.1).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))

private lemma mem_ball_of_mem_segment_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x d : E} {t r₀ : ℝ} (ht0 : 0 < t) (htd : t * ‖d‖ < r₀) {z : E}
    (hz : z ∈ segment ℝ x (x + t • d)) : z ∈ Metric.ball x r₀ := by
  rw [segment_eq_image'] at hz; obtain ⟨s, hs, hseq⟩ := hz; dsimp only at hseq
  rw [← hseq, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left,
    smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 ht0.le), mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs.2 (mul_nonneg ht0.le (norm_nonneg d))).trans_lt
    (by simpa using htd)

private lemma isLocallyLowerSemicontinuousAt_add_coe_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] {f : E → EReal} {g : E → ℝ} {U : Set E} {xBar : E}
    (hf : IsLocallyLowerSemicontinuousAt f xBar) (hU : U ∈ 𝓝 xBar) (hg : ContinuousOn g U) :
    IsLocallyLowerSemicontinuousAt (fun z ↦ f z + (g z : EReal)) xBar := by
  obtain ⟨hbot, htop, ε₁, hε₁, hcl⟩ :=
    isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
  have hlow_lt : (((f xBar).toReal - ε₁ / 2 : ℝ) : EReal) < f xBar := by
    conv_rhs => rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (hf.lowerSemicontinuousAt _ hlow_lt)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hU ((hg.continuousAt hU).tendsto.eventually
      (Metric.ball_mem_nhds (g xBar) (by positivity : (0 : ℝ) < ε₁ / 4))))
  let ε : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (ε₁ / 4)
  have hε : 0 < ε := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by positivity)
  have hsum_eq : f xBar + (g xBar : EReal) = (((f xBar).toReal + g xBar : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _, ε, hε, fun α hα ↦ ?_⟩
  rw [show (f xBar + (g xBar : EReal)).toReal = (f xBar).toReal + g xBar from by
    rw [hsum_eq, EReal.toReal_coe]] at hα
  have hset_eq : {v : E | ‖v - xBar‖ ≤ ε ∧ f v + (g v : EReal) ≤ (α : EReal)} =
      Metric.closedBall xBar ε ∩ (fun v : E ↦ (v, α - g v)) ⁻¹'
        (epigraph f ∩ (Metric.closedBall xBar ε₁ ×ˢ Metric.closedBall (f xBar).toReal ε₁)) := by
    ext v; simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
      mem_preimage, mem_epigraph_iff, mem_prod, Real.norm_eq_abs, abs_le]
    refine ⟨fun ⟨hv_norm, hv_le⟩ ↦ ?_, fun ⟨hv_norm, hv_epi, _⟩ ↦ ⟨hv_norm, ?_⟩⟩
    · have hv_low := hball₁ (Metric.mem_ball.2 <| by
        rw [dist_eq_norm]; exact hv_norm.trans_lt
          (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)))
      have hg_bd : |g v - g xBar| < ε₁ / 4 := by
        simpa [Metric.mem_ball, Real.dist_eq] using (hball₂ (Metric.mem_ball.2 <| by
          rw [dist_eq_norm]; exact hv_norm.trans_lt
            (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂)))).2
      have hv_epi : f v ≤ ((α - g v : ℝ) : EReal) := by
        cases hfv : f v with
        | bot => exact False.elim ((fun h ↦ by simp [h] at hv_low) hfv)
        | top =>
          rw [hfv, EReal.top_add_coe] at hv_le; exact (EReal.coe_ne_top _ (top_le_iff.1 hv_le)).elim
        | coe s =>
          rw [hfv, ← EReal.coe_add, EReal.coe_le_coe_iff] at hv_le
          exact EReal.coe_le_coe_iff.2 (by linarith)
      have hlt := EReal.coe_lt_coe_iff.1 (hv_low.trans_le hv_epi)
      have hε_le : ε ≤ ε₁ / 4 := min_le_right _ _
      refine ⟨hv_norm, hv_epi, hv_norm.trans (hε_le.trans (by linarith)),
        ⟨by linarith, by linarith [(abs_lt.1 hg_bd).1]⟩⟩
    · cases hfv : f v with
      | bot => rw [EReal.bot_add]; exact bot_le
      | top => rw [hfv] at hv_epi; exact (EReal.coe_ne_top _ (top_le_iff.1 hv_epi)).elim
      | coe s =>
        rw [hfv, EReal.coe_le_coe_iff] at hv_epi; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
  rw [hset_eq]
  have hsub_U : Metric.closedBall xBar ε ⊆ U := fun v hv ↦ (hball₂ (Metric.mem_ball.2 <|
    (Metric.mem_closedBall.1 hv).trans_lt (((min_le_left _ _).trans
      (min_le_right _ _)).trans_lt (half_lt_self hδ₂)))).1
  exact (continuousOn_id.prodMk (continuousOn_const.sub (hg.mono hsub_U))
    ).preimage_isClosed_of_isClosed Metric.isClosed_closedBall hcl

private lemma norm_sub_sub_fderiv_le_of_lipschitzOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {S : Set E}
    (hS : Convex ℝ S) {L : ℝ} (hdiff : ∀ z ∈ S, HasFDerivAt G (fderiv ℝ G z) z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤ L * ‖y - z‖)
    {x x' : E} (hx : x ∈ S) (hx' : x' ∈ S) :
    ‖G x' - G x - (fderiv ℝ G x) (x' - x)‖ ≤ (L / 2) * ‖x' - x‖ ^ 2 := by
  let γ := AffineMap.lineMap (k := ℝ) x x'
  let f : ℝ → F := fun t ↦ G (γ t) - G x - t • (fderiv ℝ G x) (x' - x)
  let f' : ℝ → F := fun t ↦ (fderiv ℝ G (γ t) - fderiv ℝ G x) (x' - x)
  let B : ℝ → ℝ := fun t ↦ L * ‖x' - x‖ ^ 2 * (t * t / 2)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    rw [AffineMap.lineMap_apply_module]
    exact hS hx hx' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1 :=
      HasFDerivAt.comp_hasDerivAt t (hdiff (γ t) (hγ_mem t ht)) AffineMap.hasDerivAt_lineMap
    have h2 := (hasDerivAt_id' t).smul_const ((fderiv ℝ G x) (x' - x))
    simpa [f, f', Function.comp_def, one_smul, sub_apply] using (h1.sub_const (G x)).fun_sub h2
  have hB : ∀ t : ℝ, HasDerivAt B (L * ‖x' - x‖ ^ 2 * t) t := fun t ↦ by
    have hss : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    simpa [B, show L * ‖x' - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖x' - x‖ ^ 2 * t by ring] using
      (hss.div_const (2 : ℝ)).const_mul (L * ‖x' - x‖ ^ 2)
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' t‖ ≤ L * ‖x' - x‖ ^ 2 * t := fun t ht ↦ by
    have hlip_t := hlip (γ t) (hγ_mem t ⟨ht.1, ht.2.le⟩) x hx
    rw [show γ t - x = t • (x' - x) by
      simp [γ, AffineMap.lineMap_apply_module'], norm_smul, Real.norm_of_nonneg ht.1] at hlip_t
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)).trans_eq (by ring)
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [f, γ, B]) hB hbd
    (right_mem_Icc.2 zero_le_one)
  simpa [f, γ, B, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle

/-! ### Prox-Regularity -/
section ProxRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real function `f : H → EReal` is *prox-regular at `xBar` for `vBar`* if `f` is
locally lower semicontinuous at `xBar`, `vBar ∈ innerLimitingSubdiff f xBar`, and there exist
`ε > 0` and `r ≥ 0` such that `(f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 ≤ f x'`
whenever `x, x' ∈ Metric.closedBall xBar ε`, `f x ≤ (f xBar).toReal + ε`, and
`v ∈ innerLimitingSubdiff f x ∩ Metric.closedBall vBar ε`. -/
def IsProxRegularAtFor (f : H → EReal) (xBar vBar : H) : Prop :=
  IsLocallyLowerSemicontinuousAt f xBar ∧
    vBar ∈ innerLimitingSubdiff f xBar ∧
    ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar ε, ∀ x' ∈ Metric.closedBall xBar ε,
        f x ≤ (((f xBar).toReal + ε : ℝ) : EReal) →
          ∀ v ∈ innerLimitingSubdiff f x ∩ Metric.closedBall vBar ε,
            (((f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ f x'

/-- Definitional unfolding of `VariationalAnalysis.IsProxRegularAtFor`. -/
theorem isProxRegularAtFor_def (f : H → EReal) (xBar vBar : H) :
    IsProxRegularAtFor f xBar vBar =
      (IsLocallyLowerSemicontinuousAt f xBar ∧
        vBar ∈ innerLimitingSubdiff f xBar ∧
        ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ),
          ∀ x ∈ Metric.closedBall xBar ε, ∀ x' ∈ Metric.closedBall xBar ε,
            f x ≤ (((f xBar).toReal + ε : ℝ) : EReal) →
              ∀ v ∈ innerLimitingSubdiff f x ∩ Metric.closedBall vBar ε,
                (((f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤
                  f x') := rfl

/-- Logical characterization of `VariationalAnalysis.IsProxRegularAtFor`. -/
@[simp, grind =] theorem isProxRegularAtFor_iff {f : H → EReal} {xBar vBar : H} :
    IsProxRegularAtFor f xBar vBar ↔
      IsLocallyLowerSemicontinuousAt f xBar ∧
        vBar ∈ innerLimitingSubdiff f xBar ∧
        ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ),
          ∀ x ∈ Metric.closedBall xBar ε, ∀ x' ∈ Metric.closedBall xBar ε,
            f x ≤ (((f xBar).toReal + ε : ℝ) : EReal) →
              ∀ v ∈ innerLimitingSubdiff f x ∩ Metric.closedBall vBar ε,
                (((f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤
                  f x' := Iff.rfl

/-- Local lower semicontinuity extracted from `IsProxRegularAtFor`. -/
theorem IsProxRegularAtFor.isLocallyLowerSemicontinuousAt {f : H → EReal} {xBar vBar : H}
    (h : IsProxRegularAtFor f xBar vBar) : IsLocallyLowerSemicontinuousAt f xBar := h.1

/-- Limiting subgradient membership extracted from `IsProxRegularAtFor`. -/
theorem IsProxRegularAtFor.mem_innerLimitingSubdiff {f : H → EReal} {xBar vBar : H}
    (h : IsProxRegularAtFor f xBar vBar) : vBar ∈ innerLimitingSubdiff f xBar := h.2.1

/-- An extended-real function `f : H → EReal` is *prox-regular at `xBar`* if `f` is locally
lower semicontinuous at `xBar` and prox-regular at `xBar` for every
`vBar ∈ innerLimitingSubdiff f xBar`. -/
def IsProxRegularAt (f : H → EReal) (xBar : H) : Prop :=
  IsLocallyLowerSemicontinuousAt f xBar ∧
    ∀ vBar ∈ innerLimitingSubdiff f xBar, IsProxRegularAtFor f xBar vBar

/-- Definitional unfolding of `VariationalAnalysis.IsProxRegularAt`. -/
theorem isProxRegularAt_def (f : H → EReal) (xBar : H) :
    IsProxRegularAt f xBar =
      (IsLocallyLowerSemicontinuousAt f xBar ∧
        ∀ vBar ∈ innerLimitingSubdiff f xBar, IsProxRegularAtFor f xBar vBar) := rfl

/-- Logical characterization of `VariationalAnalysis.IsProxRegularAt`. -/
@[simp, grind =] theorem isProxRegularAt_iff {f : H → EReal} {xBar : H} :
    IsProxRegularAt f xBar ↔
      IsLocallyLowerSemicontinuousAt f xBar ∧
        ∀ vBar ∈ innerLimitingSubdiff f xBar, IsProxRegularAtFor f xBar vBar := Iff.rfl

/-- Local lower semicontinuity extracted from `IsProxRegularAt`. -/
theorem IsProxRegularAt.isLocallyLowerSemicontinuousAt {f : H → EReal} {xBar : H}
    (h : IsProxRegularAt f xBar) : IsLocallyLowerSemicontinuousAt f xBar := h.1

/-- Pointwise prox-regularity at `xBar` for a given limiting subgradient. -/
theorem IsProxRegularAt.for_mem {f : H → EReal} {xBar vBar : H}
    (h : IsProxRegularAt f xBar) (hv : vBar ∈ innerLimitingSubdiff f xBar) :
    IsProxRegularAtFor f xBar vBar := h.2 vBar hv

/-- Every limiting subgradient for which `f` is prox-regular at `xBar` is a Fréchet
subgradient at `xBar`. -/
theorem IsProxRegularAtFor.mem_innerFrechetSubdiff {f : H → EReal} {xBar vBar : H}
    (h : IsProxRegularAtFor f xBar vBar) : vBar ∈ innerFrechetSubdiff f xBar := by
  rcases h with ⟨hlsc, hvBar, ε, hε, r, hr, hquad⟩
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hlsc.ne_bot, hlsc.ne_top, fun η hη ↦ ⟨min ε (2 * η / (r + 1)),
    lt_min hε (div_pos (by positivity) (by linarith)), fun y hy ↦ ?_⟩⟩
  have hy_ball : y ∈ Metric.closedBall xBar ε :=
    Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hy.le.trans (min_le_left _ _))
  have hxBar_le : f xBar ≤ (((f xBar).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hlsc.ne_top hlsc.ne_bot]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  refine le_trans ?_ (hquad xBar (Metric.mem_closedBall_self hε.le) y hy_ball hxBar_le vBar
    ⟨hvBar, Metric.mem_closedBall_self hε.le⟩)
  rw [EReal.coe_le_coe_iff]
  have hr_le : r / 2 ≤ (r + 1) / 2 := by linarith
  have hnorm_le : ‖y - xBar‖ ≤ 2 * η / (r + 1) := hy.le.trans (min_le_right _ _)
  have hmul : (r / 2) * ‖y - xBar‖ ≤ η := by
    calc (r / 2) * ‖y - xBar‖
        ≤ ((r + 1) / 2) * (2 * η / (r + 1)) :=
          mul_le_mul hr_le hnorm_le (norm_nonneg _) (by positivity)
      _ = η := by field_simp [show r + 1 ≠ 0 by linarith]
  have hsq : (r / 2) * ‖y - xBar‖ ^ 2 ≤ η * ‖y - xBar‖ := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  linarith

/-- If `f` is prox-regular at `xBar`, then `innerLimitingSubdiff f xBar` coincides with
`innerFrechetSubdiff f xBar` (lower regularity). -/
theorem IsProxRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff {f : H → EReal} {xBar : H}
    (h : IsProxRegularAt f xBar) :
    innerLimitingSubdiff f xBar = innerFrechetSubdiff f xBar :=
  Subset.antisymm (fun _ hv ↦ (h.for_mem hv).mem_innerFrechetSubdiff)
    (innerFrechetSubdiff_subset_innerLimitingSubdiff f xBar)

/-- If `f` is prox-regular at `xBar`, then `innerLimitingSubdiff f xBar` is convex. -/
theorem IsProxRegularAt.convex_innerLimitingSubdiff {f : H → EReal} {xBar : H}
    (h : IsProxRegularAt f xBar) : Convex ℝ (innerLimitingSubdiff f xBar) := by
  rw [h.innerLimitingSubdiff_eq_innerFrechetSubdiff]; exact convex_innerFrechetSubdiff f xBar

end ProxRegularity

/-! ### Upper Directional Derivative -/
section UpperDirDeriv
section Algebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The upper Dini directional derivative `f'(x; d) ∈ EReal` of `f : E → ℝ` at `x : E` in
direction `d : E`, defined as `limsup_{t → 0⁺} (f (x + t • d) - f x) / t`. -/
noncomputable def upperDirDeriv (f : E → ℝ) (x d : E) : EReal :=
  Filter.limsup (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `VariationalAnalysis.upperDirDeriv`. -/
theorem upperDirDeriv_def (f : E → ℝ) (x d : E) :
    upperDirDeriv f x d =
      Filter.limsup (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := rfl

/-- Evaluation formula for `VariationalAnalysis.upperDirDeriv`. -/
theorem upperDirDeriv_apply (f : E → ℝ) (x d : E) :
    upperDirDeriv f x d =
      Filter.limsup (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := rfl

/-- In direction `0`, the upper directional derivative vanishes. -/
@[simp] theorem upperDirDeriv_zero_right (f : E → ℝ) (x : E) : upperDirDeriv f x 0 = 0 := by
  simp [upperDirDeriv_def]

/-- The upper directional derivative of the zero function vanishes identically. -/
@[simp] theorem upperDirDeriv_zero_left (x d : E) : upperDirDeriv (0 : E → ℝ) x d = 0 := by
  simp [upperDirDeriv_def]

/-- The upper directional derivative of a constant function vanishes identically. -/
@[simp] theorem upperDirDeriv_const (c : ℝ) (x d : E) : upperDirDeriv (fun _ : E ↦ c) x d = 0 := by
  simp [upperDirDeriv_def]

/-- Positive homogeneity of `upperDirDeriv` in the direction argument (`0 < c`). -/
theorem upperDirDeriv_smul_right_of_pos (f : E → ℝ) (x d : E) {c : ℝ} (hc : 0 < c) :
    upperDirDeriv f x (c • d) = (c : EReal) * upperDirDeriv f x d := by
  have hle : ∀ (w : E) {a : ℝ}, 0 < a →
      upperDirDeriv f x (a • w) ≤ (a : EReal) * upperDirDeriv f x w := fun w {a} ha ↦ by
    have h0 : Tendsto (fun t : ℝ ↦ a * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ a * t) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hc.tendsto 0
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a * t ∈ Ioi (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact mul_pos ha ht
    have hscale : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds, hpos_ev⟩
    have hcomp := limsup_comp_le_of_tendsto hscale
      (fun t : ℝ ↦ (((f (x + t • w) - f x) / t : ℝ) : EReal))
    rw [upperDirDeriv_def, upperDirDeriv_def]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hcomp (EReal.coe_nonneg.2 ha.le))
    rw [← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha.le)
      (EReal.coe_ne_top a)]
    congr 1; ext t
    rw [← EReal.coe_mul, smul_smul, mul_comm t a, mul_div_assoc', mul_div_mul_left _ _ ha.ne']
  refine le_antisymm (hle d hc) ?_
  have hinv := hle (c • d) (inv_pos.2 hc)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  exact (mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.2 hc.le)).trans_eq
    (ereal_coe_pos_mul_inv_cancel hc _)

/-- Nonnegative homogeneity of `upperDirDeriv` in the direction argument (`0 ≤ c`). -/
theorem upperDirDeriv_smul_right_of_nonneg (f : E → ℝ) (x d : E) {c : ℝ} (hc : 0 ≤ c) :
    upperDirDeriv f x (c • d) = (c : EReal) * upperDirDeriv f x d := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · exact upperDirDeriv_smul_right_of_pos f x d hc_pos

/-- Positive homogeneity of `upperDirDeriv` in the function argument (`0 < c`). -/
theorem upperDirDeriv_smul_left_of_pos (f : E → ℝ) {c : ℝ} (hc : 0 < c) (x d : E) :
    upperDirDeriv (c • f) x d = (c : EReal) * upperDirDeriv f x d := by
  rw [upperDirDeriv_def, upperDirDeriv_def,
    ← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)]
  congr 1; ext t; rw [← EReal.coe_mul]
  change (((c * f (x + t • d) - c * f x) / t : ℝ) : EReal) = _
  congr 1; ring

/-- General subadditivity of `upperDirDeriv` under non-indeterminate finiteness guards. -/
theorem upperDirDeriv_add_le_of_ne (f g : E → ℝ) (x d : E)
    (h1 : upperDirDeriv f x d ≠ ⊥ ∨ upperDirDeriv g x d ≠ ⊤)
    (h2 : upperDirDeriv f x d ≠ ⊤ ∨ upperDirDeriv g x d ≠ ⊥) :
    upperDirDeriv (f + g) x d ≤ upperDirDeriv f x d + upperDirDeriv g x d := by
  have hdecomp :
      (fun t : ℝ ↦ ((((f + g) (x + t • d) - (f + g) x) / t : ℝ) : EReal)) =
        (fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal)) +
        (fun t : ℝ ↦ (((g (x + t • d) - g x) / t : ℝ) : EReal)) := by
    ext t
    change (((f (x + t • d) + g (x + t • d) - (f x + g x)) / t : ℝ) : EReal) =
      (((f (x + t • d) - f x) / t : ℝ) : EReal) + (((g (x + t • d) - g x) / t : ℝ) : EReal)
    rw [← EReal.coe_add]; congr 1; ring
  rw [upperDirDeriv_def, hdecomp]; exact EReal.limsup_add_le h1 h2

end Algebraic

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `upperDirDeriv` is always bounded above by `clarkeDirDeriv`. -/
theorem upperDirDeriv_le_clarkeDirDeriv (f : E → ℝ) (x d : E) :
    upperDirDeriv f x d ≤ clarkeDirDeriv f x d := by
  rw [upperDirDeriv_def, clarkeDirDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal))

private lemma eventually_abs_slice_diff_quotient_le {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (d : E) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |(f (x + t • d) - f x) / t| ≤ K * ‖d‖ := by
  rcases hf with ⟨_, U, hU, hlip⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < ‖d‖ + 1))] with t ⟨ht0, ht1⟩
  have hxt_mem : x + t • d ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖d‖ ≤ t * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ < (r / (‖d‖ + 1)) * (‖d‖ + 1) := mul_lt_mul_of_pos_right ht1 (by positivity)
      _ = r := div_mul_cancel₀ r (by positivity)
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  calc |f (x + t • d) - f x|
      ≤ K * ‖x + t • d - x‖ := hlip _ hxt_mem _ (mem_of_mem_nhds hU)
    _ = K * ‖d‖ * t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]; ring

/-- Lower Lipschitz bound `-(K * ‖d‖) ≤ upperDirDeriv f x d` under
`IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.neg_mul_norm_le_upperDirDeriv {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (d : E) :
    ((-(K * ‖d‖) : ℝ) : EReal) ≤ upperDirDeriv f x d :=
  ereal_le_limsup_of_eventually_le <|
    (eventually_abs_slice_diff_quotient_le hf d).mono fun _ ht ↦
      EReal.coe_le_coe_iff.2 (abs_le.1 ht).1

/-- Upper Lipschitz bound `upperDirDeriv f x d ≤ K * ‖d‖` under
`IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.upperDirDeriv_le_mul_norm {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (d : E) :
    upperDirDeriv f x d ≤ ((K * ‖d‖ : ℝ) : EReal) :=
  ereal_limsup_le_of_eventually_le <|
    (eventually_abs_slice_diff_quotient_le hf d).mono fun _ ht ↦
      EReal.coe_le_coe_iff.2 (abs_le.1 ht).2

/-- Under `IsLocallyLipschitzWithAt K f x`, `upperDirDeriv f x d ≠ ⊥`. -/
theorem IsLocallyLipschitzWithAt.upperDirDeriv_ne_bot {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (d : E) : upperDirDeriv f x d ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hf.neg_mul_norm_le_upperDirDeriv d)

/-- Under `IsLocallyLipschitzWithAt K f x`, `upperDirDeriv f x d ≠ ⊤`. -/
theorem IsLocallyLipschitzWithAt.upperDirDeriv_ne_top {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (d : E) : upperDirDeriv f x d ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hf.upperDirDeriv_le_mul_norm d)

/-- Under `IsLocallyLipschitzWithAt K f x`, `((upperDirDeriv f x d).toReal : EReal)` equals
`upperDirDeriv f x d`. -/
theorem IsLocallyLipschitzWithAt.coe_toReal_upperDirDeriv {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (d : E) :
    ((upperDirDeriv f x d).toReal : EReal) = upperDirDeriv f x d :=
  EReal.coe_toReal (hf.upperDirDeriv_ne_top d) (hf.upperDirDeriv_ne_bot d)

/-- Sum subadditivity of `upperDirDeriv` whenever `f` or `g` is locally Lipschitz at `x`. -/
theorem upperDirDeriv_add_le {f g : E → ℝ} {x : E}
    (hfg : IsLocallyLipschitzAt f x ∨ IsLocallyLipschitzAt g x) (d : E) :
    upperDirDeriv (f + g) x d ≤ upperDirDeriv f x d + upperDirDeriv g x d := by
  rcases hfg with ⟨Kf, hKf⟩ | ⟨Kg, hKg⟩
  · exact upperDirDeriv_add_le_of_ne f g x d
      (.inl (hKf.upperDirDeriv_ne_bot d)) (.inl (hKf.upperDirDeriv_ne_top d))
  · exact upperDirDeriv_add_le_of_ne f g x d
      (.inr (hKg.upperDirDeriv_ne_top d)) (.inr (hKg.upperDirDeriv_ne_bot d))

/-- If `g : E → ℝ` has Fréchet derivative `g'` at `x`, then `upperDirDeriv g x d = g' d`. -/
theorem _root_.HasFDerivAt.upperDirDeriv_eq {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}
    (hg : HasFDerivAt g g' x) (d : E) :
    upperDirDeriv g x d = (g' d : EReal) := by
  have hlim : Tendsto (fun t : ℝ ↦ (g (x + t • d) - g x) / t) (𝓝[>] (0 : ℝ)) (𝓝 (g' d)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hc : Continuous (fun t : ℝ ↦ x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpath : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using hc.tendsto (0 : ℝ)
    have hev_x := hpath.eventually
      (hg.isLittleO.bound (div_pos hε (by positivity : 0 < ‖d‖ + 1)))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      hev_x.filter_mono nhdsWithin_le_nhds] with t ht0 ht_bd
    have ht_pos : 0 < t := ht0
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
      Real.norm_eq_abs, g'.map_smul, smul_eq_mul] at ht_bd
    rw [Real.dist_eq, show (g (x + t • d) - g x) / t - g' d =
      (g (x + t • d) - g x - t * g' d) / t by field_simp [ht_pos.ne'],
      abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    calc |g (x + t • d) - g x - t * g' d|
        ≤ (ε / (‖d‖ + 1)) * (t * ‖d‖) := ht_bd
      _ < (ε / (‖d‖ + 1)) * (t * (‖d‖ + 1)) := by
          have : 0 < ε / (‖d‖ + 1) := div_pos hε (by positivity); nlinarith
      _ = ε * t := by field_simp [show ‖d‖ + 1 ≠ 0 by positivity]
  exact ((continuous_coe_real_ereal.tendsto (g' d)).comp hlim).limsup_eq

/-- Exact addition rule with a Fréchet-differentiable perturbation: if `HasFDerivAt g g' x`, then
`upperDirDeriv (f + g) x d = upperDirDeriv f x d + (g' d : EReal)`. -/
theorem upperDirDeriv_add_of_hasFDerivAt {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}
    (hg : HasFDerivAt g g' x) (d : E) :
    upperDirDeriv (f + g) x d = upperDirDeriv f x d + (g' d : EReal) := by
  have hg_neg : HasFDerivAt (-g) (-g') x := hg.neg
  have h1 : upperDirDeriv (f + g) x d ≤ upperDirDeriv f x d + (g' d : EReal) := by
    have hle := upperDirDeriv_add_le_of_ne f g x d
      (.inr (by rw [hg.upperDirDeriv_eq d]; exact EReal.coe_ne_top _))
      (.inr (by rw [hg.upperDirDeriv_eq d]; exact EReal.coe_ne_bot _))
    rwa [hg.upperDirDeriv_eq d] at hle
  have h2 : upperDirDeriv f x d ≤ upperDirDeriv (f + g) x d + ((-g' d : ℝ) : EReal) := by
    have hle := upperDirDeriv_add_le_of_ne (f + g) (-g) x d
      (.inr (by rw [hg_neg.upperDirDeriv_eq d]; exact EReal.coe_ne_top _))
      (.inr (by rw [hg_neg.upperDirDeriv_eq d]; exact EReal.coe_ne_bot _))
    rwa [add_neg_cancel_right, hg_neg.upperDirDeriv_eq d, neg_apply] at hle
  have h3 : upperDirDeriv f x d + (g' d : EReal) ≤ upperDirDeriv (f + g) x d := by
    have hadd := add_le_add h2 (le_rfl : (g' d : EReal) ≤ (g' d : EReal))
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd
  exact le_antisymm h1 h3

end Normed
end UpperDirDeriv

/-! ### Locally Lipschitz Prox-Regular Subdifferentials and Directional Derivatives -/
section Dire01
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- For a locally Lipschitz function `f : H → ℝ` on a finite-dimensional real inner product space
that is prox-regular at `xBar`, `innerLimitingSubdiff` agrees with `clarkeGradSubdiff`. -/
theorem IsProxRegularAt.innerLimitingSubdiff_eq_clarkeGradSubdiff {f : H → ℝ} {xBar : H}
    (hf_lip : IsLocallyLipschitzAt f xBar)
    (hf_prox : IsProxRegularAt (fun z ↦ (f z : EReal)) xBar) :
    innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar = clarkeGradSubdiff f xBar := by
  rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hf_lip,
    hf_prox.convex_innerLimitingSubdiff.convexHull_eq]

/-- For a locally Lipschitz function `f : H → ℝ` on a finite-dimensional real inner product space
that is prox-regular at `xBar`, `convexHull ℝ (innerLimitingSubdiff (-f) xBar) =
-innerLimitingSubdiff f xBar`. -/
theorem IsProxRegularAt.convexHull_innerLimitingSubdiff_neg {f : H → ℝ} {xBar : H}
    (hf_lip : IsLocallyLipschitzAt f xBar)
    (hf_prox : IsProxRegularAt (fun z ↦ (f z : EReal)) xBar) :
    convexHull ℝ (innerLimitingSubdiff (fun z ↦ (-f z : EReal)) xBar) =
      -innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar := by
  have hneg_eq : (fun z ↦ (-f z : EReal)) = fun z ↦ ((-f) z : EReal) := rfl
  rw [hneg_eq, ← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hf_lip.neg,
    clarkeGradSubdiff_neg, hf_prox.innerLimitingSubdiff_eq_clarkeGradSubdiff hf_lip]

/-- Containment `innerLimitingSubdiff (-f) xBar ⊆ -innerLimitingSubdiff f xBar` for locally
Lipschitz prox-regular `f` on a finite-dimensional real inner product space. -/
theorem IsProxRegularAt.innerLimitingSubdiff_neg_subset {f : H → ℝ} {xBar : H}
    (hf_lip : IsLocallyLipschitzAt f xBar)
    (hf_prox : IsProxRegularAt (fun z ↦ (f z : EReal)) xBar) :
    innerLimitingSubdiff (fun z ↦ (-f z : EReal)) xBar ⊆
      -innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar := by
  rw [← hf_prox.convexHull_innerLimitingSubdiff_neg hf_lip]; exact subset_convexHull ℝ _

/-- Upper directional derivative representation `(-f)'(xBar; d) =
inf {⟪w, d⟫ | w ∈ -innerLimitingSubdiff f xBar}` for locally Lipschitz prox-regular `f`. -/
theorem IsProxRegularAt.upperDirDeriv_neg_eq_sInf_neg_innerLimitingSubdiff {f : H → ℝ} {xBar : H}
    (hf_lip : IsLocallyLipschitzAt f xBar)
    (hf_prox : IsProxRegularAt (fun z ↦ (f z : EReal)) xBar) (d : H) :
    upperDirDeriv (-f) xBar d =
      ((sInf ((fun w : H ↦ ⟪w, d⟫_ℝ) '' (-innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar)) :
        ℝ) : EReal) := by
  let S : Set H := -innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar
  have hS_eq : S = clarkeGradSubdiff (-f) xBar := by
    dsimp only [S]
    rw [clarkeGradSubdiff_neg, hf_prox.innerLimitingSubdiff_eq_clarkeGradSubdiff hf_lip]
  obtain ⟨K, hK⟩ := hf_lip
  have hlip : IsLocallyLipschitzAt f xBar := ⟨K, hK⟩
  have hS_ne : S.Nonempty := hS_eq ▸ hK.neg.nonempty_clarkeGradSubdiff
  have hS_bdd : BddBelow ((fun w : H ↦ ⟪w, d⟫_ℝ) '' S) := by
    refine ⟨-(K * ‖d‖), fun _ ⟨w, hw, h⟩ ↦ h ▸ ?_⟩
    have habs := (abs_real_inner_le_norm w d).trans
      (mul_le_mul_of_nonneg_right (hK.neg.norm_le_of_mem_clarkeGradSubdiff (hS_eq ▸ hw))
        (norm_nonneg d))
    linarith [neg_le_abs ⟪w, d⟫_ℝ]
  have hupp_le : ∀ w ∈ S, upperDirDeriv (-f) xBar d ≤ (⟪w, d⟫_ℝ : EReal) := fun w hw ↦ by
    have hnw : -w ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar := by simpa [S] using hw
    obtain ⟨_, _, ε, hε, r, _, hquad⟩ := hf_prox.for_mem hnw
    by_cases hd0 : d = 0
    · subst hd0; simp
    have hxBar_le : (f xBar : EReal) ≤ (((f xBar : EReal).toReal + ε : ℝ) : EReal) := by
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff]; linarith
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((((-f) (xBar + t • d) - (-f) xBar) / t : ℝ) : EReal) ≤
          ((⟪w, d⟫_ℝ + (r * t / 2) * ‖d‖ ^ 2 : ℝ) : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hε (norm_pos_iff.2 hd0))] with t ⟨ht0, ht1⟩
      have hxt_ball : xBar + t • d ∈ Metric.closedBall xBar ε := Metric.mem_closedBall.2 <| by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
        exact (mul_lt_mul_of_pos_right ht1 (norm_pos_iff.2 hd0)).le.trans_eq
          (div_mul_cancel₀ ε (norm_ne_zero_iff.2 hd0))
      have hineq := hquad xBar (Metric.mem_closedBall_self hε.le) (xBar + t • d) hxt_ball
        hxBar_le (-w) ⟨hnw, Metric.mem_closedBall_self hε.le⟩
      rw [EReal.toReal_coe, add_sub_cancel_left, real_inner_smul_right, inner_neg_left,
        norm_smul, Real.norm_of_nonneg ht0.le, mul_pow, EReal.coe_le_coe_iff] at hineq
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
      change (-f (xBar + t • d) - -f xBar) ≤ (⟪w, d⟫_ℝ + r * t / 2 * ‖d‖ ^ 2) * t; linarith
    have hc : Continuous (fun t : ℝ ↦ ⟪w, d⟫_ℝ + (r * t / 2) * ‖d‖ ^ 2) := by fun_prop
    have hlim_rhs : Tendsto (fun t : ℝ ↦ ((⟪w, d⟫_ℝ + (r * t / 2) * ‖d‖ ^ 2 : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (⟪w, d⟫_ℝ : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [upperDirDeriv_def]; exact (Filter.limsup_le_limsup hev).trans_eq hlim_rhs.limsup_eq
  have hle_sInf : upperDirDeriv (-f) xBar d ≤
      ((sInf ((fun w : H ↦ ⟪w, d⟫_ℝ) '' S) : ℝ) : EReal) := by
    rw [← hK.neg.coe_toReal_upperDirDeriv d, EReal.coe_le_coe_iff]
    exact le_csInf (hS_ne.image _) fun _ ⟨w, hw, h⟩ ↦
      h ▸ EReal.coe_le_coe_iff.1 ((hK.neg.coe_toReal_upperDirDeriv d).symm ▸ hupp_le w hw)
  refine le_antisymm hle_sInf ?_
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : (fun w : H ↦ ⟪w, (0 : H)⟫_ℝ) '' S = {0} := by
      ext r; simp only [inner_zero_right, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨w, hw⟩ := hS_ne; ⟨w, hw, h.symm⟩⟩
    rw [h0, csInf_singleton, EReal.coe_zero, upperDirDeriv_zero_right]
  have ⟨hK_nn, U, hU, hlipU⟩ := hK
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 hU
  set α : ℝ := (upperDirDeriv (-f) xBar d).toReal
  have hα_eq : upperDirDeriv (-f) xBar d = (α : EReal) := (hK.neg.coe_toReal_upperDirDeriv d).symm
  have hseq : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < (1 : ℝ) / ((k : ℝ) + 1) ∧ t * ‖d‖ < r₀ ∧
      |((-f) (xBar + t • d) - (-f) xBar) / t - α| < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hk : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hev_top := eventually_lt_of_limsup_lt (show upperDirDeriv (-f) xBar d <
      ((α + (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) by rw [hα_eq, EReal.coe_lt_coe_iff]; linarith)
    have hbot_lt : ((α - (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) < upperDirDeriv (-f) xBar d := by
      rw [hα_eq, EReal.coe_lt_coe_iff]; linarith
    have hfreq_bot : ∃ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((α - (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) <
          ((((-f) (xBar + t • d) - (-f) xBar) / t : ℝ) : EReal) := by
      by_contra hnot; push Not at hnot; exact hbot_lt.not_ge (ereal_limsup_le_of_eventually_le hnot)
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < t ∧ t < (1 : ℝ) / ((k : ℝ) + 1) ∧ t * ‖d‖ < r₀ := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        Ioo_mem_nhdsGT hk, Ioo_mem_nhdsGT (div_pos hr₀ (norm_pos_iff.2 hd0))] with t ht0 htk htr
      exact ⟨ht0, htk.2, (mul_lt_mul_of_pos_right htr.2 (norm_pos_iff.2 hd0)).trans_eq
        (div_mul_cancel₀ r₀ (norm_ne_zero_iff.2 hd0))⟩
    obtain ⟨t, h1, h2, h3⟩ := (hfreq_bot.and_eventually (hev_top.and hev_t)).exists
    rw [EReal.coe_lt_coe_iff] at h1 h2
    exact ⟨t, h3.1, h3.2.1, h3.2.2, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose t ht_pos ht_lt htd_lt ht_err using hseq
  have hseg : ∀ k : ℕ, ∃ z ∈ openSegment ℝ xBar (xBar + t k • d), ∃ g ∈ clarkeGradSubdiff f z,
      f (xBar + t k • d) - f xBar = ⟪g, xBar + t k • d - xBar⟫_ℝ := fun k ↦ by
    have hne : xBar ≠ xBar + t k • d := fun heq ↦
      (smul_eq_zero.1 (by simpa using heq.symm : t k • d = 0)).elim (ht_pos k).ne' hd0
    exact exists_mem_openSegment_inner_clarkeGradSubdiff_eq hne fun z hz ↦
      ⟨K, hK_nn, Metric.ball xBar r₀, Metric.isOpen_ball.mem_nhds
        (mem_ball_of_mem_segment_step (ht_pos k) (htd_lt k) hz),
        fun y hy w hw ↦ hlipU y (hball₀ hy) w (hball₀ hw)⟩
  choose z hz_seg g hg_mem hg_eq using hseg
  have hg_bd : ∀ k : ℕ, g k ∈ Metric.closedBall (0 : H) K := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeGradSubdiff
      ⟨hK_nn, Metric.ball xBar r₀, Metric.isOpen_ball.mem_nhds
        (mem_ball_of_mem_segment_step (ht_pos k) (htd_lt k)
          (openSegment_subset_segment ℝ xBar (xBar + t k • d) (hz_seg k))),
        fun y hy w hw ↦ hlipU y (hball₀ hy) w (hball₀ hw)⟩ (hg_mem k)
  obtain ⟨vBar, _, φ, hφ, hv_lim⟩ := (isCompact_closedBall (0 : H) K).tendsto_subseq hg_bd
  have ht_inv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hz_lim : Tendsto (fun k : ℕ ↦ z (φ k)) atTop (𝓝 xBar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.1 ht_inv_lim (ε / (‖d‖ + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨s, hs, hseq_z⟩ :=
      (segment_eq_image' ℝ xBar (xBar + t (φ k) • d)) ▸
        openSegment_subset_segment ℝ xBar (xBar + t (φ k) • d) (hz_seg (φ k))
    dsimp only at hseq_z
    rw [dist_eq_norm, ← hseq_z, add_sub_cancel_left, add_sub_cancel_left, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hs.1 (ht_pos (φ k)).le), mul_assoc]
    have hφk : (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1) < ε / (‖d‖ + 1) := by
      simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)] using
        hN (φ k) (hk.trans (hφ.id_le k))
    exact (mul_le_mul_of_nonneg_right hs.2 (mul_nonneg (ht_pos _).le (norm_nonneg d))).trans_lt <|
      (one_mul (t (φ k) * ‖d‖)).symm ▸
        ((mul_lt_mul (ht_lt (φ k)) (by linarith) (norm_pos_iff.2 hd0) (by positivity)).trans
          ((mul_lt_mul_of_pos_right hφk (by positivity)).trans_eq
            (div_mul_cancel₀ ε (by positivity))))
  have hnvBar_mem : -vBar ∈ S := by
    rw [hS_eq, clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]
    exact mem_clarkeGradSubdiff_of_tendsto hlip hz_lim hv_lim
      (Eventually.of_forall fun k ↦ hg_mem (φ k))
  have hinner_eq : ⟪-vBar, d⟫_ℝ = α := by
    have h1 : Tendsto (fun k : ℕ ↦ ⟪-g (φ k), d⟫_ℝ) atTop (𝓝 ⟪-vBar, d⟫_ℝ) :=
      ((continuous_id.inner continuous_const).tendsto (-vBar)).comp hv_lim.neg
    have hcongr : (fun k : ℕ ↦ ⟪-g (φ k), d⟫_ℝ) =
        fun k : ℕ ↦ ((-f) (xBar + t (φ k) • d) - (-f) xBar) / t (φ k) := by
      ext k; have hgk := hg_eq (φ k); rw [add_sub_cancel_left, real_inner_smul_right] at hgk
      rw [inner_neg_left]; change _ = (-f (xBar + t (φ k) • d) - -f xBar) / t (φ k)
      rw [eq_div_iff (ht_pos (φ k)).ne']; linarith
    refine tendsto_nhds_unique h1 (hcongr.symm ▸ Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht_inv_lim ε hε
    exact ⟨N, fun k hk ↦ (ht_err (φ k)).trans <| by
      simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)] using
        hN (φ k) (hk.trans (hφ.id_le k))⟩
  rw [hα_eq, EReal.coe_le_coe_iff, ← hinner_eq]; exact csInf_le hS_bdd ⟨-vBar, hnvBar_mem, rfl⟩

/-- Upper directional derivative representation `(-f)'(xBar; d) =
inf {⟪w, d⟫ | w ∈ innerLimitingSubdiff (-f) xBar}` for locally Lipschitz prox-regular `f`. -/
theorem IsProxRegularAt.upperDirDeriv_neg_eq_sInf_innerLimitingSubdiff_neg {f : H → ℝ} {xBar : H}
    (hf_lip : IsLocallyLipschitzAt f xBar)
    (hf_prox : IsProxRegularAt (fun z ↦ (f z : EReal)) xBar) (d : H) :
    upperDirDeriv (-f) xBar d =
      ((sInf ((fun w : H ↦ ⟪w, d⟫_ℝ) ''
        innerLimitingSubdiff (fun z ↦ (-f z : EReal)) xBar) : ℝ) : EReal) := by
  let S : Set H := innerLimitingSubdiff (fun z ↦ (-f z : EReal)) xBar
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have hco := hf_prox.convexHull_innerLimitingSubdiff_neg hf_lip
    change convexHull ℝ S = -innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar at hco
    rw [h, convexHull_empty, eq_comm, Set.neg_eq_empty,
      hf_prox.innerLimitingSubdiff_eq_clarkeGradSubdiff hf_lip] at hco
    exact hf_lip.nonempty_clarkeGradSubdiff.ne_empty hco
  have hS_bdd : BddBelow ((fun w : H ↦ ⟪w, d⟫_ℝ) '' S) := by
    obtain ⟨K, hK⟩ := hf_lip; refine ⟨-(K * ‖d‖), fun _ ⟨w, hw, h⟩ ↦ h ▸ ?_⟩
    have hw_clarke : w ∈ clarkeGradSubdiff (-f) xBar := by
      rw [clarkeGradSubdiff_neg, ← hf_prox.innerLimitingSubdiff_eq_clarkeGradSubdiff ⟨K, hK⟩]
      exact hf_prox.innerLimitingSubdiff_neg_subset ⟨K, hK⟩ hw
    have habs := (abs_real_inner_le_norm w d).trans
      (mul_le_mul_of_nonneg_right (hK.neg.norm_le_of_mem_clarkeGradSubdiff hw_clarke)
        (norm_nonneg d))
    linarith [neg_le_abs ⟪w, d⟫_ℝ]
  have hlow : ∀ y ∈ (fun w : H ↦ ⟪w, d⟫_ℝ) '' convexHull ℝ S,
      sInf ((fun w : H ↦ ⟪w, d⟫_ℝ) '' S) ≤ y := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ι, _, c, z, hc_nn, hc_sum, hzS, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hw
    dsimp only; rw [sum_inner]
    calc sInf ((fun w : H ↦ ⟪w, d⟫_ℝ) '' S)
        = ∑ i : ι, c i * sInf ((fun w : H ↦ ⟪w, d⟫_ℝ) '' S) := by
          rw [← Finset.sum_mul, hc_sum, one_mul]
      _ ≤ ∑ i : ι, ⟪c i • z i, d⟫_ℝ := Finset.sum_le_sum fun i _ ↦ by
          rw [real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd ⟨z i, hzS i, rfl⟩) (hc_nn i)
  rw [hf_prox.upperDirDeriv_neg_eq_sInf_neg_innerLimitingSubdiff hf_lip d,
    ← hf_prox.convexHull_innerLimitingSubdiff_neg hf_lip]
  congr 1; exact le_antisymm
    (csInf_le_csInf ⟨_, hlow⟩ (hS_ne.image _) (Set.image_mono (subset_convexHull ℝ S)))
    (le_csInf ((hS_ne.image _).mono (Set.image_mono (subset_convexHull ℝ S))) hlow)

end Dire01

/-! ### Prox-Regularity Constructors, Smooth Perturbation, and Composition -/
section Constructors
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every finite convex continuous function `f : H → ℝ` is prox-regular at every point (with
modulus `r = 0`). -/
theorem isProxRegularAt_of_convexOn_continuousOn {f : H → ℝ} {xBar : H}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousOn f Set.univ) :
    IsProxRegularAt (fun z ↦ (f z : EReal)) xBar := by
  have hcont_all : Continuous f := continuousOn_univ.1 hcont
  have hlip : IsLocallyLipschitzAt f xBar :=
    isLocallyLipschitzAt_of_convexOn_of_continuousAt hf hcont_all.continuousAt
  refine ⟨hlip.isLocallyLowerSemicontinuousAt_coe, fun vBar hvBar ↦
    ⟨hlip.isLocallyLowerSemicontinuousAt_coe, hvBar, 1, zero_lt_one, 0, le_rfl, ?_⟩⟩
  intro x _ x' _ _ v ⟨hv, _⟩
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hv
  rcases hv with ⟨_, _, u, η, hmem, hu, _, hη⟩
  have hsub : ∀ n, f (u n) + η n (x' - u n) ≤ f x' := fun n ↦ by
    have hηn := hmem n
    rw [frechetSubdiff_eq_subdifferential_of_convex_epigraph (convex_epigraph_coe_of_convexOn hf)]
      at hηn
    exact (TauCeti.mem_subdifferential_coe_iff (evalPairing H) f).1 hηn x'
  have hlim_lhs : Tendsto (fun n ↦ f (u n) + η n (x' - u n)) atTop (𝓝 (f x + ⟪v, x' - x⟫_ℝ)) := by
    have h2 := (isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ v, x' - x)).comp
      (hη.prodMk_nhds (tendsto_const_nhds.sub hu))
    simpa [innerSL_apply_apply] using ((hcont_all.tendsto x).comp hu).add h2
  have hle := le_of_tendsto hlim_lhs (Eventually.of_forall hsub)
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]; linarith

/-- Convexity on `Set.univ` together with continuity at `xBar` implies prox-regularity at
`xBar`. -/
theorem isProxRegularAt_of_convexOn_continuousAt {f : H → ℝ} {xBar : H}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f xBar) :
    IsProxRegularAt (fun z ↦ (f z : EReal)) xBar := by
  refine isProxRegularAt_of_convexOn_continuousOn hf
    (((hf.continuousOn_tfae isOpen_univ Set.univ_nonempty).out 3 2).mp ?_)
  exact ⟨xBar, mem_univ xBar, hcont⟩

/-- Adding a $C^{1,1}$ function (given by an explicit gradient field locally Lipschitz at `xBar`)
preserves prox-regularity at `xBar`. -/
theorem IsProxRegularAt.add_of_localLipschitzGrad {f : H → EReal} {g : H → ℝ} {grad : H → H}
    {xBar : H} (hf : IsProxRegularAt f xBar)
    (hgrad : ∀ᶠ x in 𝓝 xBar, HasFDerivAt g (innerSL ℝ (grad x)) x)
    (hlip : LocallyLipschitzAt grad xBar) :
    IsProxRegularAt (fun z ↦ f z + (g z : EReal)) xBar := by
  obtain ⟨L, U₁, hU₁, hlipU₁⟩ := hlip
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU₁ hgrad)
  have hg_cont : ContinuousOn g (Metric.ball xBar r₀) := fun z hz ↦
    (hball₀ hz).2.continuousAt.continuousWithinAt
  have hlsc := isLocallyLowerSemicontinuousAt_add_coe_of_continuousOn
    hf.isLocallyLowerSemicontinuousAt (Metric.ball_mem_nhds xBar hr₀) hg_cont
  have hfderiv_eq : ∀ z ∈ Metric.ball xBar r₀, fderiv ℝ g z = innerSL ℝ (grad z) := fun z hz ↦
    (hball₀ hz).2.fderiv
  have hfderiv_cont : ∀ z ∈ Metric.ball xBar r₀, ContinuousAt (fderiv ℝ g) z := fun z hz ↦
    ContinuousAt.congr ((innerSL ℝ).continuous.continuousAt.comp
      (hlipU₁.continuousOn.continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
        fun y hy ↦ (hball₀ hy).1)))
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦ (hfderiv_eq y hy).symm)
  have hdiff_ev : ∀ z ∈ Metric.ball xBar r₀, ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y := fun z hz ↦
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦
      (hball₀ hy).2.differentiableAt
  refine ⟨hlsc, fun wBar hwBar ↦ ⟨hlsc, hwBar, ?_⟩⟩
  have hvBar_dual : innerSL ℝ (wBar - grad xBar) ∈ limitingSubdiff f xBar := by
    rw [map_sub, ← hfderiv_eq xBar (Metric.mem_ball_self hr₀)]
    exact (mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv
      (hdiff_ev xBar (Metric.mem_ball_self hr₀))
      (hfderiv_cont xBar (Metric.mem_ball_self hr₀))).1 hwBar
  obtain ⟨_, _, ε₁, hε₁, r₁, hr₁, hquad⟩ := hf.for_mem hvBar_dual
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Metric.ball_mem_nhds xBar hr₀)
    (Filter.inter_mem ((hg_cont.continuousAt (Metric.ball_mem_nhds xBar hr₀)).tendsto.eventually
      (Metric.ball_mem_nhds (g xBar) (half_pos hε₁)))
      ((hlipU₁.continuousOn.continuousAt hU₁).tendsto.eventually
        (Metric.ball_mem_nhds (grad xBar) (half_pos hε₁)))))
  let ε : ℝ := min (min (δ / 2) ε₁) (ε₁ / 2)
  refine ⟨ε, lt_min (lt_min (half_pos hδ) hε₁) (half_pos hε₁), r₁ + L, add_nonneg hr₁ L.coe_nonneg,
    fun x hx x' hx' hfx_le w ⟨hw, hw_ball⟩ ↦ ?_⟩
  have hcb_sub_ball : Metric.closedBall xBar ε ⊆ Metric.ball xBar δ := fun z hz ↦
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
      (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)))
  have hx_δ := hcb_sub_ball hx; have hx_r₀ := (hball_δ hx_δ).1
  have hx'_r₀ := (hball_δ (hcb_sub_ball hx')).1
  have hv_mem : w - grad x ∈ innerLimitingSubdiff f x := by
    rw [mem_innerLimitingSubdiff_iff, map_sub, ← hfderiv_eq x hx_r₀]
    exact (mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv
      (hdiff_ev x hx_r₀) (hfderiv_cont x hx_r₀)).1 hw
  have hv_ball : w - grad x ∈ Metric.closedBall (wBar - grad xBar) ε₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hw_dist : ‖w - wBar‖ ≤ ε₁ / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (Metric.mem_closedBall.1 hw_ball).trans (min_le_right _ _)
    have hg_dist : ‖grad x - grad xBar‖ < ε₁ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hball_δ hx_δ).2.2
    rw [show (w - grad x) - (wBar - grad xBar) = (w - wBar) - (grad x - grad xBar) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hfx_ε₁ : f x ≤ (((f xBar).toReal + ε₁ : ℝ) : EReal) := by
    have hfx_sum_eq : f x + (g x : EReal) = (((f x).toReal + g x : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hv_mem.2.1 hv_mem.1, ← EReal.coe_add]
    have hxBar_sum_eq : f xBar + (g xBar : EReal) = (((f xBar).toReal + g xBar : ℝ) : EReal) := by
      conv_lhs =>
        rw [← EReal.coe_toReal hf.isLocallyLowerSemicontinuousAt.ne_top
          hf.isLocallyLowerSemicontinuousAt.ne_bot, ← EReal.coe_add]
    dsimp only at hfx_le
    rw [hfx_sum_eq, hxBar_sum_eq, EReal.toReal_coe, EReal.coe_le_coe_iff] at hfx_le
    have hg_diff : |g x - g xBar| < ε₁ / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using (hball_δ hx_δ).2.1
    conv_lhs => rw [← EReal.coe_toReal hv_mem.2.1 hv_mem.1]
    exact EReal.coe_le_coe_iff.2 (by linarith [(abs_lt.1 hg_diff).1,
      (min_le_right (min (δ / 2) ε₁) (ε₁ / 2) : ε ≤ ε₁ / 2)])
  have hquad_f := hquad x (Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hx).trans
    ((min_le_left _ _).trans (min_le_right _ _)))) x'
    (Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hx').trans
      ((min_le_left _ _).trans (min_le_right _ _)))) hfx_ε₁ (w - grad x) ⟨hv_mem, hv_ball⟩
  have hquad_g : g x + ⟪grad x, x' - x⟫_ℝ - ((L : ℝ) / 2) * ‖x' - x‖ ^ 2 ≤ g x' := by
    have hlip_fderiv : ∀ y ∈ Metric.ball xBar r₀, ∀ z ∈ Metric.ball xBar r₀,
        ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ (L : ℝ) * ‖y - z‖ := fun y hy z hz ↦ by
      rw [hfderiv_eq y hy, hfderiv_eq z hz, ← map_sub]
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        simpa only [Real.norm_eq_abs, innerSL_apply_apply] using
          abs_real_inner_le_norm (grad y - grad z) v).trans ?_
      simpa [dist_eq_norm] using hlipU₁.dist_le_mul y (hball₀ hy).1 z (hball₀ hz).1
    have htay := norm_sub_sub_fderiv_le_of_lipschitzOn (convex_ball xBar r₀)
      (fun z hz ↦ (hball₀ hz).2.differentiableAt.hasFDerivAt) hlip_fderiv hx_r₀ hx'_r₀
    rw [hfderiv_eq x hx_r₀, innerSL_apply_apply, Real.norm_eq_abs] at htay
    linarith [(abs_le.1 htay).1]
  have hsum_x : (f x + (g x : EReal)).toReal = (f x).toReal + g x := by
    conv_lhs => rw [← EReal.coe_toReal hv_mem.2.1 hv_mem.1, ← EReal.coe_add, EReal.toReal_coe]
  rw [hsum_x, show (f x).toReal + g x + ⟪w, x' - x⟫_ℝ - ((r₁ + L) / 2) * ‖x' - x‖ ^ 2 =
      ((f x).toReal + ⟪w - grad x, x' - x⟫_ℝ - (r₁ / 2) * ‖x' - x‖ ^ 2) +
        (g x + ⟪grad x, x' - x⟫_ℝ - ((L : ℝ) / 2) * ‖x' - x‖ ^ 2) by
    rw [inner_sub_left]; ring, EReal.coe_add]
  exact add_le_add hquad_f (EReal.coe_le_coe_iff.2 hquad_g)

/-- In a Hilbert space, adding a differentiable function with locally Lipschitz Fréchet derivative
preserves prox-regularity at `xBar`. -/
theorem IsProxRegularAt.add_of_localLipschitz_fderiv [CompleteSpace H] {f : H → EReal}
    {g : H → ℝ} {xBar : H} (hf : IsProxRegularAt f xBar)
    (hdiff : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ g x)
    (hlip : LocallyLipschitzAt (fderiv ℝ g) xBar) :
    IsProxRegularAt (fun z ↦ f z + (g z : EReal)) xBar := by
  let grad : H → H := fun x ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ g x)
  refine hf.add_of_localLipschitzGrad (hdiff.mono fun x hx ↦ by
    rw [show innerSL ℝ (grad x) = fderiv ℝ g x from innerSL_toDual_symm _]; exact hx.hasFDerivAt) ?_
  obtain ⟨K, U, hU, hlipU⟩ := hlip
  refine ⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa [grad, dist_eq_norm, ← map_sub] using hlipU.dist_le_mul x hx y hy

/-- Adding a globally `L`-smooth function (`TauCeti.HasLipschitzGrad`) preserves prox-regularity
at `xBar`. -/
theorem IsProxRegularAt.add_of_hasLipschitzGrad {L : ℝ} {f : H → EReal} {g : H → ℝ} {grad : H → H}
    {xBar : H} (hf : IsProxRegularAt f xBar) (hg : TauCeti.HasLipschitzGrad L g grad) :
    IsProxRegularAt (fun z ↦ f z + (g z : EReal)) xBar :=
  hf.add_of_localLipschitzGrad (Eventually.of_forall hg.hasFDerivAt)
    ((LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hg.nonneg] using hg.lipschitz x y).locallyLipschitzAt
      xBar)

/-- Any function `g : H → ℝ` differentiable near `xBar` with locally Lipschitz gradient field is
prox-regular at `xBar`. -/
theorem isProxRegularAt_of_localLipschitzGrad {g : H → ℝ} {grad : H → H} {xBar : H}
    (hgrad : ∀ᶠ x in 𝓝 xBar, HasFDerivAt g (innerSL ℝ (grad x)) x)
    (hlip : LocallyLipschitzAt grad xBar) :
    IsProxRegularAt (fun z ↦ (g z : EReal)) xBar := by
  simpa using (isProxRegularAt_of_convexOn_continuousOn (H := H) (xBar := xBar)
    (convexOn_const 0 convex_univ) continuousOn_const).add_of_localLipschitzGrad hgrad hlip

/-- In a Hilbert space, any function `g : H → ℝ` differentiable near `xBar` with locally
Lipschitz Fréchet derivative is prox-regular at `xBar`. -/
theorem isProxRegularAt_of_localLipschitz_fderiv [CompleteSpace H] {g : H → ℝ} {xBar : H}
    (hdiff : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ g x)
    (hlip : LocallyLipschitzAt (fderiv ℝ g) xBar) :
    IsProxRegularAt (fun z ↦ (g z : EReal)) xBar := by
  simpa using (isProxRegularAt_of_convexOn_continuousOn (H := H) (xBar := xBar)
    (convexOn_const 0 convex_univ) continuousOn_const).add_of_localLipschitz_fderiv hdiff hlip

/-- Any globally `L`-smooth function (`TauCeti.HasLipschitzGrad`) is prox-regular everywhere. -/
theorem _root_.TauCeti.HasLipschitzGrad.isProxRegularAt {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) (xBar : H) :
    IsProxRegularAt (fun z ↦ (g z : EReal)) xBar :=
  isProxRegularAt_of_localLipschitzGrad (Eventually.of_forall hg.hasFDerivAt)
    ((LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hg.nonneg] using hg.lipschitz x y).locallyLipschitzAt
      xBar)

end Constructors

section BernardThibault

/-- **Bernard–Thibault composition theorem** (`[MR2069350, Prop. 2.3]`): if `ψ : H₂ → ℝ` is
continuous and convex and `G : H₁ → H₂` is differentiable near `xBar` with locally Lipschitz
Fréchet derivative around `xBar`, then `x ↦ (ψ (G x) : EReal)` is prox-regular at `xBar`. -/
theorem isProxRegularAt_convex_comp_of_localLipschitz_fderiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {ψ : H₂ → ℝ} {G : H₁ → H₂} {xBar : H₁}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_cont : Continuous ψ)
    (hG_diff : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ G x)
    (hG_lip : LocallyLipschitzAt (fderiv ℝ G) xBar) :
    IsProxRegularAt (fun x ↦ (ψ (G x) : EReal)) xBar := by
  obtain ⟨Kψ, hKψ, U₂, hU₂, hψ_lip⟩ := isLocallyLipschitzAt_of_convexOn_of_continuousAt
    hψ_conv (hψ_cont.continuousAt (x := G xBar))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hU₂
  obtain ⟨LG, U₁, hU₁, hG_lipU⟩ := hG_lip
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU₁ hG_diff)
  let M : ℝ := ‖fderiv ℝ G xBar‖ + (LG : ℝ) * δ₁ + 1
  have hM_pos : 0 < M := by positivity
  have hG_bound : ∀ y ∈ Metric.ball xBar δ₁, ‖fderiv ℝ G y‖ ≤ M := fun y hy ↦ by
    have hlip_y : ‖fderiv ℝ G y - fderiv ℝ G xBar‖ ≤ (LG : ℝ) * ‖y - xBar‖ := by
      simpa [dist_eq_norm] using
        hG_lipU.dist_le_mul y (hball₁ hy).1 xBar (hball₁ (Metric.mem_ball_self hδ₁)).1
    have hlt : ‖y - xBar‖ < δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htr : ‖fderiv ℝ G y‖ ≤ ‖fderiv ℝ G xBar‖ + ‖fderiv ℝ G y - fderiv ℝ G xBar‖ := by
      simpa [add_sub_cancel] using norm_add_le (fderiv ℝ G xBar) (fderiv ℝ G y - fderiv ℝ G xBar)
    nlinarith [LG.coe_nonneg]
  obtain ⟨δ₂, hδ₂, hball_δ₂⟩ := Metric.mem_nhds_iff.1
    ((hball₁ (Metric.mem_ball_self hδ₁)).2.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (G xBar) (half_pos hr₂)))
  let ε : ℝ := min (min (δ₁ / 3) (δ₂ / 3)) (r₂ / (8 * M))
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (div_pos hr₂ (by positivity))
  have hε_δ₁ : ε ≤ δ₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_δ₂ : ε ≤ δ₂ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hcb_sub_δ₁ : Metric.closedBall xBar (2 * ε) ⊆ Metric.ball xBar δ₁ := fun y hy ↦
    Metric.mem_ball.2 (by linarith [Metric.mem_closedBall.1 hy])
  have hcb_sub_δ₂ : Metric.closedBall xBar (2 * ε) ⊆ Metric.ball xBar δ₂ := fun y hy ↦
    Metric.mem_ball.2 (by linarith [Metric.mem_closedBall.1 hy])
  have hG_in_ball : ∀ y ∈ Metric.closedBall xBar (2 * ε), G y ∈ Metric.ball (G xBar) r₂ :=
    fun y hy ↦ Metric.ball_subset_ball (half_le_self hr₂.le) (hball_δ₂ (hcb_sub_δ₂ hy))
  have hG_aff_in_ball : ∀ y ∈ Metric.closedBall xBar (2 * ε),
      ∀ x' ∈ Metric.closedBall xBar (2 * ε),
        G y + (fderiv ℝ G y) (x' - y) ∈ Metric.ball (G xBar) r₂ := fun y hy x' hx' ↦ by
    have hGy : ‖G y - G xBar‖ < r₂ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hball_δ₂ (hcb_sub_δ₂ hy)
    have hyx'_norm : ‖x' - y‖ ≤ 4 * ε := by
      have h := add_le_add (Metric.mem_closedBall.1 hx') (Metric.mem_closedBall.1 hy)
      rw [dist_eq_norm, dist_eq_norm] at h
      exact (norm_sub_le_norm_sub_add_norm_sub x' xBar y).trans
        (by rw [norm_sub_rev xBar y]; linarith)
    have hlin_bd : ‖(fderiv ℝ G y) (x' - y)‖ ≤ r₂ / 2 := by
      have h1 : ε ≤ r₂ / (8 * M) := min_le_right _ _
      calc ‖(fderiv ℝ G y) (x' - y)‖
          ≤ M * (4 * ε) := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hG_bound y (hcb_sub_δ₁ hy)) hyx'_norm (norm_nonneg _) hM_pos.le)
        _ ≤ (4 * M) * (r₂ / (8 * M)) := by
            linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * M)]
        _ = r₂ / 2 := by field_simp [hM_pos.ne']; norm_num
    rw [Metric.mem_ball, dist_eq_norm, show G y + (fderiv ℝ G y) (x' - y) - G xBar =
      (G y - G xBar) + (fderiv ℝ G y) (x' - y) by abel]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hGy hlin_bd).trans_eq (add_halves r₂))
  have hf_lsc : IsLocallyLowerSemicontinuousAt (fun x ↦ (ψ (G x) : EReal)) xBar := by
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 2 * ε, by positivity, fun α _ ↦ ?_⟩
    rw [show {v : H₁ | ‖v - xBar‖ ≤ 2 * ε ∧ (ψ (G v) : EReal) ≤ (α : EReal)} =
        Metric.closedBall xBar (2 * ε) ∩ (fun v ↦ ψ (G v)) ⁻¹' Set.Iic α by
      ext v; simp [Metric.mem_closedBall, dist_eq_norm]]
    exact (hψ_cont.continuousOn.comp
      (fun y hy ↦ (hball₁ (hcb_sub_δ₁ hy)).2.continuousAt.continuousWithinAt)
      (fun _ _ ↦ mem_univ _)).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  have hfrechet_quad : ∀ y ∈ Metric.closedBall xBar (2 * ε),
      ∀ η ∈ frechetSubdiff (fun x ↦ (ψ (G x) : EReal)) y,
        ∀ x' ∈ Metric.closedBall xBar (2 * ε),
          ψ (G y) + η (x' - y) - (Kψ * (LG : ℝ) / 2) * ‖x' - y‖ ^ 2 ≤ ψ (G x') := by
    intro y hy η hη x' hx'
    let L : H₁ →L[ℝ] H₂ := fderiv ℝ G y
    let φ : H₁ → ℝ := fun z ↦ ψ (G y + L (z - y))
    have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      have hvec : (a • z₁ + b • z₂) - y = a • (z₁ - y) + b • (z₂ - y) :=
        calc (a • z₁ + b • z₂) - y = (a • z₁ + b • z₂) - (a + b) • y := by rw [hab, one_smul]
          _ = a • (z₁ - y) + b • (z₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
      have haff : G y + L ((a • z₁ + b • z₂) - y) =
          a • (G y + L (z₁ - y)) + b • (G y + L (z₂ - y)) := by
        rw [hvec, L.map_add, L.map_smul, L.map_smul, smul_add, smul_add,
          add_add_add_comm, ← add_smul, hab, one_smul]
      dsimp only [φ]; rw [haff]
      simpa [smul_eq_mul] using
        hψ_conv.2 (mem_univ (G y + L (z₁ - y))) (mem_univ (G y + L (z₂ - y))) ha hb hab⟩
    have hη_φ : η ∈ frechetSubdiff (fun z ↦ (φ z : EReal)) y := by
      rw [mem_frechetSubdiff_coe_iff] at hη ⊢; intro δ₀ hδ₀
      have hG_y : HasFDerivAt G L y := (hball₁ (hcb_sub_δ₁ hy)).2.hasFDerivAt
      have hc : Continuous (fun z : H₁ ↦ G y + L (z - y)) :=
        continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
      filter_upwards [hη (δ₀ / 2) (half_pos hδ₀),
        hG_y.isLittleO.bound (div_pos (half_pos hδ₀) (by positivity : 0 < Kψ + 1)),
        hG_y.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds (hG_in_ball y hy)),
        (by simpa using hc.tendsto y : Tendsto (fun z : H₁ ↦ G y + L (z - y)) (𝓝 y)
          (𝓝 (G y))).eventually (Metric.isOpen_ball.mem_nhds (hG_in_ball y hy))] with
        z hz_η hz_err hz_G hz_aff
      have hψ_diff : |ψ (G z) - ψ (G y + L (z - y))| ≤ Kψ * ‖G z - G y - L (z - y)‖ := by
        simpa [sub_sub] using hψ_lip (G z) (hball₂ hz_G) (G y + L (z - y)) (hball₂ hz_aff)
      have hψ_bd : ψ (G z) - ψ (G y + L (z - y)) ≤ (δ₀ / 2) * ‖z - y‖ :=
        ((le_abs_self _).trans hψ_diff).trans <| (mul_le_mul_of_nonneg_left hz_err hKψ).trans <|
          (mul_le_mul_of_nonneg_right (by linarith : Kψ ≤ Kψ + 1) (by positivity)).trans_eq
            (by field_simp [show Kψ + 1 ≠ 0 by positivity])
      dsimp only [φ] at hz_η ⊢; simp only [sub_self, map_zero, add_zero]; linarith
    rw [frechetSubdiff_eq_subdifferential_of_convex_epigraph
      (convex_epigraph_coe_of_convexOn hφ_conv)] at hη_φ
    have hφ_ineq : ψ (G y) + η (x' - y) ≤ ψ (G y + L (x' - y)) := by
      simpa [φ] using (TauCeti.mem_subdifferential_coe_iff (evalPairing H₁) φ).1 hη_φ x'
    have hψ_gap : ψ (G y + L (x' - y)) - ψ (G x') ≤ Kψ * ‖G x' - G y - L (x' - y)‖ := by
      have h := hψ_lip (G y + L (x' - y)) (hball₂ (hG_aff_in_ball y hy x' hx'))
        (G x') (hball₂ (hG_in_ball x' hx'))
      rw [show (G y + L (x' - y)) - G x' = -(G x' - G y - L (x' - y)) by abel, norm_neg] at h
      exact (le_abs_self _).trans h
    have hG_quad : ‖G x' - G y - L (x' - y)‖ ≤ ((LG : ℝ) / 2) * ‖x' - y‖ ^ 2 :=
      norm_sub_sub_fderiv_le_of_lipschitzOn (convex_ball xBar δ₁)
        (fun z hz ↦ (hball₁ hz).2.hasFDerivAt)
        (fun a ha b hb ↦ by
          simpa [dist_eq_norm] using hG_lipU.dist_le_mul a (hball₁ ha).1 b (hball₁ hb).1)
        (hcb_sub_δ₁ hy) (hcb_sub_δ₁ hx')
    linarith [(mul_le_mul_of_nonneg_left hG_quad hKψ).trans_eq
      (by ring : Kψ * ((LG : ℝ) / 2 * ‖x' - y‖ ^ 2) = Kψ * (LG : ℝ) / 2 * ‖x' - y‖ ^ 2)]
  refine ⟨hf_lsc, fun vBar hvBar ↦ ⟨hf_lsc, hvBar, ε, hε, Kψ * (LG : ℝ), by positivity, ?_⟩⟩
  intro x hx x' hx' _ v ⟨hv, _⟩
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hv
  rcases hv with ⟨_, _, u, η, hmem, hu, _, hη⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (show ε < 2 * ε by linarith)))))
  have hx_2ε : x ∈ Metric.closedBall xBar (2 * ε) :=
    Metric.closedBall_subset_closedBall (by linarith) hx
  have hx'_2ε : x' ∈ Metric.closedBall xBar (2 * ε) :=
    Metric.closedBall_subset_closedBall (by linarith) hx'
  have h_n : ∀ n : ℕ, ψ (G (u (n + N))) + η (n + N) (x' - u (n + N)) -
      (Kψ * (LG : ℝ) / 2) * ‖x' - u (n + N)‖ ^ 2 ≤ ψ (G x') := fun n ↦
    hfrechet_quad (u (n + N)) (Metric.ball_subset_closedBall (hN (n + N) (Nat.le_add_left N n)))
      (η (n + N)) (hmem (n + N)) x' hx'_2ε
  have hu' : Tendsto (fun n ↦ u (n + N)) atTop (𝓝 x) := hu.comp (tendsto_add_atTop_nat N)
  have hη' : Tendsto (fun n ↦ η (n + N)) atTop (𝓝 (innerSL ℝ v)) :=
    hη.comp (tendsto_add_atTop_nat N)
  have h1' : Tendsto (fun n ↦ ψ (G (u (n + N)))) atTop (𝓝 (ψ (G x))) :=
    (hψ_cont.continuousAt.comp (hball₁ (hcb_sub_δ₁ hx_2ε)).2.continuousAt).tendsto.comp hu'
  have h2 : Tendsto (fun n ↦ η (n + N) (x' - u (n + N))) atTop (𝓝 ⟪v, x' - x⟫_ℝ) := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ v, x' - x)).comp
        (hη'.prodMk_nhds (tendsto_const_nhds.sub hu'))
  have h3 : Tendsto (fun n ↦ (Kψ * (LG : ℝ) / 2) * ‖x' - u (n + N)‖ ^ 2) atTop
      (𝓝 ((Kψ * (LG : ℝ) / 2) * ‖x' - x‖ ^ 2)) :=
    tendsto_const_nhds.mul (((tendsto_const_nhds.sub hu').norm).pow 2)
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  exact le_of_tendsto ((h1'.add h2).sub h3) (Eventually.of_forall h_n)

end BernardThibault

/-! ### Finite Pointwise Maximum of Affine Functionals -/
section MaxAffine
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma le_iSup_affine {p : ℕ} (a : Fin (p + 1) → H) (b : Fin (p + 1) → ℝ)
    (i : Fin (p + 1)) (z : H) :
    ⟪a i, z⟫_ℝ + b i ≤ ⨆ j : Fin (p + 1), (⟪a j, z⟫_ℝ + b j) :=
  le_ciSup (Finite.bddAbove_range (fun j : Fin (p + 1) ↦ ⟪a j, z⟫_ℝ + b j)) i

private lemma exists_eq_iSup_affine {p : ℕ} (a : Fin (p + 1) → H) (b : Fin (p + 1) → ℝ) (z : H) :
    ∃ i : Fin (p + 1), (⨆ j : Fin (p + 1), (⟪a j, z⟫_ℝ + b j)) = ⟪a i, z⟫_ℝ + b i :=
  let ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (p + 1) ↦ ⟪a j, z⟫_ℝ + b j)
  ⟨i, hi.symm⟩

private lemma convexOn_iSup_affine {p : ℕ} (a : Fin (p + 1) → H) (b : Fin (p + 1) → ℝ) :
    ConvexOn ℝ Set.univ (fun z : H ↦ ⨆ i : Fin (p + 1), (⟪a i, z⟫_ℝ + b i)) := by
  refine ⟨convex_univ, fun x _ y _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_iSup_affine a b (c₁ • x + c₂ • y)
  dsimp only; rw [hi, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hb : b i = c₁ * b i + c₂ * b i := by rw [← add_mul, hsum, one_mul]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (le_iSup_affine a b i x) hc₁,
    mul_le_mul_of_nonneg_left (le_iSup_affine a b i y) hc₂]

private lemma continuous_iSup_affine {p : ℕ} (a : Fin (p + 1) → H) (b : Fin (p + 1) → ℝ) :
    Continuous (fun z : H ↦ ⨆ i : Fin (p + 1), (⟪a i, z⟫_ℝ + b i)) := by
  let K : ℝ := ∑ i : Fin (p + 1), ‖a i‖
  have hone : ∀ x y : H, (⨆ i, (⟪a i, x⟫_ℝ + b i)) - (⨆ i, (⟪a i, y⟫_ℝ + b i)) ≤ K * ‖x - y‖ :=
    fun x y ↦ by
      obtain ⟨i, hi⟩ := exists_eq_iSup_affine a b x
      have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (a i) (x - y))
      have hsum := Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ i)
      have hdiff : (⟪a i, x⟫_ℝ + b i) - (⟪a i, y⟫_ℝ + b i) = ⟪a i, x - y⟫_ℝ := by
        rw [inner_sub_right]; ring
      rw [hi]; linarith [le_iSup_affine a b i y,
        mul_le_mul_of_nonneg_right hsum (norm_nonneg (x - y))]
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε / (K + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy
  exact ((abs_sub_le_iff.2 ⟨hone y x, norm_sub_rev y x ▸ hone x y⟩).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hy (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity)))

/-- Every finite pointwise maximum of affine functions `z ↦ ⨆ i : Fin (p + 1), (⟪a i, z⟫ + b i)`
is prox-regular at every point `x : H`. -/
theorem isProxRegularAt_iSup_affine {p : ℕ} (a : Fin (p + 1) → H) (b : Fin (p + 1) → ℝ) (x : H) :
    IsProxRegularAt (fun z : H ↦ ((⨆ i : Fin (p + 1), (⟪a i, z⟫_ℝ + b i) : ℝ) : EReal)) x :=
  isProxRegularAt_of_convexOn_continuousOn (convexOn_iSup_affine a b)
    (continuous_iSup_affine a b).continuousOn

/-- Active-index inclusion for the limiting subdifferential of the negated finite pointwise max
of affine functions: `innerLimitingSubdiff (-h) x ⊆ ⋃ i ∈ {i | h x = ⟪a i, x⟫ + b i}, {-a i}`. -/
theorem innerLimitingSubdiff_neg_iSup_affine_subset {p : ℕ} (a : Fin (p + 1) → H)
    (b : Fin (p + 1) → ℝ) (x : H) :
    innerLimitingSubdiff
        (fun z : H ↦ ((-(⨆ i : Fin (p + 1), (⟪a i, z⟫_ℝ + b i)) : ℝ) : EReal)) x ⊆
      ⋃ i ∈ {i : Fin (p + 1) | (⨆ j : Fin (p + 1), (⟪a j, x⟫_ℝ + b j)) = ⟪a i, x⟫_ℝ + b i},
        {-a i} := by
  let h : H → ℝ := fun z ↦ ⨆ i : Fin (p + 1), (⟪a i, z⟫_ℝ + b i)
  intro v hv; rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hv
  rcases hv with ⟨_, _, u, η, hmem, hu, _, hη⟩
  have hfrechet_eq : ∀ (y : H) (ζ : H →L[ℝ] ℝ) (i : Fin (p + 1)),
      ζ ∈ frechetSubdiff (fun z ↦ ((-h z : ℝ) : EReal)) y →
      h y = ⟪a i, y⟫_ℝ + b i → ζ = innerSL ℝ (-a i) := fun y ζ i hζ hy_eq ↦ by
    rw [mem_frechetSubdiff_coe_iff] at hζ
    have hnonpos : ∀ d : H, ζ d + ⟪a i, d⟫_ℝ ≤ 0 := fun d ↦ by
      by_cases hd0 : d = 0
      · subst hd0; simp
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.1 (hζ (ε / ‖d‖) (div_pos hε (norm_pos_iff.2 hd0)))
      let t : ℝ := δ / (2 * ‖d‖)
      have ht_pos : 0 < t := div_pos hδ (by positivity)
      have hyt_ball : y + t • d ∈ Metric.ball y δ := Metric.mem_ball.2 <| by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact (by dsimp [t]; field_simp [norm_ne_zero_iff.2 hd0] : t * ‖d‖ = δ / 2).trans_lt
          (half_lt_self hδ)
      have hcomb := (hball hyt_ball).trans (neg_le_neg (le_iSup_affine a b i (y + t • d)))
      rw [add_sub_cancel_left, ζ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le,
        hy_eq, inner_add_right, real_inner_smul_right] at hcomb
      have hdiv_cancel : (ε / ‖d‖) * (t * ‖d‖) = t * ε := by field_simp [norm_ne_zero_iff.2 hd0]
      exact ((mul_le_mul_iff_right₀ ht_pos).1 (by linarith : t * (ζ d + ⟪a i, d⟫_ℝ) ≤ t * ε)
        ).trans_eq (zero_add ε).symm
    ext d; have h1 := hnonpos d; have h2 := hnonpos (-d)
    rw [ζ.map_neg, inner_neg_right] at h2; simp only [innerSL_apply_apply, inner_neg_left]; linarith
  have hi_ex : ∀ n : ℕ, ∃ i : Fin (p + 1),
      h (u n) = ⟪a i, u n⟫_ℝ + b i ∧ η n = innerSL ℝ (-a i) := fun n ↦
    let ⟨i, hi⟩ := exists_eq_iSup_affine a b (u n)
    ⟨i, hi, hfrechet_eq (u n) (η n) i (hmem n) hi⟩
  choose idx hidx_eq hη_eq using hi_ex
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber idx
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hinf))
  have hu_φ : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 x) := hu.comp hφ_mono.tendsto_atTop
  have hη_φ : Tendsto (fun k ↦ η (φ k)) atTop (𝓝 (innerSL ℝ v)) := hη.comp hφ_mono.tendsto_atTop
  have hx_active : h x = ⟪a i₀, x⟫_ℝ + b i₀ := by
    have hlim_l : Tendsto (fun k ↦ h (u (φ k))) atTop (𝓝 (h x)) :=
      ((continuous_iSup_affine a b).tendsto x).comp hu_φ
    have hlim_r : Tendsto (fun k ↦ ⟪a i₀, u (φ k)⟫_ℝ + b i₀) atTop (𝓝 (⟪a i₀, x⟫_ℝ + b i₀)) :=
      (((continuous_const.inner continuous_id).add continuous_const).tendsto x).comp hu_φ
    have hcongr : (fun k ↦ h (u (φ k))) = fun k ↦ ⟪a i₀, u (φ k)⟫_ℝ + b i₀ :=
      funext fun k ↦ (hφ_eq k) ▸ hidx_eq (φ k)
    exact tendsto_nhds_unique (hcongr ▸ hlim_l) hlim_r
  have hv_eq : v = -a i₀ := by
    have hcongr : (fun k ↦ η (φ k)) = fun _ ↦ innerSL ℝ (-a i₀) :=
      funext fun k ↦ (hφ_eq k) ▸ hη_eq (φ k)
    exact innerSL_injective (tendsto_nhds_unique (hcongr ▸ hη_φ) tendsto_const_nhds)
  exact Set.mem_biUnion hx_active (Set.mem_singleton_iff.2 hv_eq)

end MaxAffine

/-! ### Positive and Negative Nontrivial Witnesses -/
section Witnesses

/-- Positive `[Nontrivial]` witness: `t ↦ |t|` on `ℝ` is prox-regular at `0`. -/
theorem isProxRegularAt_abs_zero : IsProxRegularAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) 0 :=
  isProxRegularAt_of_convexOn_continuousOn
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
    continuous_abs.continuousOn

/-- For `t ↦ |t|` on `ℝ`, the upper directional derivative of `-|·|` at `0` in direction `1`
equals `-1`. -/
theorem upperDirDeriv_neg_abs_zero_one :
    upperDirDeriv (fun t : ℝ ↦ -|t|) 0 1 = ((-1 : ℝ) : EReal) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((((-|(0 + t • (1 : ℝ))| - -|(0 : ℝ)|) / t : ℝ)) : EReal) = ((-1 : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : 0 < t := ht
    rw [zero_add, smul_eq_mul, mul_one, abs_of_pos ht0, abs_zero, neg_zero, sub_zero,
      neg_div, div_self ht0.ne']
  rw [upperDirDeriv_def]
  exact (Filter.limsup_congr hev).trans (Filter.limsup_const ((-1 : ℝ) : EReal))

/-- Positive `[Nontrivial]` existential witness for `IsProxRegularAt` on `ℝ`. -/
theorem exists_nontrivial_isProxRegularAt :
    ∃ (f : ℝ → EReal) (x : ℝ), IsProxRegularAt f x ∧ (innerLimitingSubdiff f x).Nontrivial := by
  have hmem_sign : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s ∈ innerLimitingSubdiff (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) 0 := fun s hs ↦ by
    rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff]
    let u : ℕ → ℝ := fun n ↦ s * ((1 : ℝ) / ((n : ℝ) + 1))
    have hu : Tendsto u atTop (𝓝 0) := by
      simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun _ ↦ innerSL ℝ s, fun n ↦ ?_, hu,
      by simp only [EReal.toReal_coe, abs_zero]; simpa only [abs_zero] using hu.abs,
      tendsto_const_nhds⟩
    rcases hs with rfl | rfl
    · have hpos : 0 < u n := by dsimp [u]; positivity
      refine hasFDerivAt_mem_frechetSubdiff_coe
        (((hasFDerivAt_id (u n)).congr_of_eventuallyEq ?_).congr_fderiv ?_)
      · filter_upwards [Ioi_mem_nhds hpos] with y hy; exact abs_of_pos hy
      · apply ContinuousLinearMap.ext; intro v; simp [innerSL_apply_apply]
    · have hneg : u n < 0 := by dsimp [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      refine hasFDerivAt_mem_frechetSubdiff_coe
        (((hasFDerivAt_id (u n)).neg.congr_of_eventuallyEq ?_).congr_fderiv ?_)
      · filter_upwards [Iio_mem_nhds hneg] with y hy; exact abs_of_neg hy
      · apply ContinuousLinearMap.ext; intro v; simp [innerSL_apply_apply]
  exact ⟨_, 0, isProxRegularAt_abs_zero, 1, hmem_sign 1 (.inl rfl), -1, hmem_sign (-1) (.inr rfl),
    by norm_num⟩

/-- Failure witness `h(x) = ‖x‖ - (|x 0| + |x 1|)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def failureFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ - (|x 0| + |x 1|)

/-- Definitional unfolding of `VariationalAnalysis.failureFun`. -/
theorem failureFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    failureFun x = ‖x‖ - (|x 0| + |x 1|) := rfl

/-- Evaluation formula for `VariationalAnalysis.failureFun`. -/
@[simp, grind =] theorem failureFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    failureFun x = ‖x‖ - (|x 0| + |x 1|) := rfl

/-- `failureFun` is locally Lipschitz everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLocallyLipschitzAt_failureFun (x : EuclideanSpace ℝ (Fin 2)) :
    IsLocallyLipschitzAt failureFun x := by
  refine ⟨3, by norm_num, Set.univ, univ_mem, fun y _ z _ ↦ ?_⟩
  have h0 : abs (|y 0| - |z 0|) ≤ ‖y - z‖ := (abs_abs_sub_abs_le (y 0) (z 0)).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (y - z) 0)
  have h1 : abs (|y 1| - |z 1|) ≤ ‖y - z‖ := (abs_abs_sub_abs_le (y 1) (z 1)).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (y - z) 1)
  have hn : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le y z
  rw [show failureFun y - failureFun z =
      (‖y‖ - ‖z‖) - ((|y 0| - |z 0|) + (|y 1| - |z 1|)) by simp only [failureFun_apply]; ring]
  calc |(‖y‖ - ‖z‖) - ((|y 0| - |z 0|) + (|y 1| - |z 1|))|
      ≤ |‖y‖ - ‖z‖| + (abs (|y 0| - |z 0|) + abs (|y 1| - |z 1|)) :=
        (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ 3 * ‖y - z‖ := by linarith

/-- At `(1, 0) = EuclideanSpace.single 0 1`, the Fréchet subdifferential of `failureFun` is
empty. -/
theorem innerFrechetSubdiff_failureFun_empty :
    innerFrechetSubdiff (fun z ↦ (failureFun z : EReal)) (EuclideanSpace.single 0 (1 : ℝ)) = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv ↦ ?_
  let xBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hv
  obtain ⟨δ, hδ, hball⟩ := hv.2.2 (1 / 2) (by norm_num)
  let s : ℝ := min (δ / 2) (1 / 4)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have he1_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have h_test : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * v 1 ≤ s / 2 - 1 / 2 := fun σ hσ ↦ by
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hnorm : ‖(xBar + (σ * s) • e₁) - xBar‖ = s := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs,
        abs_of_pos hs_pos, one_mul, he1_norm, mul_one]
    have hineq := hball (xBar + (σ * s) • e₁)
      (hnorm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hxBar_val : failureFun xBar = 0 := by
      have hnx : ‖xBar‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
      simp [failureFun_apply, hnx, xBar]
    have h0 : (xBar + (σ * s) • e₁) 0 = 1 := by simp [xBar, e₁]
    have h1 : (xBar + (σ * s) • e₁) 1 = σ * s := by simp [xBar, e₁]
    have hnorm_sq : ‖xBar + (σ * s) • e₁‖ ^ 2 = 1 + s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]; rcases hσ with rfl | rfl <;> ring
    have hnorm_le : ‖xBar + (σ * s) • e₁‖ ≤ 1 + s ^ 2 / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (s ^ 2)]⟩
    have hval_le : failureFun (xBar + (σ * s) • e₁) ≤ s ^ 2 / 2 - s := by
      rw [failureFun_apply, h0, abs_one, h1, abs_mul, hσ_abs, abs_of_pos hs_pos, one_mul]; linarith
    have hinner : ⟪v, (xBar + (σ * s) • e₁) - xBar⟫_ℝ = (σ * s) * v 1 := by
      rw [add_sub_cancel_left, real_inner_smul_right, show ⟪v, e₁⟫_ℝ = v 1 from by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e₁]]
    rw [EReal.toReal_coe, hxBar_val, zero_add, hinner, hnorm, EReal.coe_le_coe_iff] at hineq
    exact (mul_le_mul_iff_right₀ hs_pos).1 (by linarith)
  linarith [h_test 1 (.inl rfl), h_test (-1) (.inr rfl), (min_le_right (δ / 2) (1 / 4) : s ≤ 1 / 4)]

/-- `(0, 1) = EuclideanSpace.single 1 1` belongs to the inner limiting subdifferential of
`failureFun` at `(1, 0)`. -/
theorem mem_innerLimitingSubdiff_failureFun :
    EuclideanSpace.single 1 (1 : ℝ) ∈
      innerLimitingSubdiff (fun z ↦ (failureFun z : EReal)) (EuclideanSpace.single 0 (1 : ℝ)) := by
  let xBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ e₀ + ((-1 : ℝ) / ((n : ℝ) + 2)) • e₁
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (‖u n‖)⁻¹ • u n - (e₀ - e₁)
  have ht : Tendsto (fun n : ℕ ↦ (-1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [neg_div] using (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp; push_cast; ring).neg
  have hu_lim : Tendsto u atTop (𝓝 xBar) := by
    simpa [u, e₀, xBar] using tendsto_const_nhds.add (ht.smul_const e₁)
  have hnx : ‖xBar‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun n ↦ innerSL ℝ (d n), fun n ↦ ?_,
    hu_lim, by simp only [EReal.toReal_coe]; exact
      (isLocallyLipschitzAt_failureFun xBar).continuousAt.tendsto.comp hu_lim, ?_⟩
  · have hu_ne : u n ≠ 0 := fun h0 ↦ by
      have hcoord : (u n) 0 = 0 := by rw [h0]; rfl
      simp [u, e₀, e₁] at hcoord
    have hu0_pos : 0 < (u n) 0 := by simp [u, e₀, e₁]
    have hu1_neg : (u n) 1 < 0 := by
      rw [show (u n) 1 = (-1 : ℝ) / ((n : ℝ) + 2) by simp [u, e₀, e₁]]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hproj : ∀ i : Fin 2, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (u n) := fun i ↦ by
      rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) =
          ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) from by
        ext z; rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        fin_cases i <;> simp [dotProduct]]
      exact (innerSL ℝ _).hasFDerivAt
    have hev_eq : failureFun =ᶠ[𝓝 (u n)] fun z ↦ ‖z‖ - (z 0 - z 1) := by
      filter_upwards
        [((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto (u n)).eventually
          (Ioi_mem_nhds hu0_pos),
         ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto (u n)).eventually
          (Iio_mem_nhds hu1_neg)] with z hz0 hz1
      rw [failureFun_apply, abs_of_pos hz0, abs_of_neg hz1]; ring
    exact hasFDerivAt_mem_frechetSubdiff_coe ((((hasFDerivAt_norm_of_ne_zero hu_ne).sub
      ((hproj 0).sub (hproj 1))).congr_of_eventuallyEq hev_eq).congr_fderiv
        (by simp [d, e₀, e₁, map_sub, map_smul]))
  · have hnorm_lim : Tendsto (fun n ↦ (‖u n‖)⁻¹) atTop (𝓝 1) := by
      simpa [hnx] using (hu_lim.norm).inv₀ (by rw [hnx]; norm_num)
    have hd_lim : Tendsto d atTop (𝓝 e₁) := by
      have h1 : Tendsto (fun n ↦ (‖u n‖)⁻¹ • u n - (e₀ - e₁)) atTop
          (𝓝 ((1 : ℝ) • xBar - (e₀ - e₁))) := (hnorm_lim.smul hu_lim).sub tendsto_const_nhds
      rwa [show (1 : ℝ) • xBar - (e₀ - e₁) = e₁ by simp [xBar, e₀]] at h1
    exact ((innerSL ℝ).continuous.tendsto e₁).comp hd_lim

/-- `failureFun` is NOT prox-regular at `(1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isProxRegularAt_failureFun :
    ¬ IsProxRegularAt (fun z ↦ (failureFun z : EReal)) (EuclideanSpace.single 0 (1 : ℝ)) :=
  fun hprox ↦ by
    have hmem := mem_innerLimitingSubdiff_failureFun
    rw [hprox.innerLimitingSubdiff_eq_innerFrechetSubdiff, innerFrechetSubdiff_failureFun_empty]
      at hmem
    exact hmem

/-- Negative `[Nontrivial]` witness: on `EuclideanSpace ℝ (Fin 2)`, there exists a locally
Lipschitz function that is neither lower regular nor prox-regular at a point. -/
theorem exists_nontrivial_isLocallyLipschitzAt_not_isProxRegularAt :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      IsLocallyLipschitzAt f x ∧
        innerFrechetSubdiff (fun z ↦ (f z : EReal)) x ≠
          innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ∧
        ¬ IsProxRegularAt (fun z ↦ (f z : EReal)) x :=
  ⟨failureFun, EuclideanSpace.single 0 (1 : ℝ), isLocallyLipschitzAt_failureFun _,
    fun heq ↦ by
      have hmem := mem_innerLimitingSubdiff_failureFun
      rw [← heq, innerFrechetSubdiff_failureFun_empty] at hmem; exact hmem,
    not_isProxRegularAt_failureFun⟩

end Witnesses

end VariationalAnalysis
