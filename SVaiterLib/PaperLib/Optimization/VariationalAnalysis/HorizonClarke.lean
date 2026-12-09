/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/HorizonClarke.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/HorizonClarke.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Horizon Subdifferentials, Smooth Lower Support, and Extended-Real Clarke Subdifferentials

Extends `NormalCone`, `LimitingSubdiff`, `HilbertClarke`, and `ClarkeJacobian` with:
- `horizonSubdiff` (homogeneity, robustness, closedness, CLE transport, locally Lipschitz `{0}`);
- Hilbert Riesz primal subdifferentials `innerFrechetSubdiff`, `innerLimitingSubdiff`,
  `innerHorizonSubdiff` and linear-isometry transport;
- Rockafellar–Wets Prop. 8.5 ($C^1$ lower support characterization of Fréchet subgradients);
- `epigraph`, `IsLocallyLowerSemicontinuousAt` (RW Def. 1.33), `erealClarkeSubdiff`,
  `innerErealClarkeSubdiff`, epigraphical limiting normal-cone identifications (RW Thm. 8.9),
  Lewis–Sendov / RW Thm. 8.49 decomposition, RW Thm. 9.61 agreement, and nontrivial witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace
namespace VariationalAnalysis

/-! ### Private Helpers -/
private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / (k + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))
private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl
private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]
private lemma toDual_preimage_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Set (H →L[ℝ] ℝ)) :
    {g : H | innerSL ℝ g ∈ S} = (InnerProductSpace.toDual ℝ H) ⁻¹' S := by
  ext g; simp [toDual_eq_innerSL]
private lemma toDual_preimage_convexHull {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Set (H →L[ℝ] ℝ)) :
    (InnerProductSpace.toDual ℝ H) ⁻¹' convexHull ℝ S =
      convexHull ℝ ((InnerProductSpace.toDual ℝ H) ⁻¹' S) := by
  let Φ := InnerProductSpace.toDual ℝ H
  have hpre (T : Set (H →L[ℝ] ℝ)) : Φ ⁻¹' T = Φ.symm '' T := by
    ext g; exact ⟨fun hg ↦ ⟨Φ g, hg, Φ.symm_apply_apply g⟩, by rintro ⟨ξ, hξ, rfl⟩; simpa using hξ⟩
  rw [hpre, hpre]; exact Φ.toLinearEquiv.symm.toLinearMap.image_convexHull S
private lemma hasFDerivAt_mem_frechetSubdiff_coe {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f L x) :
    L ∈ frechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [mem_frechetSubdiff_coe_iff]; intro ε hε
  filter_upwards [hf.isLittleO.bound hε] with y hy
  rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]
private lemma continuous_comp_inl {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun Ψ : (E × ℝ) →L[ℝ] ℝ ↦ Ψ.comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
  ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous
private lemma continuous_comp_fst {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun ξ : E →L[ℝ] ℝ ↦ ξ.comp (ContinuousLinearMap.fst ℝ E ℝ)) :=
  ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)).continuous
private lemma tendsto_neg_snd_of_tendsto_epigraphLinear {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℕ → (E × ℝ) →L[ℝ] ℝ} {ξ : E →L[ℝ] ℝ}
    (hΦ : Tendsto Φ atTop (𝓝 (epigraphLinear ξ))) :
    Tendsto (fun n ↦ -(Φ n (0, 1))) atTop (𝓝 (1 : ℝ)) := by
  simpa [epigraphLinear_apply] using
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.tendsto _).comp hΦ).neg
private lemma tendsto_inv_snd_smul_inl {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℕ → (E × ℝ) →L[ℝ] ℝ} {ξ : E →L[ℝ] ℝ}
    (hΦ : Tendsto Φ atTop (𝓝 (epigraphLinear ξ))) (N : ℕ) :
    Tendsto (fun n ↦ (-(Φ (n + N) (0, 1)))⁻¹ • (Φ (n + N)).comp (ContinuousLinearMap.inl ℝ E ℝ))
      atTop (𝓝 ξ) := by
  have hc_inv := ((tendsto_neg_snd_of_tendsto_epigraphLinear hΦ).comp
    (tendsto_add_atTop_nat N)).inv₀ one_ne_zero
  rw [inv_one] at hc_inv
  have h2 := ((continuous_comp_inl.tendsto (epigraphLinear ξ)).comp hΦ).comp
    (tendsto_add_atTop_nat N)
  rw [show (epigraphLinear ξ).comp (ContinuousLinearMap.inl ℝ E ℝ) = ξ by
    ext v; simp [epigraphLinear_apply]] at h2
  simpa [one_smul] using hc_inv.smul h2

/-! ### Horizon Subdifferential -/
section HorizonSubdiffBasic
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- The horizon (singular) subdifferential `∂^∞ f(x)` of `f : E → EReal` at `x : E`, empty when
`f x = ⊥` or `f x = ⊤`, and otherwise consisting of norm limits `t n • η n → ξ` for positive
scalars `t n → 0` and Fréchet subgradients `η n ∈ frechetSubdiff f (u n)` along `u n → x` with
`(f (u n)).toReal → (f x).toReal`. -/
def horizonSubdiff (f : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ) (t : ℕ → ℝ),
    (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧ (∀ n, η n ∈ frechetSubdiff f (u n)) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal) ∧
      Tendsto (fun n ↦ t n • η n) atTop (𝓝 ξ)}
theorem horizonSubdiff_def (f : E → EReal) (x : E) : horizonSubdiff f x =
    {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ) (t : ℕ → ℝ), (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧ (∀ n, η n ∈ frechetSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal) ∧
      Tendsto (fun n ↦ t n • η n) atTop (𝓝 ξ)} := rfl
@[simp, grind =] theorem mem_horizonSubdiff_iff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ horizonSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ) (t : ℕ → ℝ), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, η n ∈ frechetSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal) ∧
      Tendsto (fun n ↦ t n • η n) atTop (𝓝 ξ) := Iff.rfl
/-- Where `f x = ⊥`, `horizonSubdiff f x` is empty. -/
theorem horizonSubdiff_eq_empty_of_eq_bot {f : E → EReal} {x : E} (hx : f x = ⊥) :
    horizonSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx
/-- Where `f x = ⊤`, `horizonSubdiff f x` is empty. -/
theorem horizonSubdiff_eq_empty_of_eq_top {f : E → EReal} {x : E} (hx : f x = ⊤) :
    horizonSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx
/-- Any point admitting a horizon subgradient satisfies `f x ≠ ⊥`. -/
theorem ne_bot_of_mem_horizonSubdiff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ horizonSubdiff f x) : f x ≠ ⊥ := hξ.1
/-- Any point admitting a horizon subgradient satisfies `f x ≠ ⊤`. -/
theorem ne_top_of_mem_horizonSubdiff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ horizonSubdiff f x) : f x ≠ ⊤ := hξ.2.1
/-- `horizonSubdiff f x` is closed under positive scalar multiplication. -/
theorem smul_mem_horizonSubdiff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} {c : ℝ}
    (hc : 0 < c) (hξ : ξ ∈ horizonSubdiff f x) : c • ξ ∈ horizonSubdiff f x := by
  rcases hξ with ⟨hbot, htop, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩
  exact ⟨hbot, htop, u, η, fun n ↦ c * t n, fun n ↦ mul_pos hc (ht_pos n),
    by simpa [mul_zero] using ht0.const_mul c, hmem, hu, hval,
    by simpa [mul_smul] using htη.const_smul c⟩
/-- Sequential robustness of `horizonSubdiff` from `limitingSubdiff`. -/
theorem mem_horizonSubdiff_of_tendsto_limitingSubdiff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    {u : ℕ → E} {η : ℕ → E →L[ℝ] ℝ} {t : ℕ → ℝ} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hmem : ∀ n, η n ∈ limitingSubdiff f (u n)) (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal))
    (htη : Tendsto (fun n ↦ t n • η n) atTop (𝓝 ξ)) : ξ ∈ horizonSubdiff f x := by
  choose v ζ hmem' hv hfv hζ using fun k : ℕ ↦ show ∃ y ζ, ζ ∈ frechetSubdiff f y ∧
      dist y (u k) < (1 : ℝ) / (k + 1) ∧ dist (f y).toReal (f (u k)).toReal < (1 : ℝ) / (k + 1) ∧
      dist (t k • ζ) (t k • η k) < (1 : ℝ) / (k + 1) by
    rcases hmem k with ⟨_, _, v, ζ, hvζ, hv, hfv, hζ⟩
    obtain ⟨N, h1, h2, h3⟩ := ((hv.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k))).and
      ((hfv.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k))).and
        (hζ.eventually (Metric.ball_mem_nhds _ (div_pos (inv_nat_pos k) (ht_pos k)))))).exists
    refine ⟨v N, ζ N, hvζ N, h1, h2, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
    have h3' : ‖ζ N - η k‖ < ((1 : ℝ) / (k + 1)) / t k := by simpa [dist_eq_norm] using h3
    exact (mul_lt_mul_of_pos_left h3' (ht_pos k)).trans_eq (mul_div_cancel₀ _ (ht_pos k).ne')
  exact ⟨hbot, htop, v, ζ, t, ht_pos, ht0, hmem', tendsto_of_dist_lt_one_div hv hu,
    tendsto_of_dist_lt_one_div hfv hval, tendsto_of_dist_lt_one_div hζ htη⟩
/-- Sequential graph closure (robustness) of `horizonSubdiff`. -/
theorem mem_horizonSubdiff_of_tendsto {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    {u : ℕ → E} {η : ℕ → E →L[ℝ] ℝ} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hmem : ∀ n, η n ∈ horizonSubdiff f (u n)) (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal))
    (hη : Tendsto η atTop (𝓝 ξ)) : ξ ∈ horizonSubdiff f x := by
  choose v ζ s hs_pos hs_lt hmem' hv hfv hζ using fun k : ℕ ↦ show ∃ y ζ s, 0 < s ∧
      s < (1 : ℝ) / (k + 1) ∧ ζ ∈ frechetSubdiff f y ∧ dist y (u k) < (1 : ℝ) / (k + 1) ∧
      dist (f y).toReal (f (u k)).toReal < (1 : ℝ) / (k + 1) ∧
      dist (s • ζ) (η k) < (1 : ℝ) / (k + 1) by
    rcases hmem k with ⟨_, _, v, ζ, s, hs_pos, hs0, hvζ, hv, hfv, hsζ⟩
    obtain ⟨N, h1, h2, h3, h4⟩ := ((hs0.eventually (Metric.ball_mem_nhds 0 (inv_nat_pos k))).and
      ((hv.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k))).and
        ((hfv.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k))).and
          (hsζ.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k)))))).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos N)] at h1
    exact ⟨v N, ζ N, s N, hs_pos N, h1, hvζ N, h2, h3, h4⟩
  exact ⟨hbot, htop, v, ζ, s, hs_pos,
    squeeze_zero (fun k ↦ (hs_pos k).le) (fun k ↦ (hs_lt k).le) tendsto_inv_nat, hmem',
    tendsto_of_dist_lt_one_div hv hu, tendsto_of_dist_lt_one_div hfv hval,
    tendsto_of_dist_lt_one_div hζ hη⟩
/-- At every point `x : E`, `horizonSubdiff f x` is norm-closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_horizonSubdiff (f : E → EReal) (x : E) : IsClosed (horizonSubdiff f x) :=
  isSeqClosed_iff_isClosed.1 fun _ _ hη hlim ↦
    mem_horizonSubdiff_of_tendsto (hη 0).1 (hη 0).2.1 hη tendsto_const_nhds tendsto_const_nhds hlim
/-- Whenever `limitingSubdiff f x` is nonempty, `0 ∈ horizonSubdiff f x`. -/
theorem zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff {f : E → EReal} {x : E}
    (hne : (limitingSubdiff f x).Nonempty) : (0 : E →L[ℝ] ℝ) ∈ horizonSubdiff f x :=
  let ⟨ξ, hξ⟩ := hne
  mem_horizonSubdiff_of_tendsto_limitingSubdiff hξ.1 hξ.2.1 inv_nat_pos tendsto_inv_nat
    (fun _ ↦ hξ) tendsto_const_nhds tendsto_const_nhds
    (by simpa [zero_smul] using tendsto_inv_nat.smul_const ξ)
private lemma mem_horizonSubdiff_comp_continuousLinearEquiv_of_mem {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {ψ : F → EReal} (e : E ≃L[ℝ] F) {a : E}
    {ζ : F →L[ℝ] ℝ} (hζ : ζ ∈ horizonSubdiff ψ (e a)) :
    ζ.comp (e : E →L[ℝ] F) ∈ horizonSubdiff (ψ ∘ e) a := by
  rcases hζ with ⟨hbot, htop, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩
  have hc : Continuous (fun ξ : F →L[ℝ] ℝ ↦ ξ.comp (e : E →L[ℝ] F)) :=
    ((ContinuousLinearMap.compL ℝ E F ℝ).flip (e : E →L[ℝ] F)).continuous
  exact ⟨hbot, htop, fun n ↦ e.symm (u n), fun n ↦ (η n).comp (e : E →L[ℝ] F), t, ht_pos, ht0,
    fun n ↦ (mem_frechetSubdiff_comp_continuousLinearEquiv e).2 (by simpa using hmem n),
    by simpa [Function.comp_def] using (e.symm.continuous.tendsto (e a)).comp hu,
    by simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hval,
    ((hc.tendsto ζ).comp htη).congr fun n ↦ by ext v; simp⟩
/-- Exact pullback of `horizonSubdiff` under a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem mem_horizonSubdiff_comp_continuousLinearEquiv {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {f : F → EReal} (e : E ≃L[ℝ] F) {x : E}
    {ξ : F →L[ℝ] ℝ} :
    ξ.comp (e : E →L[ℝ] F) ∈ horizonSubdiff (f ∘ e) x ↔ ξ ∈ horizonSubdiff f (e x) := by
  refine ⟨fun h ↦ ?_, mem_horizonSubdiff_comp_continuousLinearEquiv_of_mem e⟩
  have hback := mem_horizonSubdiff_comp_continuousLinearEquiv_of_mem (ψ := f ∘ e) e.symm (a := e x)
    (ζ := ξ.comp (e : E →L[ℝ] F)) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  rwa [show (f ∘ e) ∘ e.symm = f by ext y; simp,
    show (ξ.comp (e : E →L[ℝ] F)).comp (e.symm : F →L[ℝ] E) = ξ by ext y; simp] at hback
end HorizonSubdiffBasic
/-- For a locally Lipschitz function `f : E → ℝ` on a finite-dimensional real normed space `E`,
the horizon subdifferential of `z ↦ (f z : EReal)` at `x` collapses to `{0}`. -/
theorem horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    horizonSubdiff (fun z ↦ (f z : EReal)) x = {0} := by
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := hf
  have hK : IsLocallyLipschitzWithAt K f x := ⟨hK_nn, U, hU, hlip⟩
  refine Subset.antisymm ?_ ?_
  · rintro ξ ⟨_, _, u, η, t, ht_pos, ht0, hmem, hu, _, htη⟩
    have hzero : Tendsto (fun n ↦ t n • η n) atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [zero_mul] using ht0.mul_const K)
      filter_upwards [hu.eventually (interior_mem_nhds.2 hU)] with n hn
      rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
      exact mul_le_mul_of_nonneg_left (IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeSubdiff
        ⟨hK_nn, U, mem_interior_iff_mem_nhds.1 hn, hlip⟩
        (frechetSubdiff_coe_subset_clarkeSubdiff f (u n) (hmem n))) (ht_pos n).le
    exact mem_singleton_iff.2 (tendsto_nhds_unique htη hzero)
  · rw [singleton_subset_iff]
    obtain ⟨V, hV, hlipV⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1
      (show IsLocallyLipschitzWithAt (K.toNNReal : ℝ) f x by rwa [Real.coe_toNNReal K hK_nn])
    obtain ⟨_, u, hu, hdiff, hfderiv⟩ := nonempty_bouligandJacobian hV hlipV
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun n ↦ fderiv ℝ f (u n),
      fun n ↦ (1 : ℝ) / ((n : ℝ) + 1), inv_nat_pos, tendsto_inv_nat,
      fun n ↦ hasFDerivAt_mem_frechetSubdiff_coe (hdiff n).hasFDerivAt, hu,
      by simpa only [EReal.toReal_coe, Function.comp_def] using hK.continuousAt.tendsto.comp hu,
      by simpa [zero_smul] using tendsto_inv_nat.smul hfderiv⟩

/-! ### Inner-Product (Hilbert) Riesz Primal Subdifferentials -/
section InnerSubdiffs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- The primal (Riesz-identified) Fréchet subdifferential of `f : H → EReal` at `x : H`. -/
def innerFrechetSubdiff (f : H → EReal) (x : H) : Set H := {g | innerSL ℝ g ∈ frechetSubdiff f x}
theorem innerFrechetSubdiff_def (f : H → EReal) (x : H) :
    innerFrechetSubdiff f x = {g | innerSL ℝ g ∈ frechetSubdiff f x} := rfl
@[simp, grind =] theorem mem_innerFrechetSubdiff_iff {f : H → EReal} {x g : H} :
    g ∈ innerFrechetSubdiff f x ↔ innerSL ℝ g ∈ frechetSubdiff f x := Iff.rfl
/-- Metric `ε`-`δ` characterization of `VariationalAnalysis.innerFrechetSubdiff`. -/
theorem mem_innerFrechetSubdiff_iff_exists_pos {f : H → EReal} {x g : H} :
    g ∈ innerFrechetSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, ‖y - x‖ < δ →
        (((f x).toReal + ⟪g, y - x⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_exists_pos]; rfl
/-- At every point `x : H`, `innerFrechetSubdiff f x` is norm-closed in `H`. -/
theorem isClosed_innerFrechetSubdiff (f : H → EReal) (x : H) :
    IsClosed (innerFrechetSubdiff f x) :=
  (isClosed_frechetSubdiff f x).preimage (innerSL ℝ).continuous
/-- At every point `x : H`, `innerFrechetSubdiff f x` is convex. -/
theorem convex_innerFrechetSubdiff (f : H → EReal) (x : H) : Convex ℝ (innerFrechetSubdiff f x) :=
  (convex_frechetSubdiff f x).linear_preimage (innerSL ℝ).toLinearMap
/-- The primal (Riesz-identified) limiting subdifferential of `f : H → EReal` at `x : H`. -/
def innerLimitingSubdiff (f : H → EReal) (x : H) : Set H := {g | innerSL ℝ g ∈ limitingSubdiff f x}
theorem innerLimitingSubdiff_def (f : H → EReal) (x : H) :
    innerLimitingSubdiff f x = {g | innerSL ℝ g ∈ limitingSubdiff f x} := rfl
@[simp, grind =] theorem mem_innerLimitingSubdiff_iff {f : H → EReal} {x g : H} :
    g ∈ innerLimitingSubdiff f x ↔ innerSL ℝ g ∈ limitingSubdiff f x := Iff.rfl
/-- Every primal Fréchet subgradient belongs to `innerLimitingSubdiff`. -/
theorem innerFrechetSubdiff_subset_innerLimitingSubdiff (f : H → EReal) (x : H) :
    innerFrechetSubdiff f x ⊆ innerLimitingSubdiff f x :=
  fun _ hg ↦ frechetSubdiff_subset_limitingSubdiff f x hg
/-- At every point `x : H`, `innerLimitingSubdiff f x` is norm-closed in `H`. -/
theorem isClosed_innerLimitingSubdiff (f : H → EReal) (x : H) :
    IsClosed (innerLimitingSubdiff f x) :=
  (isClosed_limitingSubdiff f x).preimage (innerSL ℝ).continuous
/-- Sequential characterization of `innerLimitingSubdiff` in a complete inner product space. -/
theorem mem_innerLimitingSubdiff_iff_exists_seq [CompleteSpace H] {f : H → EReal} {x g : H} :
    g ∈ innerLimitingSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ (u d : ℕ → H), (∀ n, d n ∈ innerFrechetSubdiff f (u n)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal) ∧
        Tendsto d atTop (𝓝 g) := by
  let Φ := (InnerProductSpace.toDual ℝ H).symm
  exact ⟨fun ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩ ↦ ⟨hbot, htop, u, fun n ↦ Φ (η n),
      fun n ↦ by rw [mem_innerFrechetSubdiff_iff, innerSL_toDual_symm]; exact hmem n, hu, hval,
      by simpa [Φ, Function.comp_def, ← toDual_eq_innerSL] using
        (Φ.continuous.tendsto (innerSL ℝ g)).comp hη⟩,
    fun ⟨hbot, htop, u, d, hmem, hu, hval, hd⟩ ↦ ⟨hbot, htop, u, fun n ↦ innerSL ℝ (d n),
      hmem, hu, hval, ((innerSL ℝ).continuous.tendsto g).comp hd⟩⟩
/-- The primal (Riesz-identified) horizon subdifferential of `f : H → EReal` at `x : H`. -/
def innerHorizonSubdiff (f : H → EReal) (x : H) : Set H := {g | innerSL ℝ g ∈ horizonSubdiff f x}
theorem innerHorizonSubdiff_def (f : H → EReal) (x : H) :
    innerHorizonSubdiff f x = {g | innerSL ℝ g ∈ horizonSubdiff f x} := rfl
@[simp, grind =] theorem mem_innerHorizonSubdiff_iff {f : H → EReal} {x g : H} :
    g ∈ innerHorizonSubdiff f x ↔ innerSL ℝ g ∈ horizonSubdiff f x := Iff.rfl
/-- At every point `x : H`, `innerHorizonSubdiff f x` is norm-closed in `H`. -/
theorem isClosed_innerHorizonSubdiff (f : H → EReal) (x : H) :
    IsClosed (innerHorizonSubdiff f x) :=
  (isClosed_horizonSubdiff f x).preimage (innerSL ℝ).continuous
/-- `innerHorizonSubdiff f x` is closed under positive scalar multiplication. -/
theorem smul_mem_innerHorizonSubdiff {f : H → EReal} {x g : H} {c : ℝ}
    (hc : 0 < c) (hg : g ∈ innerHorizonSubdiff f x) : c • g ∈ innerHorizonSubdiff f x := by
  rw [mem_innerHorizonSubdiff_iff, map_smul]; exact smul_mem_horizonSubdiff hc hg
/-- Sequential characterization of `innerHorizonSubdiff` in a complete inner product space. -/
theorem mem_innerHorizonSubdiff_iff_exists_seq [CompleteSpace H] {f : H → EReal} {x g : H} :
    g ∈ innerHorizonSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ (u d : ℕ → H) (t : ℕ → ℝ), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ n, d n ∈ innerFrechetSubdiff f (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal) ∧
        Tendsto (fun n ↦ t n • d n) atTop (𝓝 g) := by
  let Φ := (InnerProductSpace.toDual ℝ H).symm
  exact ⟨fun ⟨hbot, htop, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩ ↦ ⟨hbot, htop, u,
      fun n ↦ Φ (η n), t, ht_pos, ht0,
      fun n ↦ by rw [mem_innerFrechetSubdiff_iff, innerSL_toDual_symm]; exact hmem n, hu, hval,
      by simpa [Φ, Function.comp_def, map_smul, ← toDual_eq_innerSL] using
        (Φ.continuous.tendsto (innerSL ℝ g)).comp htη⟩,
    fun ⟨hbot, htop, u, d, t, ht_pos, ht0, hmem, hu, hval, htd⟩ ↦ ⟨hbot, htop, u,
      fun n ↦ innerSL ℝ (d n), t, ht_pos, ht0, hmem, hu, hval,
      (((innerSL ℝ).continuous.tendsto g).comp htd).congr fun n ↦ by simp [map_smul]⟩⟩
private lemma innerSL_comp_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (e : H ≃ₗᵢ[ℝ] H') (g : H) :
    (innerSL ℝ (e g)).comp (e.toContinuousLinearEquiv : H →L[ℝ] H') = innerSL ℝ g := by
  ext v; simp [e.inner_map_map]
/-- Exact transport of `innerFrechetSubdiff` along a linear isometry equivalence. -/
theorem mem_innerFrechetSubdiff_comp_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {f : H' → EReal} (e : H ≃ₗᵢ[ℝ] H') {x g : H} :
    g ∈ innerFrechetSubdiff (f ∘ e) x ↔ e g ∈ innerFrechetSubdiff f (e x) := by
  rw [mem_innerFrechetSubdiff_iff, mem_innerFrechetSubdiff_iff,
    ← innerSL_comp_linearIsometryEquiv e g]
  exact mem_frechetSubdiff_comp_continuousLinearEquiv e.toContinuousLinearEquiv
/-- Exact transport of `innerLimitingSubdiff` along a linear isometry equivalence. -/
theorem mem_innerLimitingSubdiff_comp_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {f : H' → EReal} (e : H ≃ₗᵢ[ℝ] H') {x g : H} :
    g ∈ innerLimitingSubdiff (f ∘ e) x ↔ e g ∈ innerLimitingSubdiff f (e x) := by
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff,
    ← innerSL_comp_linearIsometryEquiv e g]
  exact mem_limitingSubdiff_comp_continuousLinearEquiv e.toContinuousLinearEquiv
/-- Exact transport of `innerHorizonSubdiff` along a linear isometry equivalence. -/
theorem mem_innerHorizonSubdiff_comp_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {f : H' → EReal} (e : H ≃ₗᵢ[ℝ] H') {x g : H} :
    g ∈ innerHorizonSubdiff (f ∘ e) x ↔ e g ∈ innerHorizonSubdiff f (e x) := by
  rw [mem_innerHorizonSubdiff_iff, mem_innerHorizonSubdiff_iff,
    ← innerSL_comp_linearIsometryEquiv e g]
  exact mem_horizonSubdiff_comp_continuousLinearEquiv e.toContinuousLinearEquiv
end InnerSubdiffs

/-! ### Smooth Local Lower Support Characterization (Rockafellar–Wets Prop. 8.5) -/
section SmoothLowerSupport
private noncomputable def shrinkSeq (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => min 1 (r 0)
  | n + 1 => min (shrinkSeq r n / 2) (r (n + 1))
private lemma shrinkSeq_pos {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) : ∀ n, 0 < shrinkSeq r n
  | 0 => lt_min zero_lt_one (hr 0)
  | n + 1 => lt_min (half_pos (shrinkSeq_pos hr n)) (hr (n + 1))
private lemma shrinkSeq_le_r (r : ℕ → ℝ) : ∀ n, shrinkSeq r n ≤ r n
  | 0 => min_le_right _ _
  | _ + 1 => min_le_right _ _
private lemma shrinkSeq_le_pow (r : ℕ → ℝ) : ∀ n, shrinkSeq r n ≤ (1 / 2 : ℝ) ^ n
  | 0 => by simp [shrinkSeq]
  | n + 1 => by
    change min (shrinkSeq r n / 2) (r (n + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1); rw [pow_succ]
    linarith [min_le_left (shrinkSeq r n / 2) (r (n + 1)), shrinkSeq_le_pow r n]
private lemma shrinkSeq_strictAnti {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) : StrictAnti (shrinkSeq r) :=
  strictAnti_nat_of_succ_lt fun n ↦
    (min_le_left (shrinkSeq r n / 2) (r (n + 1))).trans_lt (half_lt_self (shrinkSeq_pos hr n))
private lemma shrinkSeq_tendsto_zero {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    Tendsto (shrinkSeq r) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (shrinkSeq_pos hr n).le) (shrinkSeq_le_pow r)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
private lemma hasSum_harmonic_diff (m : ℕ) :
    HasSum (fun i : ℕ ↦ (1 : ℝ) / ((i + m : ℕ) + 1) - (1 : ℝ) / ((i + m + 1 : ℕ) + 1))
      ((1 : ℝ) / ((m : ℝ) + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum (N : ℕ) :
        ∑ i ∈ Finset.range N, ((1 : ℝ) / ((i + m : ℕ) + 1) - (1 : ℝ) / ((i + m + 1 : ℕ) + 1)) =
          (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / (((N + m : ℕ) : ℝ) + 1) := by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub (tendsto_inv_nat.comp (tendsto_add_atTop_nat m))
  · exact fun i ↦ sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
private lemma hasFDerivAt_norm_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {y : H} (hy : y ≠ 0) :
    HasFDerivAt (fun w : H ↦ ‖w‖) ((‖y‖)⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  rw [show ((fun x : ℝ ↦ Real.sqrt x) ∘ fun w : H ↦ ‖w‖ ^ 2) = fun w ↦ ‖w‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1
  ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; field_simp [hpos.ne']; ring
private noncomputable def bumpPhi (r : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) *
    max 0 (min 1 ((t - shrinkSeq r (n + 1)) / (shrinkSeq r n - shrinkSeq r (n + 1))))
private noncomputable def bumpRho (r : ℕ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..(2 * s), bumpPhi r t
private lemma bumpPhi_properties {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    Continuous (bumpPhi r) ∧ (∀ t, 0 ≤ bumpPhi r t) ∧ Monotone (bumpPhi r) ∧
      (∀ t ≤ 0, bumpPhi r t = 0) ∧
      ∀ k : ℕ, ∀ t, shrinkSeq r (k + 1) ≤ t → (1 : ℝ) / ((k : ℝ) + 2) ≤ bumpPhi r t := by
  let δ := shrinkSeq r; have hδ_pos := shrinkSeq_pos hr; have hδ_anti := shrinkSeq_strictAnti hr
  let w : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)
  have hw_nn (n : ℕ) : 0 ≤ w n :=
    sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  have hw_sum : Summable w := (hasSum_harmonic_diff 0).summable
  let ψ : ℕ → ℝ → ℝ := fun n t ↦ max 0 (min 1 ((t - δ (n + 1)) / (δ n - δ (n + 1))))
  have hterm_sum (t : ℝ) : Summable (fun n ↦ w n * ψ n t) :=
    hw_sum.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (le_max_left _ _))
      (fun n ↦ mul_le_of_le_one_right (hw_nn n) (max_le zero_le_one (min_le_left _ _)))
  have hden (n : ℕ) : 0 < δ n - δ (n + 1) := sub_pos.2 (hδ_anti (Nat.lt_succ_self n))
  refine ⟨continuous_tsum (fun n ↦ continuous_const.mul (continuous_const.max
      (continuous_const.min ((continuous_id.sub continuous_const).div_const _)))) hw_sum
      fun n t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn n) (le_max_left _ _))]
        exact mul_le_of_le_one_right (hw_nn n) (max_le zero_le_one (min_le_left _ _)),
    fun t ↦ tsum_nonneg fun n ↦ mul_nonneg (hw_nn n) (le_max_left _ _),
    fun a b hab ↦ (hterm_sum a).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right (by linarith)
        (hden n).le))) (hw_nn n)) (hterm_sum b),
    fun t ht ↦ by
      have hψ0 (n : ℕ) : ψ n t = 0 := max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hδ_pos (n + 1)]) (hden n).le))
      change ∑' n, w n * ψ n t = 0; simp [hψ0], fun k t ht ↦ ?_⟩
  have hsplit := (hterm_sum t).sum_add_tsum_nat_add (k + 1)
  have hpre : 0 ≤ ∑ i ∈ Finset.range (k + 1), w i * ψ i t :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (le_max_left _ _)
  have htail_eq : (fun i : ℕ ↦ w (i + (k + 1)) * ψ (i + (k + 1)) t) = fun i ↦ w (i + (k + 1)) :=
    funext fun i ↦ by
      have hle : δ (i + (k + 1)) ≤ t := (hδ_anti.antitone (Nat.le_add_left (k + 1) i)).trans ht
      have h1 : (1 : ℝ) ≤ (t - δ (i + (k + 1) + 1)) / (δ (i + (k + 1)) - δ (i + (k + 1) + 1)) :=
        (one_le_div (hden (i + (k + 1)))).2 (by linarith)
      simp [ψ, min_eq_left h1]
  have htail_sum : ∑' i : ℕ, w (i + (k + 1)) = (1 : ℝ) / ((k : ℝ) + 2) := by
    have h1 := (hasSum_harmonic_diff (k + 1)).tsum_eq
    rw [show (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((k : ℝ) + 2) by push_cast; ring] at h1
    convert h1 using 1
  change (1 : ℝ) / ((k : ℝ) + 2) ≤ ∑' n, w n * ψ n t; linarith [hsplit, htail_eq ▸ htail_sum]
private lemma bumpRho_properties {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    ContDiff ℝ 1 (bumpRho r) ∧ (∀ s, HasDerivAt (bumpRho r) (2 * bumpPhi r (2 * s)) s) ∧
      (∀ s ≤ 0, bumpRho r s = 0) ∧ (∀ s, 0 ≤ deriv (bumpRho r) s) ∧ deriv (bumpRho r) 0 = 0 ∧
      (∀ s, 0 ≤ bumpRho r s) ∧ (∀ s, 0 ≤ s → bumpRho r s ≤ 2 * s * bumpPhi r (2 * s)) ∧
      (∀ s, 0 < s → s < shrinkSeq r 0 →
        ∃ n : ℕ, s < r n ∧ (1 / ((n : ℝ) + 2)) * s ≤ bumpRho r s) := by
  obtain ⟨hφ_c, hφ_nn, hφ_mono, hφ0, hφ_ge⟩ := bumpPhi_properties hr
  have hderiv (s : ℝ) : HasDerivAt (bumpRho r) (2 * bumpPhi r (2 * s)) s := by
    rw [mul_comm (2 : ℝ)]
    exact (intervalIntegral.integral_hasDerivAt_right (hφ_c.intervalIntegrable 0 (2 * s))
      (hφ_c.stronglyMeasurableAtFilter _ _) hφ_c.continuousAt).comp s
      (by simpa using (hasDerivAt_id s).const_mul 2)
  have h0 {s : ℝ} (hs : s ≤ 0) : bumpRho r s = 0 := by
    dsimp only [bumpRho]
    rw [intervalIntegral.integral_congr fun t ht ↦ hφ0 t (by
      rw [Set.uIcc_of_ge (by linarith)] at ht; exact ht.2), intervalIntegral.integral_zero]
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun s ↦ (hderiv s).differentiableAt, by
      rw [show deriv (bumpRho r) = fun s ↦ 2 * bumpPhi r (2 * s) from
        funext fun s ↦ (hderiv s).deriv]
      exact continuous_const.mul (hφ_c.comp (continuous_const.mul continuous_id))⟩,
    hderiv, fun _ hs ↦ h0 hs, fun s ↦ by rw [(hderiv s).deriv]; positivity [hφ_nn (2 * s)],
    by rw [(hderiv 0).deriv, mul_zero, hφ0 0 le_rfl, mul_zero],
    fun s ↦ (le_or_gt s 0).elim (fun hs ↦ (h0 hs).ge) fun hs ↦
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hφ_nn t,
    fun s hs ↦ by
      rw [show 2 * s * bumpPhi r (2 * s) = ∫ _ in (0 : ℝ)..(2 * s), bumpPhi r (2 * s) by simp]
      exact intervalIntegral.integral_mono_on (by linarith) (hφ_c.intervalIntegrable 0 (2 * s))
        intervalIntegrable_const fun t ht ↦ hφ_mono ht.2, fun s hs_pos hs_lt ↦ ?_⟩
  classical
  have hex : ∃ m : ℕ, shrinkSeq r m ≤ s :=
    let ⟨m, hm⟩ := ((shrinkSeq_tendsto_zero hr).eventually (Iio_mem_nhds hs_pos)).exists; ⟨m, hm.le⟩
  cases hm_eq : Nat.find hex with
  | zero => linarith [hm_eq ▸ Nat.find_spec hex]
  | succ n =>
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφ_c.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
      (hφ_c.intervalIntegrable (μ := MeasureTheory.volume) s (2 * s))
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..s, bumpPhi r t :=
      intervalIntegral.integral_nonneg hs_pos.le fun t _ ↦ hφ_nn t
    have h2 : s * bumpPhi r s ≤ ∫ t in s..(2 * s), bumpPhi r t := by
      rw [show s * bumpPhi r s = ∫ _ in s..(2 * s), bumpPhi r s by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hφ_c.intervalIntegrable s (2 * s)) fun t ht ↦ hφ_mono ht.1
    refine ⟨n, (not_le.1 (Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self n))).trans_le
      (shrinkSeq_le_r r n), ?_⟩
    have hle := mul_le_mul_of_nonneg_right (hφ_ge n s (hm_eq ▸ Nat.find_spec hex)) hs_pos.le
    change _ ≤ ∫ t in (0 : ℝ)..(2 * s), bumpPhi r t; linarith
private lemma bumpRho_radial_contDiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (x : H) :
    ContDiff ℝ 1 (fun v : H ↦ bumpRho r ‖v - x‖) ∧
      HasFDerivAt (fun v : H ↦ bumpRho r ‖v - x‖) (0 : H →L[ℝ] ℝ) x := by
  classical
  obtain ⟨hφ_c, hφ_nn, _, hφ0, _⟩ := bumpPhi_properties hr
  obtain ⟨_, hρ_d, hρ0, _, _, hρ_nn, hρ_up, _⟩ := bumpRho_properties hr
  let G : H → ℝ := fun v ↦ bumpRho r ‖v - x‖
  have hG0 : HasFDerivAt G (0 : H →L[ℝ] ℝ) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    have hc_fn : Continuous (fun h : H ↦ 2 * bumpPhi r (2 * ‖h‖)) :=
      continuous_const.mul (hφ_c.comp (continuous_const.mul continuous_norm))
    filter_upwards [(by simpa [hφ0 0 le_rfl] using hc_fn.tendsto (0 : H) :
      Tendsto (fun h : H ↦ 2 * bumpPhi r (2 * ‖h‖)) (𝓝 (0 : H)) (𝓝 0)).eventually
        (Iio_mem_nhds hc)] with h hh
    simp only [G, add_sub_cancel_left, sub_self, norm_zero, hρ0 0 le_rfl, sub_zero, zero_apply,
      Real.norm_eq_abs, abs_of_nonneg (hρ_nn _)]
    linarith [hρ_up ‖h‖ (norm_nonneg h), mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)]
  have hGne {v : H} (hv : v ≠ x) :
      HasFDerivAt G ((2 * bumpPhi r (2 * ‖v - x‖) / ‖v - x‖) • innerSL ℝ (v - x)) v := by
    have hcomp := (hρ_d ‖v - x‖).comp_hasFDerivAt v
      ((hasFDerivAt_norm_of_ne_zero (sub_ne_zero.2 hv)).comp v ((hasFDerivAt_id v).sub_const x))
    change HasFDerivAt G _ v at hcomp; convert hcomp using 1
    exact ContinuousLinearMap.ext fun u ↦ by simp; ring
  have hdiff (v : H) : DifferentiableAt ℝ G v := by
    rcases eq_or_ne v x with rfl | hv; · exact hG0.differentiableAt
    · exact (hGne hv).differentiableAt
  refine ⟨contDiff_one_iff_fderiv.2 ⟨hdiff, continuous_iff_continuousAt.2 fun v ↦ ?_⟩, hG0⟩
  rcases eq_or_ne v x with rfl | hv
  · rw [Metric.continuousAt_iff]; intro ε hε
    have hc_fn : Continuous (fun w : H ↦ 2 * bumpPhi r (2 * ‖w - v‖)) :=
      continuous_const.mul
        (hφ_c.comp (continuous_const.mul (continuous_id.sub continuous_const).norm))
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 ((by simpa [hφ0 0 le_rfl] using hc_fn.tendsto v :
      Tendsto (fun w : H ↦ 2 * bumpPhi r (2 * ‖w - v‖)) (𝓝 v) (𝓝 0)).eventually (Iio_mem_nhds hε))
    refine ⟨η, hη, fun w hw ↦ ?_⟩; rw [hG0.fderiv, dist_zero_right]
    by_cases hwx : w = v
    · rw [hwx, hG0.fderiv, norm_zero]; exact hε
    · rw [(hGne hwx).fderiv, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (hφ_nn _)) (norm_nonneg _))]
      have hni : ‖innerSL ℝ (w - v)‖ ≤ ‖w - v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
          simpa only [Real.norm_eq_abs, innerSL_apply_apply] using abs_real_inner_le_norm (w - v) u
      have hm := mul_le_mul_of_nonneg_left hni
        (div_nonneg (mul_nonneg zero_le_two (hφ_nn (2 * ‖w - v‖))) (norm_nonneg (w - v)))
      rw [div_mul_cancel₀ _ (norm_pos_iff.2 (sub_ne_zero.2 hwx)).ne'] at hm
      exact hm.trans_lt (hball hw)
  · refine ContinuousAt.congr ?_ (show fderiv ℝ G =ᶠ[𝓝 v]
        fun w : H ↦ (2 * bumpPhi r (2 * ‖w - x‖) / ‖w - x‖) • innerSL ℝ (w - x) by
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw; exact (hGne hw).fderiv).symm
    have hn : ContinuousAt (fun w : H ↦ ‖w - x‖) v :=
      (continuous_id.sub continuous_const).norm.continuousAt
    exact ((continuousAt_const.mul (hφ_c.continuousAt.comp (continuousAt_const.mul hn))).div hn
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hv))).smul
        ((innerSL ℝ).continuous.continuousAt.comp (continuous_id.sub continuous_const).continuousAt)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma mem_frechetSubdiff_of_lower_support {f : H → EReal} {x : H} {ξ : H →L[ℝ] ℝ}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) {U : Set H} {h : H → ℝ} (hU : U ∈ 𝓝 x)
    (hx_eq : h x = (f x).toReal) (hderiv : HasFDerivAt h ξ x)
    (hle : ∀ v ∈ U, (h v : EReal) ≤ f v) : ξ ∈ frechetSubdiff f x := by
  rw [mem_frechetSubdiff_iff]; refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  filter_upwards [hU, hderiv.isLittleO.bound hε] with v hvU hv_err
  rw [Real.norm_eq_abs, hx_eq] at hv_err
  exact (EReal.coe_le_coe_iff.2 (by linarith [(abs_le.1 hv_err).1])).trans (hle v hvU)
/-- **Rockafellar–Wets Prop. 8.5 (global `C¹` dual form)** on a real inner product space `H`. -/
theorem mem_frechetSubdiff_iff_exists_contDiff {f : H → EReal} {x : H} {ξ : H →L[ℝ] ℝ}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    ξ ∈ frechetSubdiff f x ↔ ∃ (U : Set H) (h : H → ℝ), U ∈ 𝓝 x ∧ ContDiff ℝ 1 h ∧
      h x = (f x).toReal ∧ HasFDerivAt h ξ x ∧ ∀ v ∈ U, (h v : EReal) ≤ f v := by
  refine ⟨fun hξ ↦ ?_, fun ⟨_, _, hU, _, hx_eq, hd, hle⟩ ↦
    mem_frechetSubdiff_of_lower_support hbot htop hU hx_eq hd hle⟩
  rw [mem_frechetSubdiff_iff_exists_pos] at hξ
  choose r hr_pos hr using fun n : ℕ ↦ hξ.2.2 (1 / ((n : ℝ) + 2)) (by positivity)
  obtain ⟨_, _, hρ0, _, _, _, _, hρ_scale⟩ := bumpRho_properties hr_pos
  obtain ⟨hG_c1, hG0⟩ := bumpRho_radial_contDiff hr_pos x
  let h : H → ℝ := fun v ↦ (f x).toReal + ξ (v - x) - bumpRho r ‖v - x‖
  refine ⟨Metric.ball x (shrinkSeq r 0), h, Metric.ball_mem_nhds x (shrinkSeq_pos hr_pos 0),
    (contDiff_const.add (ξ.contDiff.comp (contDiff_id.sub contDiff_const))).sub hG_c1,
    by simp [h, hρ0 0 le_rfl], ?_, ?_⟩
  · have hhd := ((hasFDerivAt_const (f x).toReal x).add
      (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))).sub hG0
    change HasFDerivAt h _ x at hhd; convert hhd using 1; ext v; simp
  · intro v hv; rw [Metric.mem_ball, dist_eq_norm] at hv
    rcases eq_or_ne v x with rfl | hvx
    · simp [h, hρ0 0 le_rfl, EReal.coe_toReal htop hbot]
    · obtain ⟨n, hvr, hρle⟩ := hρ_scale ‖v - x‖ (norm_pos_iff.2 (sub_ne_zero.2 hvx)) hv
      exact (EReal.coe_le_coe_iff.2 (by dsimp [h]; linarith)).trans (hr n v hvr)
/-- **Rockafellar–Wets Prop. 8.5 (local `C¹` dual form)** on a real inner product space `H`. -/
theorem mem_frechetSubdiff_iff_exists_contDiffAt {f : H → EReal} {x : H} {ξ : H →L[ℝ] ℝ}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    ξ ∈ frechetSubdiff f x ↔ ∃ (U : Set H) (h : H → ℝ), U ∈ 𝓝 x ∧ ContDiffOn ℝ 1 h U ∧
      h x = (f x).toReal ∧ HasFDerivAt h ξ x ∧ ∀ v ∈ U, (h v : EReal) ≤ f v :=
  ⟨fun hξ ↦ let ⟨U, h, hU, hc1, hx, hd, hle⟩ :=
      (mem_frechetSubdiff_iff_exists_contDiff hbot htop).1 hξ
    ⟨U, h, hU, hc1.contDiffOn, hx, hd, hle⟩,
   fun ⟨_, _, hU, _, hx, hd, hle⟩ ↦ mem_frechetSubdiff_of_lower_support hbot htop hU hx hd hle⟩
/-- **Rockafellar–Wets Prop. 8.5 (global `C¹` primal gradient form)** on a Hilbert space `H`. -/
theorem mem_innerFrechetSubdiff_iff_exists_contDiff [CompleteSpace H] {f : H → EReal} {x d : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    d ∈ innerFrechetSubdiff f x ↔ ∃ (U : Set H) (h : H → ℝ), U ∈ 𝓝 x ∧ ContDiff ℝ 1 h ∧
      h x = (f x).toReal ∧ HasGradientAt h d x ∧ ∀ v ∈ U, (h v : EReal) ≤ f v := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_exists_contDiff hbot htop]
  simp_rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
/-- **Rockafellar–Wets Prop. 8.5 (local `C¹` primal gradient form)** on a Hilbert space `H`. -/
theorem mem_innerFrechetSubdiff_iff_exists_contDiffAt [CompleteSpace H] {f : H → EReal} {x d : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    d ∈ innerFrechetSubdiff f x ↔ ∃ (U : Set H) (h : H → ℝ), U ∈ 𝓝 x ∧ ContDiffOn ℝ 1 h U ∧
      h x = (f x).toReal ∧ HasGradientAt h d x ∧ ∀ v ∈ U, (h v : EReal) ≤ f v := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_exists_contDiffAt hbot htop]
  simp_rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
end SmoothLowerSupport

/-! ### Epigraph, Local Lower Semicontinuity, and Extended-Real Clarke Subdifferential -/
section EpigraphAndLocalLsc
/-- The real epigraph `epi f = {(x, α) : E × ℝ | f x ≤ α}` of `f : E → EReal`. -/
def epigraph {E : Type*} (f : E → EReal) : Set (E × ℝ) := {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}
theorem epigraph_def {E : Type*} (f : E → EReal) :
    epigraph f = {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := rfl
@[simp, grind =] theorem mem_epigraph_iff {E : Type*} {f : E → EReal} {p : E × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl
variable {E : Type*} [SeminormedAddCommGroup E]
/-- Local lower semicontinuity of `f : E → EReal` at `x : E` (Rockafellar–Wets Def. 1.33): `f x` is
finite and there exists `ε > 0` such that `{v | ‖v - x‖ ≤ ε ∧ f v ≤ α}` is closed for every
`α ≤ (f x).toReal + ε`. -/
def IsLocallyLowerSemicontinuousAt (f : E → EReal) (x : E) : Prop :=
  f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ ε > (0 : ℝ), ∀ α : ℝ, α ≤ (f x).toReal + ε →
    IsClosed {v : E | ‖v - x‖ ≤ ε ∧ f v ≤ (α : EReal)}
theorem isLocallyLowerSemicontinuousAt_def (f : E → EReal) (x : E) :
    IsLocallyLowerSemicontinuousAt f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ ε > (0 : ℝ), ∀ α : ℝ,
      α ≤ (f x).toReal + ε → IsClosed {v : E | ‖v - x‖ ≤ ε ∧ f v ≤ (α : EReal)} := Iff.rfl
@[simp, grind =] theorem isLocallyLowerSemicontinuousAt_iff {f : E → EReal} {x : E} :
    IsLocallyLowerSemicontinuousAt f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∃ ε > (0 : ℝ), ∀ α : ℝ,
      α ≤ (f x).toReal + ε → IsClosed {v : E | ‖v - x‖ ≤ ε ∧ f v ≤ (α : EReal)} := Iff.rfl
/-- Local lower semicontinuity at `x` implies `f x ≠ ⊥`. -/
theorem IsLocallyLowerSemicontinuousAt.ne_bot {f : E → EReal} {x : E}
    (hf : IsLocallyLowerSemicontinuousAt f x) : f x ≠ ⊥ := hf.1
/-- Local lower semicontinuity at `x` implies `f x ≠ ⊤`. -/
theorem IsLocallyLowerSemicontinuousAt.ne_top {f : E → EReal} {x : E}
    (hf : IsLocallyLowerSemicontinuousAt f x) : f x ≠ ⊤ := hf.2.1
/-- Local lower semicontinuity at `x` implies pointwise `LowerSemicontinuousAt f x`. -/
theorem IsLocallyLowerSemicontinuousAt.lowerSemicontinuousAt {f : E → EReal} {x : E}
    (hf : IsLocallyLowerSemicontinuousAt f x) : LowerSemicontinuousAt f x := by
  rcases hf with ⟨hbot, htop, ε, hε, hcl⟩; intro y hy
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  obtain ⟨r, hyr, hrlt⟩ := EReal.exists_between_coe_real (hfx ▸ hy)
  have hxS : x ∉ {v : E | ‖v - x‖ ≤ ε ∧ f v ≤ (r : EReal)} := fun h ↦ hrlt.not_ge (hfx ▸ h.2)
  filter_upwards [Metric.ball_mem_nhds x hε,
    (hcl r (by linarith [EReal.coe_lt_coe_iff.1 hrlt])).isOpen_compl.mem_nhds hxS] with v hvB hvS
  exact hyr.trans (not_le.1 fun h ↦
    hvS ⟨by simpa [dist_eq_norm] using (Metric.mem_ball.1 hvB).le, h⟩)
/-- Equivalence between `IsLocallyLowerSemicontinuousAt f x` and local closedness of `epigraph f`
around `(x, (f x).toReal)`. -/
theorem isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter {f : E → EReal} {x : E} :
    IsLocallyLowerSemicontinuousAt f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ ε > (0 : ℝ), IsClosed (epigraph f ∩
        (Metric.closedBall x ε ×ˢ Metric.closedBall (f x).toReal ε)) := by
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ ⟨?_, ?_⟩
  · rintro ⟨ε, hε, hcl⟩
    refine ⟨ε, hε, isSeqClosed_iff_isClosed.1 fun p q hp hlim ↦ ?_⟩
    have hq_box : q ∈ Metric.closedBall x ε ×ˢ Metric.closedBall (f x).toReal ε :=
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).mem_of_tendsto hlim
        (Eventually.of_forall fun n ↦ (hp n).2)
    refine ⟨?_, hq_box⟩
    have hq1 := (continuous_fst.tendsto q).comp hlim
    have hq2 := (continuous_snd.tendsto q).comp hlim
    have hq2_le : q.2 ≤ (f x).toReal + ε := by
      have h := Metric.mem_closedBall.1 hq_box.2; rw [Real.dist_eq] at h; linarith [(abs_le.1 h).2]
    rcases eq_or_lt_of_le hq2_le with hq_eq | hq_lt
    · refine ((hcl q.2 hq_eq.le).mem_of_tendsto hq1 (Eventually.of_forall fun n ↦ ⟨by
        simpa [dist_eq_norm] using Metric.mem_closedBall.1 (hp n).2.1, (hp n).1.trans
          (EReal.coe_le_coe_iff.2 (by
            have h := Metric.mem_closedBall.1 (hp n).2.2
            rw [Real.dist_eq] at h; linarith [(abs_le.1 h).2]))⟩)).2
    · have hle_all (β : ℝ) (hβ : q.2 < β) : f q.1 ≤ (β : EReal) := by
        let β' : ℝ := min β ((f x).toReal + ε)
        have hev : ∀ᶠ n in atTop, (p n).1 ∈ {v : E | ‖v - x‖ ≤ ε ∧ f v ≤ (β' : EReal)} := by
          filter_upwards [hq2.eventually (Iio_mem_nhds (lt_min hβ hq_lt))] with n hn
          exact ⟨by simpa [dist_eq_norm] using Metric.mem_closedBall.1 (hp n).2.1,
            (hp n).1.trans (EReal.coe_le_coe_iff.2 hn.le)⟩
        exact ((hcl β' (min_le_right _ _)).mem_of_tendsto hq1 hev).2.trans
          (EReal.coe_le_coe_iff.2 (min_le_left _ _))
      change f q.1 ≤ (q.2 : EReal)
      cases hfq : f q.1 with
      | bot => exact bot_le
      | top =>
        exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 (hfq ▸ hle_all (q.2 + 1) (by linarith))))
      | coe a =>
        rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have := hle_all (q.2 + δ) (by linarith); rwa [hfq, EReal.coe_le_coe_iff] at this
  · rintro ⟨ε, hε, hcl⟩
    let r : ℝ := (f x).toReal; have hfx : f x = (r : EReal) := (EReal.coe_toReal htop hbot).symm
    have hp₀_not : (x, r - ε / 2) ∉
        epigraph f ∩ (Metric.closedBall x ε ×ˢ Metric.closedBall r ε) := fun h ↦ by
      have hle : (r : EReal) ≤ ((r - ε / 2 : ℝ) : EReal) := hfx ▸ h.1
      rw [EReal.coe_le_coe_iff] at hle; linarith
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hp₀_not
    let δ : ℝ := min (ε / 2) (η / 2)
    have hδ_lt_η : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
    refine ⟨δ, lt_min (half_pos hε) (half_pos hη), fun α hα ↦ ?_⟩
    by_cases hα_low : α ≤ r - ε / 2
    · rw [show {v : E | ‖v - x‖ ≤ δ ∧ f v ≤ (α : EReal)} = ∅ from
        eq_empty_of_forall_notMem fun v hv ↦ hball (by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          exact hv.1.trans_lt hδ_lt_η : ((v, r - ε / 2) : E × ℝ) ∈ Metric.ball _ η)
          ⟨hv.2.trans (EReal.coe_le_coe_iff.2 hα_low),
            ⟨Metric.mem_closedBall.2
                (by rw [dist_eq_norm]; linarith [hv.1, min_le_left (ε / 2) (η / 2)]),
              Metric.mem_closedBall.2 (by
                rw [Real.dist_eq, show r - ε / 2 - r = -(ε / 2) by ring, abs_neg,
                  abs_of_pos (half_pos hε)]; linarith)⟩⟩]
      exact isClosed_empty
    · push Not at hα_low
      rw [show {v : E | ‖v - x‖ ≤ δ ∧ f v ≤ (α : EReal)} = Metric.closedBall x δ ∩
          (fun v : E ↦ (v, α)) ⁻¹'
            (epigraph f ∩ (Metric.closedBall x ε ×ˢ Metric.closedBall r ε)) by
        ext v; simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
          mem_preimage, mem_epigraph_iff, mem_prod, Real.norm_eq_abs, abs_le]
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        exact ⟨fun ⟨hv, hfv⟩ ↦ ⟨hv, hfv, by linarith, by linarith, by linarith⟩,
          fun ⟨hv, hfv, _, _⟩ ↦ ⟨hv, hfv⟩⟩]
      exact Metric.isClosed_closedBall.inter (hcl.preimage (continuous_id.prodMk continuous_const))
/-- A globally lower semicontinuous function is locally lower semicontinuous at any finite point. -/
theorem _root_.LowerSemicontinuous.isLocallyLowerSemicontinuousAt {f : E → EReal}
    (hf : LowerSemicontinuous f) {x : E} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    IsLocallyLowerSemicontinuousAt f x :=
  ⟨hbot, htop, 1, zero_lt_one, fun α _ ↦ by
    rw [show {v : E | ‖v - x‖ ≤ 1 ∧ f v ≤ (α : EReal)} =
        Metric.closedBall x 1 ∩ {v : E | f v ≤ (α : EReal)} by
      ext v; simp [Metric.mem_closedBall, dist_eq_norm]]
    exact Metric.isClosed_closedBall.inter (hf.isClosed_preimage (α : EReal))⟩
/-- Any locally Lipschitz `f : E → ℝ` yields a locally lower semicontinuous `z ↦ (f z : EReal)`. -/
theorem IsLocallyLipschitzAt.isLocallyLowerSemicontinuousAt_coe {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    IsLocallyLowerSemicontinuousAt (fun z ↦ (f z : EReal)) x := by
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := hf; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hsub := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcont : ContinuousOn f (Metric.closedBall x (r / 2)) :=
    (lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK_nn] using
        hlip y (hsub hy) z (hsub hz) : LipschitzOnWith K.toNNReal f _).continuousOn
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, r / 2, half_pos hr, fun α _ ↦ ?_⟩
  rw [show {v : E | ‖v - x‖ ≤ r / 2 ∧ (f v : EReal) ≤ (α : EReal)} =
      Metric.closedBall x (r / 2) ∩ f ⁻¹' Set.Iic α by
    ext v; simp [Metric.mem_closedBall, dist_eq_norm]]
  exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
end EpigraphAndLocalLsc

/-! ### Extended-Real Clarke Subdifferential and Epigraph Normal Cones -/
section ErealClarkeDefs
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- The extended-real Clarke subdifferential of `f : E → EReal` at `x : E` (Rockafellar–Wets
Sec. 8.J), empty when `f x = ⊥` or `f x = ⊤`, and otherwise consisting of functionals `ξ` whose
epigraphical lift `epigraphLinear ξ` belongs to the closed convex hull of the limiting normal cone
to `epigraph f` at `(x, (f x).toReal)`. -/
def erealClarkeSubdiff (f : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
    epigraphLinear ξ ∈ closure (convexHull ℝ (limitingNormalCone (epigraph f) (x, (f x).toReal)))}
theorem erealClarkeSubdiff_def (f : E → EReal) (x : E) : erealClarkeSubdiff f x =
    {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ epigraphLinear ξ ∈
      closure (convexHull ℝ (limitingNormalCone (epigraph f) (x, (f x).toReal)))} := rfl
@[simp, grind =] theorem mem_erealClarkeSubdiff_iff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ erealClarkeSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ epigraphLinear ξ ∈
      closure (convexHull ℝ (limitingNormalCone (epigraph f) (x, (f x).toReal))) := Iff.rfl
/-- Where `f x = ⊥`, `erealClarkeSubdiff f x` is empty. -/
theorem erealClarkeSubdiff_eq_empty_of_eq_bot {f : E → EReal} {x : E} (hx : f x = ⊥) :
    erealClarkeSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx
/-- Where `f x = ⊤`, `erealClarkeSubdiff f x` is empty. -/
theorem erealClarkeSubdiff_eq_empty_of_eq_top {f : E → EReal} {x : E} (hx : f x = ⊤) :
    erealClarkeSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx
private lemma continuous_epigraphLinear :
    Continuous (epigraphLinear : (E →L[ℝ] ℝ) → (E × ℝ) →L[ℝ] ℝ) :=
  continuous_comp_fst.sub continuous_const
/-- At every point `x : E`, `erealClarkeSubdiff f x` is norm-closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_erealClarkeSubdiff (f : E → EReal) (x : E) :
    IsClosed (erealClarkeSubdiff f x) := by
  by_cases hfin : f x ≠ ⊥ ∧ f x ≠ ⊤
  · rw [show erealClarkeSubdiff f x = epigraphLinear ⁻¹'
        closure (convexHull ℝ (limitingNormalCone (epigraph f) (x, (f x).toReal))) by
      ext ξ; simp [hfin.1, hfin.2]]
    exact isClosed_closure.preimage continuous_epigraphLinear
  · rw [show erealClarkeSubdiff f x = ∅ from eq_empty_of_forall_notMem fun _ h ↦ hfin ⟨h.1, h.2.1⟩]
    exact isClosed_empty
/-- At every point `x : E`, `erealClarkeSubdiff f x` is convex. -/
theorem convex_erealClarkeSubdiff (f : E → EReal) (x : E) : Convex ℝ (erealClarkeSubdiff f x) := by
  rintro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab; refine ⟨hξ₁.1, hξ₁.2.1, ?_⟩
  rw [show epigraphLinear (a • ξ₁ + b • ξ₂) = a • epigraphLinear ξ₁ + b • epigraphLinear ξ₂ from
    ContinuousLinearMap.ext fun p ↦ by
      simp only [epigraphLinear_apply, add_apply, smul_apply, smul_eq_mul]
      calc a * ξ₁ p.1 + b * ξ₂ p.1 - p.2
          = a * ξ₁ p.1 + b * ξ₂ p.1 - (a + b) * p.2 := by rw [hab, one_mul]
        _ = a * (ξ₁ p.1 - p.2) + b * (ξ₂ p.1 - p.2) := by ring]
  exact (convex_convexHull ℝ _).closure hξ₁.2.2 hξ₂.2.2 ha hb hab
/-- The primal (Riesz-identified) extended-real Clarke subdifferential on an inner product space. -/
def innerErealClarkeSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x : H) : Set H := {g | innerSL ℝ g ∈ erealClarkeSubdiff f x}
theorem innerErealClarkeSubdiff_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x : H) :
    innerErealClarkeSubdiff f x = {g | innerSL ℝ g ∈ erealClarkeSubdiff f x} := rfl
@[simp, grind =] theorem mem_innerErealClarkeSubdiff_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x g : H} :
    g ∈ innerErealClarkeSubdiff f x ↔ innerSL ℝ g ∈ erealClarkeSubdiff f x := Iff.rfl
/-- At every point `x : H`, `innerErealClarkeSubdiff f x` is norm-closed in `H`. -/
theorem isClosed_innerErealClarkeSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x : H) : IsClosed (innerErealClarkeSubdiff f x) :=
  (isClosed_erealClarkeSubdiff f x).preimage (innerSL ℝ).continuous
/-- At every point `x : H`, `innerErealClarkeSubdiff f x` is convex. -/
theorem convex_innerErealClarkeSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x : H) : Convex ℝ (innerErealClarkeSubdiff f x) :=
  (convex_erealClarkeSubdiff f x).linear_preimage (innerSL ℝ).toLinearMap
end ErealClarkeDefs

/-! ### Epigraph Normal-Cone Identifications and Lewis–Sendov Decomposition -/
section EpigraphNormalCones
private lemma snd_nonpos_of_mem_frechetNormalCone_epigraph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {u : E} {α : ℝ} {Φ : (E × ℝ) →L[ℝ] ℝ}
    (hΦ : Φ ∈ frechetNormalCone (epigraph f) (u, α)) : Φ (0, 1) ≤ 0 := by
  rw [mem_frechetNormalCone_iff_exists_pos] at hΦ; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := hΦ.2 ε hε; let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
  have hsub : (u, α + t) - (u, α) = t • ((0 : E), (1 : ℝ)) := by ext <;> simp
  have hnorm : ‖(u, α + t) - (u, α)‖ = t := by
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_def]; simp
  have hineq := hball (u, α + t) (hΦ.1.trans (EReal.coe_le_coe_iff.2 (by linarith)))
    (hnorm.symm ▸ half_lt_self hδ)
  rw [hnorm, hsub, Φ.map_smul, smul_eq_mul] at hineq
  linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * Φ (0, 1) ≤ t * ε)]
private lemma snd_nonpos_of_mem_limitingNormalCone_epigraph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {p : E × ℝ} {Φ : (E × ℝ) →L[ℝ] ℝ}
    (hΦ : Φ ∈ limitingNormalCone (epigraph f) p) : Φ (0, 1) ≤ 0 :=
  let ⟨_, _, hmem, _, hη⟩ := hΦ
  le_of_tendsto' (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.tendsto Φ).comp hη)
    fun n ↦ snd_nonpos_of_mem_frechetNormalCone_epigraph (hmem n)
private lemma eq_coe_of_mem_frechetNormalCone_epigraph_of_snd_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {u : E} {α : ℝ} {Φ : (E × ℝ) →L[ℝ] ℝ}
    (hΦ : Φ ∈ frechetNormalCone (epigraph f) (u, α)) (hneg : Φ (0, 1) < 0) : f u = (α : EReal) := by
  by_contra hne; obtain ⟨s, hfs, hsα⟩ := EReal.exists_between_coe_real (lt_of_le_of_ne hΦ.1 hne)
  rw [mem_frechetNormalCone_iff_exists_pos] at hΦ
  obtain ⟨δ, hδ, hball⟩ := hΦ.2 (-(Φ (0, 1)) / 2) (half_pos (neg_pos.2 hneg))
  let t : ℝ := min (δ / 2) (α - s)
  have ht : 0 < t := lt_min (half_pos hδ) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hsα))
  have hsub : (u, α - t) - (u, α) = (-t) • ((0 : E), (1 : ℝ)) := by ext <;> simp
  have hnorm : ‖(u, α - t) - (u, α)‖ = t := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, Prod.norm_def]; simp
  have hineq := hball (u, α - t)
    (hfs.le.trans (EReal.coe_le_coe_iff.2 (by linarith [min_le_right (δ / 2) (α - s)])))
    (hnorm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [hnorm, hsub, Φ.map_smul, smul_eq_mul] at hineq
  linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * -(Φ (0, 1)) ≤ t * (-(Φ (0, 1)) / 2))]
private lemma clm_prod_real_decomp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : (E × ℝ) →L[ℝ] ℝ) :
    Φ = (Φ.comp (ContinuousLinearMap.inl ℝ E ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      Φ (0, 1) • ContinuousLinearMap.snd ℝ E ℝ := ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
  have h : (v, t) = (v, 0) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
  change Φ (v, t) = Φ (v, 0) + Φ (0, 1) * t; conv_lhs => rw [h]
  rw [Φ.map_add, Φ.map_smul, smul_eq_mul]; ring
private lemma clm_prod_real_eq_smul_epigraphLinear {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : (E × ℝ) →L[ℝ] ℝ} {c : ℝ} (hc : c = -(Φ (0, 1))) (hc_pos : 0 < c) :
    c⁻¹ • Φ = epigraphLinear (c⁻¹ • Φ.comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
  ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
    have hdecomp := congrArg (· (v, t)) (clm_prod_real_decomp Φ)
    simp only [smul_apply, epigraphLinear_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] at hdecomp ⊢
    rw [hdecomp, show Φ (0, 1) = -c by linarith]; field_simp [hc_pos.ne']; ring
/-- **Epigraphical limiting normal-cone identification for `limitingSubdiff`**: when `f x = r` is
real, `ξ ∈ limitingSubdiff f x` iff `epigraphLinear ξ ∈ limitingNormalCone (epigraph f) (x, r)`. -/
theorem mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E} {r : ℝ} {ξ : E →L[ℝ] ℝ}
    (hr : f x = (r : EReal)) :
    ξ ∈ limitingSubdiff f x ↔ epigraphLinear ξ ∈ limitingNormalCone (epigraph f) (x, r) := by
  have htr : (f x).toReal = r := by rw [hr, EReal.toReal_coe]
  refine ⟨fun ⟨_, _, u, η, hmem, hu, hval, hη⟩ ↦ ⟨fun n ↦ (u n, (f (u n)).toReal),
      fun n ↦ epigraphLinear (η n),
      fun n ↦ (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
        (EReal.coe_toReal (hmem n).2.1 (hmem n).1).symm).1 (hmem n),
      hu.prodMk_nhds (htr ▸ hval), (continuous_epigraphLinear.tendsto ξ).comp hη⟩,
    fun ⟨p, Φ, hmem, hp, hΦ⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_neg_snd_of_tendsto_epigraphLinear hΦ).eventually (Ioi_mem_nhds zero_lt_one))
  let c : ℕ → ℝ := fun n ↦ -(Φ (n + N) (0, 1))
  have hc_pos (n : ℕ) : 0 < c n := hN (n + N) (Nat.le_add_left N n)
  have hfeq (n : ℕ) : f (p (n + N)).1 = ((p (n + N)).2 : EReal) :=
    eq_coe_of_mem_frechetNormalCone_epigraph_of_snd_neg (hmem (n + N)) (by linarith [hc_pos n])
  refine ⟨hr ▸ EReal.coe_ne_bot r, hr ▸ EReal.coe_ne_top r, fun n ↦ (p (n + N)).1,
    fun n ↦ (c n)⁻¹ • (Φ (n + N)).comp (ContinuousLinearMap.inl ℝ E ℝ), fun n ↦ by
      rw [mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone (hfeq n),
        ← clm_prod_real_eq_smul_epigraphLinear rfl (hc_pos n)]
      exact smul_mem_frechetNormalCone (inv_nonneg.2 (hc_pos n).le) (hmem (n + N)),
    ((continuous_fst.tendsto (x, r)).comp hp).comp (tendsto_add_atTop_nat N), by
      rw [htr]; exact (((continuous_snd.tendsto (x, r)).comp hp).comp
        (tendsto_add_atTop_nat N)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; rw [hfeq n, EReal.toReal_coe],
    tendsto_inv_snd_smul_inl hΦ N⟩
private def posPartSq (t : ℝ) : ℝ := (max 0 t) ^ 2
private lemma hasDerivAt_posPartSq (t : ℝ) : HasDerivAt posPartSq (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by simp [posPartSq, max_eq_left hs.le])
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [posPartSq, zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, mul_zero,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max 0 h))]
    have hm : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    rw [sq]; exact (mul_le_mul hm hm (le_max_left _ _) (abs_nonneg h)).trans
      (mul_le_mul_of_nonneg_right hh.le (abs_nonneg h))
  · simpa [max_eq_right ht.le] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
        simp [posPartSq, max_eq_right hs.le])
private lemma contDiff_one_posPartSq : ContDiff ℝ 1 posPartSq :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_posPartSq t).differentiableAt, by
    rw [show deriv posPartSq = fun t ↦ 2 * max 0 t from
      funext fun t ↦ (hasDerivAt_posPartSq t).deriv]
    exact continuous_const.mul (continuous_const.max continuous_id)⟩
private lemma horizontal_frechetNormalCone_drop_height {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {u : E} {α α₀ : ℝ} {ζ : E →L[ℝ] ℝ}
    (hf : f u = (α₀ : EReal)) (hα₀ : α₀ ≤ α)
    (hζ : ζ.comp (ContinuousLinearMap.fst ℝ E ℝ) ∈ frechetNormalCone (epigraph f) (u, α)) :
    ζ.comp (ContinuousLinearMap.fst ℝ E ℝ) ∈ frechetNormalCone (epigraph f) (u, α₀) := by
  rw [mem_frechetNormalCone_iff_exists_pos] at hζ ⊢
  refine ⟨by simp [hf], fun ε hε ↦ let ⟨δ, hδ, hball⟩ := hζ.2 ε hε; ⟨δ, hδ, fun p hp hnorm ↦ ?_⟩⟩
  have hnorm_le : ‖(p.1, max p.2 α) - (u, α)‖ ≤ ‖p - (u, α₀)‖ := by
    rw [Prod.norm_def, Prod.norm_def]; refine max_le_max_left _ ?_
    change ‖max p.2 α - α‖ ≤ ‖p.2 - α₀‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (le_max_right _ _))]
    rcases le_or_gt p.2 α with hle | hgt
    · rw [max_eq_right hle, sub_self]; exact abs_nonneg _
    · rw [max_eq_left hgt.le, abs_of_pos (by linarith)]; linarith
  exact (hball (p.1, max p.2 α) (hp.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)))
    (hnorm_le.trans_lt hnorm)).trans (mul_le_mul_of_nonneg_left hnorm_le hε.le)
private noncomputable def epiPertFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (rn : ℕ → ℝ) (u : H) (α₀ : ℝ) (ζ : H →L[ℝ] ℝ) (p : H × ℝ) : ℝ :=
  ζ (p.1 - u) - bumpRho rn ‖p.1 - u‖ - bumpRho rn (p.2 - α₀) - ‖p.1 - u‖ ^ 2 - posPartSq (p.2 - α₀)
private lemma epiPertFun_calculus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {rn : ℕ → ℝ} (hrn : ∀ n, 0 < rn n) (u : H) (α₀ : ℝ) (ζ : H →L[ℝ] ℝ) :
    ContDiff ℝ 1 (epiPertFun rn u α₀ ζ) ∧ epiPertFun rn u α₀ ζ (u, α₀) = 0 ∧
      fderiv ℝ (epiPertFun rn u α₀ ζ) (u, α₀) = ζ.comp (ContinuousLinearMap.fst ℝ H ℝ) ∧
      ∀ p : H × ℝ, fderiv ℝ (epiPertFun rn u α₀ ζ) p (0, 1) ≤ 0 := by
  obtain ⟨hρ_c1, _, hρ0, hρ_d_nn, hρ_d0, _, _, _⟩ := bumpRho_properties hrn
  obtain ⟨hG_c1, hG0⟩ := bumpRho_radial_contDiff hrn u
  have hg_c1 : ContDiff ℝ 1 (epiPertFun rn u α₀ ζ) :=
    ((((ζ.contDiff.comp (contDiff_fst.sub contDiff_const)).sub (hG_c1.comp contDiff_fst)).sub
      (hρ_c1.comp (contDiff_snd.sub contDiff_const))).sub
      ((contDiff_fst.sub contDiff_const).norm_sq ℝ)).sub
      (contDiff_one_posPartSq.comp (contDiff_snd.sub contDiff_const))
  refine ⟨hg_c1, by simp [epiPertFun, posPartSq, hρ0 0 le_rfl], ?_, fun p ↦ ?_⟩
  · have hfst0 {φ : H → ℝ} (hφ : HasFDerivAt φ (0 : H →L[ℝ] ℝ) u) :
        HasFDerivAt (fun p : H × ℝ ↦ φ p.1) (0 : (H × ℝ) →L[ℝ] ℝ) (u, α₀) := by
      have h := hφ.comp (u, α₀) (hasFDerivAt_fst (𝕜 := ℝ))
      change HasFDerivAt (fun p : H × ℝ ↦ φ p.1) _ (u, α₀) at h; simpa using h
    have hsnd0 {φ : ℝ → ℝ} (hφ : HasDerivAt φ 0 0) :
        HasFDerivAt (fun p : H × ℝ ↦ φ (p.2 - α₀)) (0 : (H × ℝ) →L[ℝ] ℝ) (u, α₀) := by
      have h := (show HasDerivAt φ 0 ((u, α₀).2 - α₀) by simpa using hφ).comp_hasFDerivAt
        (u, α₀) ((hasFDerivAt_snd (𝕜 := ℝ)).sub_const α₀)
      change HasFDerivAt (fun p : H × ℝ ↦ φ (p.2 - α₀)) _ (u, α₀) at h; simpa using h
    have h1 : HasFDerivAt (fun p : H × ℝ ↦ ζ (p.1 - u))
        (ζ.comp (ContinuousLinearMap.fst ℝ H ℝ)) (u, α₀) := by
      have h := (ζ.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const u)).comp (u, α₀)
        (hasFDerivAt_fst (𝕜 := ℝ))
      change HasFDerivAt (fun p : H × ℝ ↦ ζ (p.1 - u)) _ (u, α₀) at h
      convert h using 1; exact ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by simp
    have hsq : HasFDerivAt (fun w : H ↦ ‖w - u‖ ^ 2) (0 : H →L[ℝ] ℝ) u := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : H) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      simp only [add_sub_cancel_left, sub_self, norm_zero, zero_apply, sub_zero, Real.norm_eq_abs,
        zero_pow two_ne_zero, abs_of_nonneg (sq_nonneg ‖h‖)]
      rw [sq]; exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    have htot := (((h1.sub (hfst0 hG0)).sub (hsnd0 (by
        simpa [hρ_d0] using (hρ_c1.differentiable one_ne_zero 0).hasDerivAt))).sub
      (hfst0 hsq)).sub (hsnd0 (by simpa using hasDerivAt_posPartSq 0))
    change HasFDerivAt (epiPertFun rn u α₀ ζ) _ (u, α₀) at htot
    simpa only [sub_zero] using htot.fderiv
  · have hγ : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 + s)) ((0 : H), (1 : ℝ)) 0 := by
      convert (((ContinuousLinearMap.inr ℝ H ℝ).hasFDerivAt (x := (0 : ℝ))).hasDerivAt).const_add p
        using 1 <;> [ext s <;> simp; simp]
    have hline : HasDerivAt (fun s : ℝ ↦ epiPertFun rn u α₀ ζ (p.1, p.2 + s))
        (fderiv ℝ (epiPertFun rn u α₀ ζ) p (0, 1)) 0 := by
      have hf : HasFDerivAt (epiPertFun rn u α₀ ζ)
          (fderiv ℝ (epiPertFun rn u α₀ ζ) p) (p.1, p.2 + 0) := by
        simpa only [add_zero] using (hg_c1.differentiable one_ne_zero p).hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℝ) hγ
    have hlin : HasDerivAt (fun s : ℝ ↦ p.2 + s - α₀) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.2).sub_const α₀
    have htot := (((hasDerivAt_const (0 : ℝ) (ζ (p.1 - u) - bumpRho rn ‖p.1 - u‖)).sub
      ((show HasDerivAt (bumpRho rn) (deriv (bumpRho rn) (p.2 - α₀)) (p.2 + 0 - α₀) by
        simpa only [add_zero] using (hρ_c1.differentiable one_ne_zero (p.2 - α₀)).hasDerivAt).comp
          (0 : ℝ) hlin)).sub (hasDerivAt_const (0 : ℝ) (‖p.1 - u‖ ^ 2))).sub
      ((show HasDerivAt posPartSq (2 * max 0 (p.2 - α₀)) (p.2 + 0 - α₀) by
        simpa only [add_zero] using hasDerivAt_posPartSq (p.2 - α₀)).comp (0 : ℝ) hlin)
    change HasDerivAt (fun s : ℝ ↦ epiPertFun rn u α₀ ζ (p.1, p.2 + s)) _ 0 at htot
    rw [hline.unique (by simpa using htot)]
    linarith [hρ_d_nn (p.2 - α₀), le_max_left (0 : ℝ) (p.2 - α₀)]
private lemma epiPertFun_le_on_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {rn : ℕ → ℝ} {u : H} {α₀ R : ℝ} {ζ : H →L[ℝ] ℝ} (hrn_pos : ∀ n, 0 < rn n)
    (hrn : ∀ n, ∀ y ∈ epigraph f, ‖y - (u, α₀)‖ < rn n →
      (ζ.comp (ContinuousLinearMap.fst ℝ H ℝ)) (y - (u, α₀)) ≤ (1 / ((n : ℝ) + 2)) * ‖y - (u, α₀)‖)
    (hR_pos : 0 < R) (hR_lt : R < shrinkSeq rn 0) {p : H × ℝ}
    (hp : p ∈ epigraph f ∩ Metric.closedBall (u, α₀) R) :
    epiPertFun rn u α₀ ζ p ≤ -‖p.1 - u‖ ^ 2 - posPartSq (p.2 - α₀) := by
  obtain ⟨_, _, hρ0, _, _, hρ_nn, _, hρ_scale⟩ := bumpRho_properties hrn_pos
  have hdist : ‖p - (u, α₀)‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hp.2
  let s : ℝ := max ‖p.1 - u‖ (max 0 (p.2 - α₀))
  have hζ_le : ζ (p.1 - u) ≤ bumpRho rn ‖p.1 - u‖ + bumpRho rn (p.2 - α₀) := by
    rcases eq_or_lt_of_le (le_trans (norm_nonneg _) (le_max_left _ _) : 0 ≤ s) with hs0 | hs_pos
    · rw [norm_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hs0.symm.le) (norm_nonneg _)),
        map_zero]; exact add_nonneg (hρ_nn _) (hρ_nn _)
    · obtain ⟨n, hsr, hρs⟩ := hρ_scale s hs_pos ((max_le ((norm_fst_le _).trans hdist) (max_le
        hR_pos.le ((le_abs_self _).trans (by
          simpa [Real.norm_eq_abs] using (norm_snd_le _).trans hdist)))).trans_lt hR_lt)
      have hp'_norm : ‖(p.1, max p.2 α₀) - (u, α₀)‖ = s := by
        rw [Prod.norm_def]; congr 1; change ‖max p.2 α₀ - α₀‖ = max 0 (p.2 - α₀)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (le_max_right _ _))]
        rcases le_or_gt p.2 α₀ with hle | hgt
        · rw [max_eq_right hle, sub_self, max_eq_left (sub_nonpos.2 hle)]
        · rw [max_eq_left hgt.le, max_eq_right (sub_nonneg.2 hgt.le)]
      have hζs := hrn n (p.1, max p.2 α₀) (hp.1.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)))
        (hp'_norm.symm ▸ hsr)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        Prod.fst_sub, hp'_norm] at hζs; refine (hζs.trans hρs).trans ?_
      rcases le_total ‖p.1 - u‖ (max 0 (p.2 - α₀)) with hle | hle
      · rw [show s = max 0 (p.2 - α₀) from max_eq_right hle]
        rcases le_or_gt (p.2 - α₀) 0 with hneg | hpos
        · rw [max_eq_left hneg, hρ0 0 le_rfl]; exact add_nonneg (hρ_nn _) (hρ_nn _)
        · rw [max_eq_right hpos.le]; linarith [hρ_nn ‖p.1 - u‖]
      · rw [show s = ‖p.1 - u‖ from max_eq_left hle]; linarith [hρ_nn (p.2 - α₀)]
  dsimp [epiPertFun]; linarith
private lemma exists_frechetSubdiff_approx_of_horizontal_frechetNormalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → EReal} {x u : H} {r α₀ ε₀ η : ℝ} {ζ : H →L[ℝ] ℝ} (hε₀ : 0 < ε₀) (hη : 0 < η)
    (hcl : IsClosed (epigraph f ∩ (Metric.closedBall x ε₀ ×ˢ Metric.closedBall r ε₀)))
    (hu_in : ‖u - x‖ < ε₀ / 2) (hα_in : |α₀ - r| < ε₀ / 2) (hfu : f u = (α₀ : EReal))
    (hζ : ζ.comp (ContinuousLinearMap.fst ℝ H ℝ) ∈ frechetNormalCone (epigraph f) (u, α₀)) :
    ∃ (v : H) (ηs : H →L[ℝ] ℝ) (t : ℝ), 0 < t ∧ t < η ∧
      ηs ∈ frechetSubdiff f v ∧ ‖v - u‖ < η ∧ |(f v).toReal - α₀| < η ∧ ‖t • ηs - ζ‖ < η := by
  rw [mem_frechetNormalCone_iff_exists_pos] at hζ
  choose rn hrn_pos hrn using fun n : ℕ ↦ hζ.2 (1 / ((n : ℝ) + 2)) (by positivity)
  obtain ⟨hg_c1, hg_at_u, hg_fderiv_u, hg_snd_nonpos⟩ := epiPertFun_calculus hrn_pos u α₀ ζ
  let g := epiPertFun rn u α₀ ζ; let R : ℝ := min (min (η / 2) (ε₀ / 4)) (shrinkSeq rn 0 / 2)
  have hR_pos : 0 < R :=
    lt_min (lt_min (half_pos hη) (by positivity)) (half_pos (shrinkSeq_pos hrn_pos 0))
  have hR_lt_δ₀ : R < shrinkSeq rn 0 :=
    (min_le_right _ _).trans_lt (half_lt_self (shrinkSeq_pos hrn_pos 0))
  let B : Set (H × ℝ) := epigraph f ∩ Metric.closedBall (u, α₀) R
  have hB_cpt : IsCompact B := by
    have hR4 : R ≤ ε₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hdux : dist u x < ε₀ / 2 := by simpa [dist_eq_norm] using hu_in
    have hdαr : dist α₀ r < ε₀ / 2 := by simpa [Real.dist_eq] using hα_in
    have hsub : Metric.closedBall (u, α₀) R ⊆ Metric.closedBall x ε₀ ×ˢ Metric.closedBall r ε₀ :=
      fun p hp ↦ by
        rw [Metric.mem_closedBall, Prod.dist_eq] at hp
        refine ⟨Metric.mem_closedBall.2 ?_, Metric.mem_closedBall.2 ?_⟩
        · linarith [dist_triangle p.1 u x, (le_max_left _ _).trans hp]
        · linarith [dist_triangle p.2 α₀ r, (le_max_right _ _).trans hp]
    rw [show B = (epigraph f ∩ (Metric.closedBall x ε₀ ×ˢ Metric.closedBall r ε₀)) ∩
        Metric.closedBall (u, α₀) R from
      Set.ext fun p ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact (isCompact_closedBall (u, α₀) R).of_isClosed_subset
      (hcl.inter Metric.isClosed_closedBall) inter_subset_right
  have huB : (u, α₀) ∈ B := ⟨by simp [hfu], Metric.mem_closedBall_self hR_pos.le⟩
  let γ : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)
  let Gm : ℕ → H × ℝ → ℝ := fun m p ↦ g p - γ m * (p.2 - α₀)
  have hmax (m : ℕ) : ∃ p ∈ B, IsMaxOn (Gm m) B p :=
    hB_cpt.exists_isMaxOn ⟨(u, α₀), huB⟩ (hg_c1.continuous.sub
      (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn
  choose pm hpmB hpm_max using hmax
  obtain ⟨pstar, hpstarB, φ, hφ, hplim⟩ := hB_cpt.tendsto_subseq hpmB
  have hpstar_eq : pstar = (u, α₀) := by
    have h2 : Tendsto (fun k ↦ γ (φ k) * ((pm (φ k)).2 - α₀)) atTop (𝓝 (0 * (pstar.2 - α₀))) :=
      (tendsto_inv_nat.comp hφ.tendsto_atTop).mul
        (((continuous_snd.sub (continuous_const (y := α₀))).tendsto pstar).comp hplim)
    rw [zero_mul] at h2
    have hGlim : Tendsto (fun k ↦ Gm (φ k) (pm (φ k))) atTop (𝓝 (g pstar)) := by
      have hsub := ((hg_c1.continuous.tendsto pstar).comp hplim).sub h2; rwa [sub_zero] at hsub
    have hg_nn : 0 ≤ g pstar := ge_of_tendsto' hGlim fun k ↦
      (show Gm (φ k) (u, α₀) = 0 by simp [Gm, g, hg_at_u]) ▸ hpm_max (φ k) huB
    have hle := epiPertFun_le_on_ball hrn_pos hrn hR_pos hR_lt_δ₀ hpstarB
    have hps_eq : posPartSq (pstar.2 - α₀) = (max 0 (pstar.2 - α₀)) ^ 2 := rfl
    have hfst : pstar.1 = u := sub_eq_zero.1 (norm_eq_zero.1 (by
      nlinarith [sq_nonneg ‖pstar.1 - u‖, sq_nonneg (max 0 (pstar.2 - α₀))]))
    have hsnd_le : pstar.2 ≤ α₀ := by
      have : max 0 (pstar.2 - α₀) = 0 := by
        nlinarith [sq_nonneg ‖pstar.1 - u‖, sq_nonneg (max 0 (pstar.2 - α₀))]
      linarith [le_max_right (0 : ℝ) (pstar.2 - α₀)]
    have hepi : f pstar.1 ≤ (pstar.2 : EReal) := hpstarB.1
    rw [hfst, hfu, EReal.coe_le_coe_iff] at hepi; exact Prod.ext hfst (le_antisymm hsnd_le hepi)
  rw [hpstar_eq] at hplim
  have hfd_lim : Tendsto (fun k ↦ fderiv ℝ g (pm (φ k)) - γ (φ k) • ContinuousLinearMap.snd ℝ H ℝ)
      atTop (𝓝 (ζ.comp (ContinuousLinearMap.fst ℝ H ℝ))) := by
    have h1 := ((hg_c1.continuous_fderiv one_ne_zero).tendsto (u, α₀)).comp hplim
    rw [hg_fderiv_u] at h1
    have h2 : Tendsto (fun k ↦ γ (φ k) • ContinuousLinearMap.snd ℝ H ℝ) atTop (𝓝 0) := by
      have := (tendsto_inv_nat.comp hφ.tendsto_atTop).smul_const (ContinuousLinearMap.snd ℝ H ℝ)
      rwa [zero_smul] at this
    have hsub := h1.sub h2; rwa [sub_zero] at hsub
  obtain ⟨k, hk1, hk2⟩ := ((hplim.eventually (Metric.ball_mem_nhds (u, α₀) (lt_min hR_pos hη))).and
    (hfd_lim.eventually (Metric.ball_mem_nhds _ hη))).exists
  let p := pm (φ k)
  let Φ : (H × ℝ) →L[ℝ] ℝ := fderiv ℝ g p - γ (φ k) • ContinuousLinearMap.snd ℝ H ℝ
  have hGm_fd : HasFDerivAt (Gm (φ k)) Φ p := (hg_c1.differentiable one_ne_zero p).hasFDerivAt.sub
    (((hasFDerivAt_snd (𝕜 := ℝ) (E := H) (F := ℝ) (p := p)).sub_const α₀).const_mul (γ (φ k)))
  have hΦ_norm : Φ ∈ frechetNormalCone (epigraph f) p := by
    simpa using neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hpmB (φ k)).1 (by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (min_le_left _ _) hk1)), self_mem_nhdsWithin] with q hqB hqE
      exact neg_le_neg (hpm_max (φ k) ⟨hqE, Metric.ball_subset_closedBall hqB⟩)) hGm_fd.neg
  have hΦ_snd_neg : Φ (0, 1) < 0 := by
    rw [show Φ (0, 1) = fderiv ℝ g p (0, 1) - γ (φ k) by simp [Φ]]
    linarith [hg_snd_nonpos p, inv_nat_pos (φ k)]
  let t : ℝ := -(Φ (0, 1)); have ht_pos : 0 < t := neg_pos.2 hΦ_snd_neg
  have hΦ_dist : ‖Φ - ζ.comp (ContinuousLinearMap.fst ℝ H ℝ)‖ < η := by
    simpa [dist_eq_norm] using Metric.mem_ball.1 hk2
  have hfp : f p.1 = (p.2 : EReal) :=
    eq_coe_of_mem_frechetNormalCone_epigraph_of_snd_neg hΦ_norm hΦ_snd_neg
  let ηs : H →L[ℝ] ℝ := t⁻¹ • Φ.comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hp_in_η : ‖p - (u, α₀)‖ < η := by
    simpa [dist_eq_norm] using (Metric.mem_ball.1 hk1).trans_le (min_le_right _ _)
  refine ⟨p.1, ηs, t, ht_pos, ?_, ?_, (norm_fst_le _).trans_lt hp_in_η, by
    rw [hfp, EReal.toReal_coe]; simpa [Real.norm_eq_abs] using (norm_snd_le _).trans_lt hp_in_η, ?_⟩
  · have h1 := (Φ - ζ.comp (ContinuousLinearMap.fst ℝ H ℝ)).le_opNorm ((0 : H), (1 : ℝ))
    rw [show (Φ - ζ.comp (ContinuousLinearMap.fst ℝ H ℝ)) (0, 1) = -t by simp [t],
      Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, Prod.norm_def,
      norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at h1
    exact h1.trans_lt hΦ_dist
  · rw [mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfp,
      ← clm_prod_real_eq_smul_epigraphLinear rfl ht_pos]
    exact smul_mem_frechetNormalCone (inv_nonneg.2 ht_pos.le) hΦ_norm
  · rw [show t • ηs - ζ =
        (Φ - ζ.comp (ContinuousLinearMap.fst ℝ H ℝ)).comp (ContinuousLinearMap.inl ℝ H ℝ) by
      ext v; simp [ηs, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne']]
    exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa [Prod.norm_def] using
        (Φ - ζ.comp (ContinuousLinearMap.fst ℝ H ℝ)).le_opNorm (v, 0)).trans_lt hΦ_dist
/-- **Epigraphical limiting normal-cone identification for `horizonSubdiff`** (Rockafellar–Wets
Thm. 8.9): on a finite-dimensional real inner product space `H`, under
`IsLocallyLowerSemicontinuousAt f x`,
`ξ.comp (.fst ℝ H ℝ) ∈ limitingNormalCone (epigraph f) (x, (f x).toReal) ↔ ξ ∈ horizonSubdiff f x`.
-/
theorem mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H} {ξ : H →L[ℝ] ℝ}
    (hf : IsLocallyLowerSemicontinuousAt f x) :
    ξ.comp (ContinuousLinearMap.fst ℝ H ℝ) ∈ limitingNormalCone (epigraph f) (x, (f x).toReal) ↔
      ξ ∈ horizonSubdiff f x := by
  have hbot := hf.ne_bot; have htop := hf.ne_top; set r : ℝ := (f x).toReal
  have hlt_sub {δ : ℝ} (hδ : 0 < δ) : ((r - δ : ℝ) : EReal) < f x := by
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]; linarith
  refine ⟨fun ⟨p, Φ, hmem, hp, hΦ⟩ ↦ ?_, fun ⟨_, _, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩ ↦ ?_⟩
  · obtain ⟨_, _, ε₀, hε₀, hcl⟩ := isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
    have hlsc := hf.lowerSemicontinuousAt
    have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto (x, r)).comp hp
    have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 r) := (continuous_snd.tendsto (x, r)).comp hp
    have hfin_ev : ∀ᶠ n in atTop, f (p n).1 ≠ ⊥ ∧ f (p n).1 ≠ ⊤ := by
      filter_upwards [hp1.eventually (hlsc _ (hlt_sub zero_lt_one))] with n hn
      exact ⟨fun h ↦ by simp [h] at hn, fun h ↦ EReal.coe_ne_top _
        (top_le_iff.1 (h ▸ (show f (p n).1 ≤ ((p n).2 : EReal) from (hmem n).1)))⟩
    have hfval : Tendsto (fun n ↦ (f (p n).1).toReal) atTop (𝓝 r) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hfin_ev.and ((hp1.eventually (hlsc _ (hlt_sub hδ))).and
        (hp2.eventually (Iio_mem_nhds (show r < r + δ by linarith)))))
      refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨⟨hbn, htn⟩, hln, hhn⟩ := hN n hn
      have hfn : f (p n).1 = ((f (p n).1).toReal : EReal) := (EReal.coe_toReal htn hbn).symm
      rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [EReal.coe_lt_coe_iff.1 (hfn ▸ hln),
          EReal.coe_le_coe_iff.1 (hfn ▸ (show f (p n).1 ≤ ((p n).2 : EReal) from (hmem n).1))]
    have hξk_lim : Tendsto (fun n ↦ (Φ n).comp (ContinuousLinearMap.inl ℝ H ℝ)) atTop (𝓝 ξ) := by
      have h1 := (continuous_comp_inl.tendsto (ξ.comp (ContinuousLinearMap.fst ℝ H ℝ))).comp hΦ
      rwa [show (ξ.comp (ContinuousLinearMap.fst ℝ H ℝ)).comp
        (ContinuousLinearMap.inl ℝ H ℝ) = ξ by ext v; simp] at h1
    have hck_lim : Tendsto (fun n ↦ -(Φ n (0, 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa using (((ContinuousLinearMap.apply ℝ ℝ ((0 : H), (1 : ℝ))).continuous.tendsto
        (ξ.comp (ContinuousLinearMap.fst ℝ H ℝ))).comp hΦ).neg
    choose v ηs t ht_pos ht_lt hmem' hv hfv htηs using fun k : ℕ ↦
      show ∃ (v : H) (ηs : H →L[ℝ] ℝ) (t : ℝ), 0 < t ∧ t < (1 : ℝ) / (k + 1) ∧
        ηs ∈ frechetSubdiff f v ∧ dist v x < (1 : ℝ) / (k + 1) ∧
        dist (f v).toReal r < (1 : ℝ) / (k + 1) ∧ dist (t • ηs) ξ < (1 : ℝ) / (k + 1) by
      let δk : ℝ := min ((1 : ℝ) / (2 * ((k : ℝ) + 1))) (ε₀ / 2)
      have hδk : 0 < δk := lt_min (by positivity) (half_pos hε₀)
      obtain ⟨n, ⟨⟨hbn, htn⟩, hpn1⟩, hfv_n, hξn, hcn⟩ :=
        ((hfin_ev.and (hp1.eventually (Metric.ball_mem_nhds x hδk))).and
          ((hfval.eventually (Metric.ball_mem_nhds r hδk)).and
            ((hξk_lim.eventually (Metric.ball_mem_nhds ξ hδk)).and
              (hck_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hδk))))).exists
      have hδk2 : δk + δk ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
        linarith [min_le_left ((1 : ℝ) / (2 * ((k : ℝ) + 1))) (ε₀ / 2),
          show (1 : ℝ) / (2 * ((k : ℝ) + 1)) + (1 : ℝ) / (2 * ((k : ℝ) + 1)) =
            (1 : ℝ) / ((k : ℝ) + 1) by field_simp; ring]
      rcases eq_or_lt_of_le (neg_nonneg.2 (snd_nonpos_of_mem_frechetNormalCone_epigraph (hmem n)))
        with hc0 | hc_pos
      · have hΦeq : Φ n = ((Φ n).comp (ContinuousLinearMap.inl ℝ H ℝ)).comp
            (ContinuousLinearMap.fst ℝ H ℝ) := by
          conv_lhs => rw [clm_prod_real_decomp (Φ n), show Φ n (0, 1) = 0 by linarith,
            zero_smul, add_zero]
        have hfn : f (p n).1 = ((f (p n).1).toReal : EReal) := (EReal.coe_toReal htn hbn).symm
        obtain ⟨v, ηs, t, ht_pos, ht_lt, hηs, hvu, hfv_u, htηs⟩ :=
          exists_frechetSubdiff_approx_of_horizontal_frechetNormalCone hε₀ hδk hcl
            ((show ‖(p n).1 - x‖ < δk by simpa [dist_eq_norm] using Metric.mem_ball.1 hpn1).trans_le
              (min_le_right _ _))
            ((show |(f (p n).1).toReal - r| < δk by
              simpa [Real.dist_eq] using Metric.mem_ball.1 hfv_n).trans_le (min_le_right _ _))
            hfn (horizontal_frechetNormalCone_drop_height hfn
              (EReal.coe_le_coe_iff.1 (hfn ▸ (hmem n).1)) (hΦeq ▸ hmem n))
        have hvu' : dist v (p n).1 < δk := by simpa [dist_eq_norm] using hvu
        have hfv' : dist (f v).toReal (f (p n).1).toReal < δk := by
          simpa [Real.dist_eq] using hfv_u
        have htηs' : dist (t • ηs) ((Φ n).comp (ContinuousLinearMap.inl ℝ H ℝ)) < δk := by
          simpa [dist_eq_norm] using htηs
        refine ⟨v, ηs, t, ht_pos, ht_lt.trans_le (by linarith), hηs, ?_, ?_, ?_⟩
        · exact (dist_triangle v (p n).1 x).trans_lt (by linarith [Metric.mem_ball.1 hpn1])
        · exact (dist_triangle _ (f (p n).1).toReal r).trans_lt
            (by linarith [Metric.mem_ball.1 hfv_n])
        · exact (dist_triangle (t • ηs) _ ξ).trans_lt (by linarith [Metric.mem_ball.1 hξn])
      · let t : ℝ := -(Φ n (0, 1))
        have hfn : f (p n).1 = ((p n).2 : EReal) :=
          eq_coe_of_mem_frechetNormalCone_epigraph_of_snd_neg (hmem n) (by linarith)
        let ηs : H →L[ℝ] ℝ := t⁻¹ • (Φ n).comp (ContinuousLinearMap.inl ℝ H ℝ)
        have htηs : t • ηs = (Φ n).comp (ContinuousLinearMap.inl ℝ H ℝ) := by
          dsimp only [ηs]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
        exact ⟨(p n).1, ηs, t, hc_pos, by
            have h := Metric.mem_ball.1 hcn
            rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos] at h; linarith, by
            rw [mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfn,
              ← clm_prod_real_eq_smul_epigraphLinear rfl hc_pos]
            exact smul_mem_frechetNormalCone (inv_nonneg.2 hc_pos.le) (hmem n),
          (Metric.mem_ball.1 hpn1).trans_le (by linarith),
          (Metric.mem_ball.1 hfv_n).trans_le (by linarith),
          htηs ▸ (Metric.mem_ball.1 hξn).trans_le (by linarith)⟩
    exact ⟨hbot, htop, v, ηs, t, ht_pos,
      squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) tendsto_inv_nat, hmem',
      tendsto_of_dist_lt_one_div hv tendsto_const_nhds,
      tendsto_of_dist_lt_one_div hfv tendsto_const_nhds,
      tendsto_of_dist_lt_one_div htηs tendsto_const_nhds⟩
  · refine ⟨fun n ↦ (u n, (f (u n)).toReal), fun n ↦ t n • epigraphLinear (η n), fun n ↦
      smul_mem_frechetNormalCone (ht_pos n).le
        ((mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
          (EReal.coe_toReal (hmem n).2.1 (hmem n).1).symm).1 (hmem n)), hu.prodMk_nhds hval, ?_⟩
    have hsub := ((continuous_comp_fst.tendsto ξ).comp htη).sub (by
      simpa [zero_smul] using ht0.smul_const (ContinuousLinearMap.snd ℝ H ℝ))
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ by
      simp [epigraphLinear_apply, mul_sub]
private lemma erealClarkeSubdiff_subset_closure_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) : erealClarkeSubdiff f x ⊆
      closure (convexHull ℝ (limitingSubdiff f x) + convexHull ℝ (horizonSubdiff f x)) := by
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hf.ne_top hf.ne_bot).symm
  let P := limitingSubdiff f x; let H₀ := horizonSubdiff f x; intro ξ hξ
  obtain ⟨Ψ, hΨN, hΨlim⟩ := mem_closure_iff_seq_limit.1 hξ.2.2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((tendsto_neg_snd_of_tendsto_epigraphLinear hΨlim).eventually (Ioi_mem_nhds zero_lt_one))
  refine mem_closure_of_tendsto (tendsto_inv_snd_smul_inl hΨlim K₀)
    (Eventually.of_forall fun k ↦ ?_)
  classical
  let Ψk := Ψ (k + K₀); let Ck : ℝ := -(Ψk (0, 1))
  have hCk : 0 < Ck := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  obtain ⟨ι, _, w, z, hw_nn, _, hzN, hΨk_eq⟩ := mem_convexHull_iff_exists_fintype.1 (hΨN (k + K₀))
  let s₁ : Finset ι := Finset.univ.filter fun i ↦ z i (0, 1) < 0
  let s₂ : Finset ι := Finset.univ.filter fun i ↦ ¬ z i (0, 1) < 0
  have hz_np (i : ι) : z i (0, 1) ≤ 0 := snd_nonpos_of_mem_limitingNormalCone_epigraph (hzN i)
  have hz0 {i : ι} (hi : i ∈ s₂) : z i (0, 1) = 0 :=
    le_antisymm (hz_np i) (not_lt.1 (Finset.mem_filter.1 hi).2)
  have hCk_eq : Ck = ∑ i ∈ s₁, w i * -(z i (0, 1)) := by
    rw [show Ck = ∑ i : ι, w i * -(z i (0, 1)) by
        rw [show Ck = -(Ψk (0, 1)) from rfl, show Ψk (0, 1) = ∑ i : ι, w i * z i (0, 1) by
          dsimp only [Ψk]; rw [← hΨk_eq]; simp [sum_apply], ← Finset.sum_neg_distrib]
        simp [mul_neg],
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ z i (0, 1) < 0),
      show ∑ i ∈ s₂, w i * -(z i (0, 1)) = 0 from Finset.sum_eq_zero fun i hi ↦ by simp [hz0 hi],
      add_zero]
  have hs₁_ne : s₁.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, Finset.sum_empty] at hCk_eq
    linarith
  have hzP {i : ι} (hi : i ∈ s₁) :
      (-(z i (0, 1)))⁻¹ • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ) ∈ P := by
    have hc : 0 < -(z i (0, 1)) := neg_pos.2 (Finset.mem_filter.1 hi).2
    rw [mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hfx,
      ← clm_prod_real_eq_smul_epigraphLinear rfl hc]
    exact smul_mem_limitingNormalCone (inv_nonneg.2 hc.le) (hzN i)
  let p : H →L[ℝ] ℝ := ∑ i ∈ s₁, (w i / Ck) • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hp_mem : p ∈ convexHull ℝ P := by
    have hp_sum : ∑ i ∈ s₁, w i * -(z i (0, 1)) / Ck = 1 := by
      rw [← Finset.sum_div, ← hCk_eq, div_self hCk.ne']
    rw [show p = s₁.centerMass (fun i ↦ w i * -(z i (0, 1)) / Ck)
        (fun i ↦ (-(z i (0, 1)))⁻¹ • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ)) by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hp_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [smul_smul]; congr 1; field_simp [(Finset.mem_filter.1 hi).2.ne, hCk.ne']]
    exact (convex_convexHull ℝ P).centerMass_mem
      (fun i _ ↦ div_nonneg (mul_nonneg (hw_nn i) (neg_nonneg.2 (hz_np i))) hCk.le)
      (hp_sum.symm ▸ zero_lt_one) fun i hi ↦ subset_convexHull ℝ P (hzP hi)
  let h_vec : H →L[ℝ] ℝ := ∑ i ∈ s₂, (w i / Ck) • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hh_mem : h_vec ∈ convexHull ℝ H₀ := by
    let W : ℝ := ∑ i ∈ s₂, w i / Ck
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ div_nonneg (hw_nn i) hCk.le : 0 ≤ W)
      with hW0 | hW_pos
    · have h0 : h_vec = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ div_nonneg (hw_nn j) hCk.le).1
          hW0.symm i hi, zero_smul]
      obtain ⟨i₀, hi₀⟩ := hs₁_ne
      exact h0 ▸ subset_convexHull ℝ H₀
        (zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff ⟨_, hzP hi₀⟩)
    · have hW_sum : ∑ i ∈ s₂, (w i / Ck) / W = 1 := by rw [← Finset.sum_div, div_self hW_pos.ne']
      rw [show h_vec = s₂.centerMass (fun i ↦ (w i / Ck) / W)
          (fun i ↦ W • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ)) by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hW_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, div_mul_cancel₀ _ hW_pos.ne']]
      refine (convex_convexHull ℝ H₀).centerMass_mem
        (fun i _ ↦ div_nonneg (div_nonneg (hw_nn i) hCk.le) hW_pos.le) (hW_sum.symm ▸ zero_lt_one)
        fun i hi ↦ subset_convexHull ℝ H₀ (smul_mem_horizonSubdiff hW_pos ?_)
      rw [← mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf,
        show ((z i).comp (ContinuousLinearMap.inl ℝ H ℝ)).comp (ContinuousLinearMap.fst ℝ H ℝ) =
          z i by conv_rhs => rw [clm_prod_real_decomp (z i), hz0 hi, zero_smul, add_zero]]
      exact hzN i
  have hdecomp : Ck⁻¹ • Ψk.comp (ContinuousLinearMap.inl ℝ H ℝ) = p + h_vec := by
    rw [show Ψk.comp (ContinuousLinearMap.inl ℝ H ℝ) =
        ∑ i : ι, w i • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ) by
      ext v; dsimp only [Ψk]; rw [← hΨk_eq]; simp [sum_apply], Finset.smul_sum, show ∑ i : ι,
        Ck⁻¹ • (w i • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ)) =
        ∑ i : ι, (w i / Ck) • (z i).comp (ContinuousLinearMap.inl ℝ H ℝ) from
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, inv_mul_eq_div]]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ z i (0, 1) < 0) _).symm
  exact hdecomp.symm ▸ Set.add_mem_add hp_mem hh_mem
private lemma closure_add_subset_erealClarkeSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) :
    closure (convexHull ℝ (limitingSubdiff f x) + convexHull ℝ (horizonSubdiff f x)) ⊆
      erealClarkeSubdiff f x := by
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hf.ne_top hf.ne_bot).symm
  let N := limitingNormalCone (epigraph f) (x, (f x).toReal)
  refine closure_minimal ?_ (isClosed_erealClarkeSubdiff f x)
  rintro ξ ⟨p, hp, h, hh, rfl⟩; refine ⟨hf.ne_bot, hf.ne_top, subset_closure ?_⟩
  have hsmulN {a : ℝ} {Φ : (H × ℝ) →L[ℝ] ℝ} (ha : 0 < a) (hΦ : Φ ∈ convexHull ℝ N) :
      a • Φ ∈ convexHull ℝ N := by
    let L : ((H × ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ((H × ℝ) →L[ℝ] ℝ) := a • LinearMap.id
    have hmem : a • Φ ∈ L '' convexHull ℝ N := ⟨Φ, hΦ, rfl⟩; rw [L.image_convexHull N] at hmem
    exact convexHull_mono (by rintro _ ⟨_, hΦ₀, rfl⟩; exact smul_mem_limitingNormalCone ha.le hΦ₀)
      hmem
  have hpN : epigraphLinear p ∈ convexHull ℝ N := by
    obtain ⟨ι, _, w, z, hw_nn, hw_sum, hzP, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hp
    rw [show epigraphLinear (∑ i : ι, w i • z i) =
        Finset.univ.centerMass w (fun i ↦ epigraphLinear (z i)) by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      exact ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ by
        simp only [epigraphLinear_apply, sum_apply, smul_apply, smul_eq_mul]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]]
    exact (convex_convexHull ℝ N).centerMass_mem (fun i _ ↦ hw_nn i) (hw_sum.symm ▸ zero_lt_one)
      fun i _ ↦ subset_convexHull ℝ N
        ((mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hfx).1 (hzP i))
  have hhN : h.comp (ContinuousLinearMap.fst ℝ H ℝ) ∈ convexHull ℝ N := by
    let L : (H →L[ℝ] ℝ) →ₗ[ℝ] ((H × ℝ) →L[ℝ] ℝ) :=
      { toFun := fun g ↦ g.comp (ContinuousLinearMap.fst ℝ H ℝ)
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    have hmem : L h ∈ L '' convexHull ℝ (horizonSubdiff f x) := ⟨h, hh, rfl⟩
    rw [L.image_convexHull] at hmem
    exact convexHull_mono (by
      rintro _ ⟨g, hg, rfl⟩; exact (mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf).2 hg)
      hmem
  rw [show epigraphLinear (p + h) = (1 / 2 : ℝ) • ((2 : ℝ) • epigraphLinear p) +
      (1 / 2 : ℝ) • ((2 : ℝ) • h.comp (ContinuousLinearMap.fst ℝ H ℝ)) from
    ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ by
      simp only [epigraphLinear_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul]; ring]
  exact (convex_convexHull ℝ N) (hsmulN two_pos hpN) (hsmulN two_pos hhN)
    (by norm_num) (by norm_num) (by norm_num)
/-- **Lewis–Sendov Lemma 4.1 / Rockafellar–Wets Thm. 8.49 (dual form)**: on a finite-dimensional
real inner product space `H`, if `f : H → EReal` is locally lower semicontinuous at `x`, then
`erealClarkeSubdiff f x` equals the closure of
`convexHull ℝ (limitingSubdiff f x) + convexHull ℝ (horizonSubdiff f x)`. -/
theorem erealClarkeSubdiff_eq_closure_convexHull_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) :
    erealClarkeSubdiff f x =
      closure (convexHull ℝ (limitingSubdiff f x) + convexHull ℝ (horizonSubdiff f x)) :=
  Subset.antisymm (erealClarkeSubdiff_subset_closure_add hf)
    (closure_add_subset_erealClarkeSubdiff hf)
/-- **Lewis–Sendov Lemma 4.1 / Rockafellar–Wets Thm. 8.49 (Hilbert primal form)**. -/
theorem innerErealClarkeSubdiff_eq_closure_convexHull_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) : innerErealClarkeSubdiff f x =
      closure (convexHull ℝ (innerLimitingSubdiff f x) +
        convexHull ℝ (innerHorizonSubdiff f x)) := by
  let Φ := InnerProductSpace.toDual ℝ H
  have hpre_add (A B : Set (H →L[ℝ] ℝ)) : Φ ⁻¹' (A + B) = Φ ⁻¹' A + Φ ⁻¹' B := by
    ext g; refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨Φ.symm a, by simpa using ha, Φ.symm b,
      by simpa using hb, Φ.injective (by simp [hab])⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨Φ a, ha, Φ b, hb, h ▸ (map_add Φ a b).symm⟩⟩
  change {g : H | innerSL ℝ g ∈ erealClarkeSubdiff f x} = _
  rw [toDual_preimage_eq, erealClarkeSubdiff_eq_closure_convexHull_add hf,
    show innerLimitingSubdiff f x = Φ ⁻¹' limitingSubdiff f x from toDual_preimage_eq _,
    show innerHorizonSubdiff f x = Φ ⁻¹' horizonSubdiff f x from toDual_preimage_eq _,
    show Φ ⁻¹' closure _ = Φ.toHomeomorph ⁻¹' closure _ from rfl, Φ.toHomeomorph.preimage_closure]
  change closure (Φ ⁻¹' _) = _
  rw [hpre_add, toDual_preimage_convexHull, toDual_preimage_convexHull]
end EpigraphNormalCones
/-! ### Agreement with the Lipschitz Clarke Subdifferential (Rockafellar–Wets Thm. 9.61) -/
section LocallyLipschitzAgreement
/-- **Rockafellar–Wets Thm. 9.61 (dual form)**: for a locally Lipschitz `f : E → ℝ` on a
finite-dimensional real normed space `E`, `clarkeSubdiff f x` equals the convex hull of
`limitingSubdiff (fun z ↦ (f z : EReal)) x`. -/
theorem clarkeSubdiff_eq_convexHull_limitingSubdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    clarkeSubdiff f x = convexHull ℝ (limitingSubdiff (fun z ↦ (f z : EReal)) x) := by
  have hB : bouligandJacobian f x ⊆ limitingSubdiff (fun z ↦ (f z : EReal)) x :=
    fun _ ⟨u, hu, hdiff, hfd⟩ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u,
      fun n ↦ fderiv ℝ f (u n), fun n ↦ hasFDerivAt_mem_frechetSubdiff_coe (hdiff n).hasFDerivAt,
      hu, by simpa only [EReal.toReal_coe, Function.comp_def] using hf.continuousAt.tendsto.comp hu,
      hfd⟩
  have hL : limitingSubdiff (fun z ↦ (f z : EReal)) x ⊆ clarkeSubdiff f x :=
    fun _ ⟨_, _, _, _, hmem, hu, _, hη⟩ ↦ mem_clarkeSubdiff_of_tendsto hf hu
      (fun n ↦ frechetSubdiff_coe_subset_clarkeSubdiff f _ (hmem n)) hη
  refine Subset.antisymm ?_ (convexHull_min hL (convex_clarkeSubdiff f x))
  rw [← clarkeJacobian_eq_clarkeSubdiff hf, clarkeJacobian_def]; exact convexHull_mono hB
/-- **Rockafellar–Wets Thm. 9.61 (Hilbert primal form)**. -/
theorem clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    clarkeGradSubdiff f x = convexHull ℝ (innerLimitingSubdiff (fun z ↦ (f z : EReal)) x) := by
  change {g : H | innerSL ℝ g ∈ clarkeSubdiff f x} = _
  rw [toDual_preimage_eq, clarkeSubdiff_eq_convexHull_limitingSubdiff hf,
    show innerLimitingSubdiff (fun z ↦ (f z : EReal)) x =
      (InnerProductSpace.toDual ℝ H) ⁻¹' limitingSubdiff (fun z ↦ (f z : EReal)) x from
      toDual_preimage_eq _, toDual_preimage_convexHull]
/-- For locally Lipschitz `f : H → ℝ` on finite-dimensional `H`,
`erealClarkeSubdiff (fun z ↦ (f z : EReal)) x = clarkeSubdiff f x`. -/
theorem erealClarkeSubdiff_coe_eq_clarkeSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    erealClarkeSubdiff (fun z ↦ (f z : EReal)) x = clarkeSubdiff f x := by
  rw [erealClarkeSubdiff_eq_closure_convexHull_add hf.isLocallyLowerSemicontinuousAt_coe,
    ← clarkeSubdiff_eq_convexHull_limitingSubdiff hf,
    horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hf, convexHull_singleton]
  simp [(isClosed_clarkeSubdiff f x).closure_eq]
/-- For locally Lipschitz `f : H → ℝ` on finite-dimensional `H`,
`innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) x = clarkeGradSubdiff f x`. -/
theorem innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) x = clarkeGradSubdiff f x := by
  ext g; simp [erealClarkeSubdiff_coe_eq_clarkeSubdiff hf]
end LocallyLipschitzAgreement
/-! ### Nontrivial Witnesses -/
section Witnesses
private lemma isLocallyLipschitzAt_id_zero : IsLocallyLipschitzAt (fun z : ℝ ↦ z) 0 :=
  ⟨1, zero_le_one, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
/-- Positive nontrivial witness for `horizonSubdiff`. -/
theorem neg_id_mem_horizonSubdiff_charIndicator_Ici :
    -(ContinuousLinearMap.id ℝ ℝ) ∈ horizonSubdiff (charIndicator (Set.Ici (0 : ℝ))) 0 := by
  refine ⟨by simp, by simp, fun _ ↦ 0, fun n ↦ -(((n : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ),
    fun n ↦ (1 : ℝ) / ((n : ℝ) + 1), inv_nat_pos, tendsto_inv_nat, fun n ↦ by
      rw [mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
        mem_frechetNormalCone_iff_of_convex (convex_Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl)]
      intro y hy
      simp only [sub_zero, neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (Set.mem_Ici.1 hy)],
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds.congr fun n ↦
      ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, neg_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]⟩
/-- Negative witness for `horizonSubdiff`. -/
theorem id_notMem_horizonSubdiff_charIndicator_Ici :
    ContinuousLinearMap.id ℝ ℝ ∉ horizonSubdiff (charIndicator (Set.Ici (0 : ℝ))) 0 := by
  rintro ⟨_, _, u, η, t, ht_pos, _, hmem, _, _, htη⟩
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto'
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto
      (ContinuousLinearMap.id ℝ ℝ)).comp htη) fun n ↦ by
        have hN := mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone.1 (hmem n)
        have h1 := (mem_frechetNormalCone_iff_of_convex (convex_Ici (0 : ℝ)) hN.1).1 hN
          (u n + 1) (show (0 : ℝ) ≤ u n + 1 by linarith [Set.mem_Ici.1 hN.1])
        rw [add_sub_cancel_left] at h1; exact mul_nonpos_of_nonneg_of_nonpos (ht_pos n).le h1
  linarith
/-- Positive `[Nontrivial]` witness for `IsLocallyLowerSemicontinuousAt`. -/
theorem exists_nontrivial_isLocallyLowerSemicontinuousAt :
    ∃ (f : ℝ → EReal) (x : ℝ), IsLocallyLowerSemicontinuousAt f x :=
  ⟨fun z : ℝ ↦ (z : EReal), 0, isLocallyLipschitzAt_id_zero.isLocallyLowerSemicontinuousAt_coe⟩
/-- Negative `[Nontrivial]` witness for `IsLocallyLowerSemicontinuousAt`. -/
theorem exists_nontrivial_not_isLocallyLowerSemicontinuousAt :
    ∃ (f : ℝ → EReal) (x : ℝ), ¬ IsLocallyLowerSemicontinuousAt f x := by
  classical
  refine ⟨fun t : ℝ ↦ if t = 0 then (1 : EReal) else 0, 0, fun hf ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hf.lowerSemicontinuousAt ((1 / 2 : ℝ) : EReal)
    (by simp only [↓reduceIte, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num))
  have hbad : ((1 / 2 : ℝ) : EReal) < (if δ / 2 = 0 then (1 : EReal) else 0) := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  simp only [(half_pos hδ).ne', ↓reduceIte, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hbad
  linarith
/-- Positive nontrivial witness for `erealClarkeSubdiff`. -/
theorem id_mem_erealClarkeSubdiff_coe_id :
    ContinuousLinearMap.id ℝ ℝ ∈ erealClarkeSubdiff (fun z : ℝ ↦ (z : EReal)) 0 := by
  rw [erealClarkeSubdiff_coe_eq_clarkeSubdiff isLocallyLipschitzAt_id_zero,
    (show HasStrictFDerivAt (fun z : ℝ ↦ z) (ContinuousLinearMap.id ℝ ℝ) 0 from
      hasStrictFDerivAt_id 0).clarkeSubdiff_eq_singleton]; exact mem_singleton _
/-- Negative witness for `erealClarkeSubdiff`. -/
theorem zero_notMem_erealClarkeSubdiff_coe_id :
    (0 : ℝ →L[ℝ] ℝ) ∉ erealClarkeSubdiff (fun z : ℝ ↦ (z : EReal)) 0 := by
  rw [erealClarkeSubdiff_coe_eq_clarkeSubdiff isLocallyLipschitzAt_id_zero,
    (show HasStrictFDerivAt (fun z : ℝ ↦ z) (ContinuousLinearMap.id ℝ ℝ) 0 from
      hasStrictFDerivAt_id 0).clarkeSubdiff_eq_singleton]
  intro h; have h1 := congrArg (· (1 : ℝ)) (mem_singleton_iff.1 h); simp at h1
end Witnesses
end VariationalAnalysis
