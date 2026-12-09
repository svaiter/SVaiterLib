/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/ClarkeInverse.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/ClarkeInverse.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Clarke Generalized Jacobian Calculus and Clarke's Inverse Function Theorem

Vector-valued pointwise local Lipschitz continuity (`LocallyLipschitzAt`), maximal-rank Clarke
generalized Jacobians (`HasMaximalRankClarkeJacobian`), finite-dimensional Clarke generalized
Jacobian sum and chain rules (Clarke 1990, Theorem 2.6.6; Páles–Zeidan 2007), and Clarke's inverse
function theorem (1976, Theorem 1) via Hahn–Banach separation, unit-sphere compactness, Lebourg's
mean value theorem, and Brouwer's invariance of domain, together with `[Nontrivial]` witnesses.

## Main declarations
- `LocallyLipschitzAt`, `locallyLipschitzAt_def`, `locallyLipschitzAt_iff`,
  `LocallyLipschitzAt.continuousAt`, `locallyLipschitzAt_iff_isLocallyLipschitzAt`,
  `LocallyLipschitzAt.exists_pos_ball_clarkeJacobian_subset_of_isOpen`,
  `LocallyLipschitzAt.clarkeJacobian_ball_subset_add_ball`.
- `HasMaximalRankClarkeJacobian`, `hasMaximalRankClarkeJacobian_iff_forall_injective`,
  `hasMaximalRankClarkeJacobian_iff_forall_det_ne_zero`,
  `hasMaximalRankClarkeJacobian_iff_forall_isUnit`,
  `HasStrictFDerivAt.hasMaximalRankClarkeJacobian_iff`.
- `clarkeJacobian_const`, `clarkeJacobian_id`, `clarkeJacobian_continuousLinearMap`,
  `clarkeJacobian_neg`, `clarkeJacobian_smul`, `LocallyLipschitzAt.clarkeJacobian_add_subset`,
  `HasStrictFDerivAt.clarkeJacobian_add_right`, `ContDiffAt.clarkeJacobian_add_right`,
  `clarkeJacobian_comp_subset`, `HasStrictFDerivAt.clarkeJacobian_comp`,
  `ContDiffAt.clarkeJacobian_comp`.
- `LocallyLipschitzAt.clarke_inverse_function`,
  `LocallyLipschitzAt.exists_ball_subset_image_of_hasMaximalRankClarkeJacobian`,
  `exists_nontrivial_locallyLipschitzAt`, `exists_nontrivial_not_locallyLipschitzAt`,
  `not_hasMaximalRankClarkeJacobian_abs_zero`, `not_hasMaximalRankClarkeJacobian_sq_zero`,
  `exists_nontrivial_hasMaximalRankClarkeJacobian`,
  `exists_nontrivial_not_hasMaximalRankClarkeJacobian`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise

namespace VariationalAnalysis

private lemma tendsto_inv_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
private lemma mem_cb0 {V : Type*} [NormedAddCommGroup V] {K : ℝ≥0} {x : V} (h : ‖x‖ ≤ K) :
    x ∈ Metric.closedBall (0 : V) (K : ℝ) := by simpa [dist_zero_right] using h

/-! ### Pointwise Vector-Valued Local Lipschitz Continuity -/

section LocallyLipschitzAt

section PseudoMetric
variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- Pointwise local Lipschitz continuity of `G : E → F` at `x : E`. -/
def LocallyLipschitzAt (G : E → F) (x : E) : Prop :=
  ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K G U
/-- Definitional unfolding of `VariationalAnalysis.LocallyLipschitzAt`. -/
theorem locallyLipschitzAt_def (G : E → F) (x : E) :
    LocallyLipschitzAt G x ↔ ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K G U := Iff.rfl
/-- Logical characterization of `VariationalAnalysis.LocallyLipschitzAt`. -/
@[simp, grind =] theorem locallyLipschitzAt_iff {G : E → F} {x : E} :
    LocallyLipschitzAt G x ↔ ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K G U := Iff.rfl
/-- A map satisfying `LocallyLipschitzAt G x` is Lipschitz on some open ball centered at `x`. -/
theorem LocallyLipschitzAt.exists_ball_lipschitzOnWith {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) :
    ∃ K : ℝ≥0, ∃ r > (0 : ℝ), LipschitzOnWith K G (Metric.ball x r) := by
  obtain ⟨K, U, hU, hlip⟩ := hG; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨K, r, hr, hlip.mono hball⟩
/-- Local Lipschitz continuity at `x` implies continuity at `x`. -/
theorem LocallyLipschitzAt.continuousAt {G : E → F} {x : E} (hG : LocallyLipschitzAt G x) :
    ContinuousAt G x := let ⟨_, _, hU, hlip⟩ := hG; hlip.continuousOn.continuousAt hU
/-- Eventual equality near `x` preserves `LocallyLipschitzAt · x`. -/
theorem LocallyLipschitzAt.congr {G₁ G₂ : E → F} {x : E} (hG₁ : LocallyLipschitzAt G₁ x)
    (h : G₁ =ᶠ[𝓝 x] G₂) : LocallyLipschitzAt G₂ x := by
  obtain ⟨K, U, hU, hlip⟩ := hG₁
  refine ⟨K, U ∩ {z | G₁ z = G₂ z}, Filter.inter_mem hU h, fun y hy z hz ↦ ?_⟩
  rw [← hy.2, ← hz.2]; exact hlip hy.1 hz.1
/-- Lipschitz continuity on a neighborhood of `x` implies `LocallyLipschitzAt`. -/
theorem _root_.LipschitzOnWith.locallyLipschitzAt {K : ℝ≥0} {G : E → F} {U : Set E} {x : E}
    (hG : LipschitzOnWith K G U) (hU : U ∈ 𝓝 x) : LocallyLipschitzAt G x := ⟨K, U, hU, hG⟩
/-- Global Lipschitz continuity implies `LocallyLipschitzAt` at every point. -/
theorem _root_.LipschitzWith.locallyLipschitzAt {K : ℝ≥0} {G : E → F} (hG : LipschitzWith K G)
    (x : E) : LocallyLipschitzAt G x := ⟨K, univ, univ_mem, hG.lipschitzOnWith⟩
/-- Global `LocallyLipschitz` implies `LocallyLipschitzAt` at every point. -/
theorem _root_.LocallyLipschitz.locallyLipschitzAt {G : E → F} (hG : LocallyLipschitz G) (x : E) :
    LocallyLipschitzAt G x := hG x
/-- `LocallyLipschitz G` holds if and only if `LocallyLipschitzAt G x` holds at every `x`. -/
theorem locallyLipschitz_iff_forall_locallyLipschitzAt {G : E → F} :
    LocallyLipschitz G ↔ ∀ x, LocallyLipschitzAt G x := Iff.rfl
/-- Composition preserves `LocallyLipschitzAt`. -/
theorem LocallyLipschitzAt.comp {H : F → G} {F' : E → F} {x : E}
    (hH : LocallyLipschitzAt H (F' x)) (hF : LocallyLipschitzAt F' x) :
    LocallyLipschitzAt (H ∘ F') x := by
  obtain ⟨KH, UH, hUH, hHlip⟩ := hH; obtain ⟨KF, UF, hUF, hFlip⟩ := hF
  exact ⟨KH * KF, UF ∩ F' ⁻¹' UH, Filter.inter_mem hUF (hFlip.continuousOn.continuousAt hUF hUH),
    hHlip.comp (hFlip.mono inter_subset_left) fun _ hz ↦ hz.2⟩
end PseudoMetric

section AlgebraicClosure
variable {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]

/-- Addition preserves `LocallyLipschitzAt`. -/
theorem LocallyLipschitzAt.add {G₁ G₂ : E → F} {x : E} (h₁ : LocallyLipschitzAt G₁ x)
    (h₂ : LocallyLipschitzAt G₂ x) : LocallyLipschitzAt (G₁ + G₂) x := by
  obtain ⟨K₁, U₁, hU₁, hl₁⟩ := h₁; obtain ⟨K₂, U₂, hU₂, hl₂⟩ := h₂
  refine ⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
    lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, Pi.add_apply, Pi.add_apply,
    show G₁ y + G₂ y - (G₁ z + G₂ z) = (G₁ y - G₁ z) + (G₂ y - G₂ z) by abel, NNReal.coe_add,
    add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa [dist_eq_norm] using hl₁.dist_le_mul _ hy.1 _ hz.1)
    (by simpa [dist_eq_norm] using hl₂.dist_le_mul _ hy.2 _ hz.2))
/-- Negation preserves `LocallyLipschitzAt`. -/
theorem LocallyLipschitzAt.neg {G : E → F} {x : E} (hG : LocallyLipschitzAt G x) :
    LocallyLipschitzAt (-G) x :=
  let ⟨K, U, hU, hl⟩ := hG
  ⟨K, U, hU, lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ by
    rw [dist_eq_norm, Pi.neg_apply, Pi.neg_apply,
      show -G y - -G z = -(G y - G z) by abel, norm_neg]
    simpa [dist_eq_norm] using hl.dist_le_mul y hy z hz⟩
/-- Scalar multiplication preserves `LocallyLipschitzAt`. -/
theorem LocallyLipschitzAt.smul [NormedSpace ℝ F] {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) (c : ℝ) : LocallyLipschitzAt (c • G) x :=
  let ⟨K, U, hU, hl⟩ := hG
  ⟨‖c‖₊ * K, U, hU, lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ by
    rw [dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, NNReal.coe_mul,
      coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hl.dist_le_mul y hy z hz)
      (norm_nonneg c)⟩
end AlgebraicClosure

section DiffAndScalarBridge
/-- Strict Fréchet differentiability at `x` implies `LocallyLipschitzAt` at `x`. -/
theorem _root_.HasStrictFDerivAt.locallyLipschitzAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {L : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G L x) : LocallyLipschitzAt G x :=
  let ⟨K, _, hU, hlip⟩ := hG.exists_lipschitzOnWith; ⟨K, _, hU, hlip⟩
/-- $C^1$ regularity at `x` implies `LocallyLipschitzAt` at `x`. -/
theorem _root_.ContDiffAt.locallyLipschitzAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {x : E} (hG : ContDiffAt ℝ 1 G x) :
    LocallyLipschitzAt G x := (hG.hasStrictFDerivAt_fderiv one_ne_zero).locallyLipschitzAt
/-- Bridge between vector-valued `LocallyLipschitzAt` and scalar `IsLocallyLipschitzAt`. -/
theorem locallyLipschitzAt_iff_isLocallyLipschitzAt {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {x : E} : LocallyLipschitzAt f x ↔ IsLocallyLipschitzAt f x := by
  refine ⟨fun ⟨K, U, hU, hl⟩ ↦ ⟨(K : ℝ), isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hl⟩⟩, fun ⟨K, hK⟩ ↦ ?_⟩
  have hcoe : IsLocallyLipschitzWithAt ((K.toNNReal : ℝ≥0) : ℝ) f x := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  exact ⟨K.toNNReal, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe⟩
end DiffAndScalarBridge

section ClarkeJacobianUSC
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- In finite dimensions, `LocallyLipschitzAt G x` implies `clarkeJacobian G x` is nonempty. -/
theorem LocallyLipschitzAt.nonempty_clarkeJacobian {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) : (clarkeJacobian G x).Nonempty :=
  let ⟨_, _, hU, hl⟩ := hG; VariationalAnalysis.nonempty_clarkeJacobian hU hl
/-- In finite dimensions, `LocallyLipschitzAt G x` implies `clarkeJacobian G x` is compact. -/
theorem LocallyLipschitzAt.isCompact_clarkeJacobian {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) : IsCompact (clarkeJacobian G x) :=
  let ⟨_, _, hU, hl⟩ := hG; VariationalAnalysis.isCompact_clarkeJacobian hU hl
/-- In finite dimensions, `LocallyLipschitzAt G x` implies `clarkeJacobian G x` is closed. -/
theorem LocallyLipschitzAt.isClosed_clarkeJacobian {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) : IsClosed (clarkeJacobian G x) :=
  hG.isCompact_clarkeJacobian.isClosed
/-- Upper semicontinuity of `clarkeJacobian` at `x`: every open neighborhood `U` of
`clarkeJacobian G x` contains `clarkeJacobian G y` for `y` sufficiently close to `x`. -/
theorem LocallyLipschitzAt.exists_pos_ball_clarkeJacobian_subset_of_isOpen {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) {U : Set (E →L[ℝ] F)} (hU : IsOpen U)
    (hsub : clarkeJacobian G x ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ y ∈ Metric.ball x δ, clarkeJacobian G y ⊆ U := by
  obtain ⟨K, r, hr, hlip⟩ := hG.exists_ball_lipschitzOnWith
  by_contra hno; push Not at hno
  let δn (n : ℕ) : ℝ := min (r / 2) ((n : ℝ) + 1)⁻¹
  have hex (n : ℕ) : ∃ y ∈ Metric.ball x (δn n), ∃ M ∈ clarkeJacobian G y, M ∉ U := by
    obtain ⟨y, hy, hns⟩ := hno (δn n) (lt_min (half_pos hr) (by positivity))
    obtain ⟨M, hMc, hMn⟩ := Set.not_subset.1 hns; exact ⟨y, hy, M, hMc, hMn⟩
  choose y hy_b M hM_cj hM_notU using hex
  have hy_lim : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (Metric.mem_ball.1 (hy_b n)).le.trans (min_le_right _ _)) tendsto_inv_add_one
  obtain ⟨M₀, _, φ, hφ, hM_lim⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) (K : ℝ)).tendsto_subseq
    fun n ↦ mem_cb0 <| norm_le_of_mem_clarkeJacobian (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr.le)) (hy_b n)))
      hlip (hM_cj n)
  exact hU.isClosed_compl.mem_of_tendsto hM_lim (.of_forall fun k ↦ hM_notU (φ k))
    (hsub (mem_clarkeJacobian_of_tendsto (Metric.ball_mem_nhds x hr) hlip
      (hy_lim.comp hφ.tendsto_atTop) (fun k ↦ hM_cj (φ k)) hM_lim))
/-- Metric-ball upper semicontinuity of `clarkeJacobian` at `x`. -/
theorem LocallyLipschitzAt.clarkeJacobian_ball_subset_add_ball {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ y ∈ Metric.ball x δ,
      clarkeJacobian G y ⊆ clarkeJacobian G x + Metric.ball 0 ε :=
  hG.exists_pos_ball_clarkeJacobian_subset_of_isOpen
    (Metric.isOpen_ball (x := (0 : E →L[ℝ] F)) (ε := ε)).add_left
    fun L hL ↦ ⟨L, hL, 0, Metric.mem_ball_self hε, add_zero L⟩
end ClarkeJacobianUSC

end LocallyLipschitzAt

/-! ### Maximal-Rank Clarke Generalized Jacobian -/

section MaximalRank
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Maximal-rank (nonsingular) Clarke generalized Jacobian at `x`: every element of
`clarkeJacobian G x` is bijective. -/
def HasMaximalRankClarkeJacobian (G : E → F) (x : E) : Prop :=
  ∀ M ∈ clarkeJacobian G x, Function.Bijective M
/-- Definitional unfolding of `VariationalAnalysis.HasMaximalRankClarkeJacobian`. -/
theorem hasMaximalRankClarkeJacobian_def (G : E → F) (x : E) :
    HasMaximalRankClarkeJacobian G x ↔ ∀ M ∈ clarkeJacobian G x, Function.Bijective M := Iff.rfl
/-- Logical characterization of `VariationalAnalysis.HasMaximalRankClarkeJacobian`. -/
@[simp, grind =] theorem hasMaximalRankClarkeJacobian_iff {G : E → F} {x : E} :
    HasMaximalRankClarkeJacobian G x ↔ ∀ M ∈ clarkeJacobian G x, Function.Bijective M := Iff.rfl
/-- Under `HasStrictFDerivAt G L x`, `HasMaximalRankClarkeJacobian G x ↔ Function.Bijective L`. -/
theorem _root_.HasStrictFDerivAt.hasMaximalRankClarkeJacobian_iff {G : E → F} {L : E →L[ℝ] F}
    {x : E} (hG : HasStrictFDerivAt G L x) :
    HasMaximalRankClarkeJacobian G x ↔ Function.Bijective L := by
  simp [hG.clarkeJacobian_eq_singleton]
/-- In finite dimensions with equal `finrank`, maximal-rank Clarke Jacobian is equivalent to
injectivity of every element of `clarkeJacobian G x`. -/
theorem hasMaximalRankClarkeJacobian_iff_forall_injective [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {G : E → F} {x : E} :
    HasMaximalRankClarkeJacobian G x ↔ ∀ M ∈ clarkeJacobian G x, Function.Injective M :=
  forall₂_congr fun M _ ↦ ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj,
    (M.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩⟩
/-- For an endomap `G : E → E` on a finite-dimensional real normed space, maximal-rank Clarke
Jacobian holds if and only if every `M ∈ clarkeJacobian G x` has nonzero determinant. -/
theorem hasMaximalRankClarkeJacobian_iff_forall_det_ne_zero [FiniteDimensional ℝ E] {G : E → E}
    {x : E} : HasMaximalRankClarkeJacobian G x ↔ ∀ M ∈ clarkeJacobian G x, M.det ≠ 0 :=
  forall₂_congr fun M _ ↦ by
    rw [ContinuousLinearMap.det, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
      Module.End.isUnit_iff]; rfl
/-- For an endomap `G : E → E` on a finite-dimensional real normed space, maximal-rank Clarke
Jacobian holds if and only if every `M ∈ clarkeJacobian G x` is a unit in `E →L[ℝ] E`. -/
theorem hasMaximalRankClarkeJacobian_iff_forall_isUnit [FiniteDimensional ℝ E] {G : E → E}
    {x : E} : HasMaximalRankClarkeJacobian G x ↔ ∀ M ∈ clarkeJacobian G x, IsUnit M :=
  forall₂_congr fun M _ ↦ by
    refine ⟨fun hbij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective M.toLinearMap hbij).toContinuousLinearEquiv
      exact ⟨⟨M, e.symm.toContinuousLinearMap, by ext v; exact e.apply_symm_apply v,
        by ext v; exact e.symm_apply_apply v⟩, rfl⟩
    · subst hu
      exact ⟨fun a b h ↦ by
          simpa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, u.inv_val] using
            congrArg (u.inv : E →L[ℝ] E) h,
        fun b ↦ ⟨(u.inv : E →L[ℝ] E) b, DFunLike.congr_fun u.val_inv b⟩⟩
end MaximalRank

/-! ### Elementary Vector-Valued Clarke Generalized Jacobian Calculus -/

section ElementaryCalculus
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Clarke generalized Jacobian of a constant map is `{0}`. -/
@[simp] theorem clarkeJacobian_const (c : F) (x : E) :
    clarkeJacobian (fun _ : E ↦ c) x = {0} :=
  (hasStrictFDerivAt_const c x).clarkeJacobian_eq_singleton
/-- The Clarke generalized Jacobian of the identity map is `{ContinuousLinearMap.id ℝ E}`. -/
@[simp] theorem clarkeJacobian_id (x : E) :
    clarkeJacobian (id : E → E) x = {ContinuousLinearMap.id ℝ E} :=
  (hasStrictFDerivAt_id x).clarkeJacobian_eq_singleton
/-- The Clarke generalized Jacobian of a continuous linear map `L` is `{L}`. -/
@[simp] theorem clarkeJacobian_continuousLinearMap (L : E →L[ℝ] F) (x : E) :
    clarkeJacobian L x = {L} :=
  L.hasStrictFDerivAt.clarkeJacobian_eq_singleton
/-- Negation rule for Clarke generalized Jacobians:
`clarkeJacobian (-G) x = -clarkeJacobian G x`. -/
theorem clarkeJacobian_neg (G : E → F) (x : E) : clarkeJacobian (-G) x = -clarkeJacobian G x := by
  have hbou : bouligandJacobian (-G) x = -bouligandJacobian G x := by
    ext M; simp only [mem_bouligandJacobian_iff, Set.mem_neg]
    refine ⟨fun ⟨u, hux, hud, huf⟩ ↦ ⟨u, hux, fun k ↦ by simpa using (hud k).neg,
        by simpa using huf.neg.congr fun k ↦ by rw [fderiv_neg]; simp⟩,
      fun ⟨u, hux, hud, huf⟩ ↦ ⟨u, hux, fun k ↦ (hud k).neg,
        by simpa using huf.neg.congr fun k ↦ by rw [fderiv_neg]⟩⟩
  let negL : (E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] F) := -LinearMap.id
  rw [clarkeJacobian_def, clarkeJacobian_def, hbou,
    show -bouligandJacobian G x = negL '' bouligandJacobian G x by ext; simp [negL],
    show -convexHull ℝ (bouligandJacobian G x) = negL '' convexHull ℝ (bouligandJacobian G x) by
      ext; simp [negL], negL.image_convexHull]
private theorem clarkeJacobian_smul_of_ne_zero (G : E → F) (x : E) {c : ℝ} (hc : c ≠ 0) :
    clarkeJacobian (c • G) x = c • clarkeJacobian G x := by
  have hbou : bouligandJacobian (c • G) x = c • bouligandJacobian G x := by
    ext M; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc, mem_bouligandJacobian_iff,
      mem_bouligandJacobian_iff]
    refine ⟨fun ⟨u, hux, hud, huf⟩ ↦ ⟨u, hux,
        fun k ↦ by simpa [inv_smul_smul₀ hc] using (hud k).const_smul c⁻¹,
        (huf.const_smul c⁻¹).congr fun k ↦ by
          rw [fderiv_const_smul (by simpa [inv_smul_smul₀ hc] using (hud k).const_smul c⁻¹),
            inv_smul_smul₀ hc]⟩,
      fun ⟨u, hux, hud, huf⟩ ↦ ⟨u, hux, fun k ↦ (hud k).const_smul c,
        by simpa [smul_inv_smul₀ hc] using (huf.const_smul c).congr fun k ↦
          (fderiv_const_smul (hud k) c).symm⟩⟩
  let smL : (E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] F) := c • LinearMap.id
  rw [clarkeJacobian_def, clarkeJacobian_def, hbou,
    show c • bouligandJacobian G x = smL '' bouligandJacobian G x by
      ext; simp [smL, Set.mem_smul_set],
    show c • convexHull ℝ (bouligandJacobian G x) = smL '' convexHull ℝ (bouligandJacobian G x) by
      ext; simp [smL, Set.mem_smul_set], smL.image_convexHull]
/-- Scalar multiplication rule for Clarke generalized Jacobians in finite dimensions. -/
theorem clarkeJacobian_smul [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {G : E → F} {x : E}
    (hG : LocallyLipschitzAt G x) (c : ℝ) :
    clarkeJacobian (c • G) x = c • clarkeJacobian G x := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, Set.zero_smul_set hG.nonempty_clarkeJacobian]
    exact clarkeJacobian_const 0 x
  · exact clarkeJacobian_smul_of_ne_zero G x hc
private lemma clarkeJacobian_comp_equiv_right (e : E ≃L[ℝ] F) (H : F → G) (x : E) :
    clarkeJacobian (H ∘ e) x =
      (fun M : F →L[ℝ] G ↦ M.comp e.toContinuousLinearMap) '' clarkeJacobian H (e x) := by
  have hbou : bouligandJacobian (H ∘ e) x =
      (fun M : F →L[ℝ] G ↦ M.comp e.toContinuousLinearMap) '' bouligandJacobian H (e x) := by
    ext N; simp only [mem_image, mem_bouligandJacobian_iff]
    refine ⟨fun ⟨u, hux, hud, huf⟩ ↦ ?_, fun ⟨M, ⟨u, hux, hud, huf⟩, hMN⟩ ↦ ?_⟩
    · have hudH (k : ℕ) : DifferentiableAt ℝ H (e (u k)) := by
        have hEq : H = (H ∘ e) ∘ e.symm := by ext y; simp
        rw [hEq]; exact (by simpa using hud k : DifferentiableAt ℝ (H ∘ e) (e.symm (e (u k)))).comp
          _ e.symm.differentiableAt
      have hM : Tendsto (fun k ↦ fderiv ℝ H (e (u k))) atTop
          (𝓝 (N.comp e.symm.toContinuousLinearMap)) :=
        (((ContinuousLinearMap.compL ℝ F E G).flip e.symm.toContinuousLinearMap).continuous.tendsto
          N |>.comp huf).congr fun k ↦ by
            change (fderiv ℝ (H ∘ e) (u k)).comp e.symm.toContinuousLinearMap = _
            rw [((hudH k).hasFDerivAt.comp (u k) e.hasFDerivAt).fderiv]; ext v; simp
      exact ⟨N.comp e.symm.toContinuousLinearMap,
        ⟨fun k ↦ e (u k), (e.continuous.tendsto x).comp hux, hudH, hM⟩, by ext v; simp⟩
    · subst hMN
      refine ⟨fun k ↦ e.symm (u k),
        by simpa [Function.comp_def] using (e.symm.continuous.tendsto (e x)).comp hux,
        fun k ↦ (by simpa using hud k : DifferentiableAt ℝ H (e (e.symm (u k)))).comp _
          e.differentiableAt,
        (((ContinuousLinearMap.compL ℝ E F G).flip e.toContinuousLinearMap).continuous.tendsto M
          |>.comp huf).congr fun k ↦ ?_⟩
      change (fderiv ℝ H (u k)).comp e.toContinuousLinearMap = fderiv ℝ (H ∘ e) (e.symm (u k))
      exact ((by simpa using (hud k).hasFDerivAt : HasFDerivAt H (fderiv ℝ H (u k))
        (e (e.symm (u k)))).comp (e.symm (u k)) e.hasFDerivAt).fderiv.symm
  rw [clarkeJacobian_def, clarkeJacobian_def, hbou]
  exact (((ContinuousLinearMap.compL ℝ E F G).flip
    e.toContinuousLinearMap).toLinearMap.image_convexHull _).symm
private lemma clarkeJacobian_comp_add_left (H : E → F) (a : E) :
    clarkeJacobian (fun y ↦ H (a + y)) 0 = clarkeJacobian H a := by
  have hbou : bouligandJacobian (fun y ↦ H (a + y)) 0 = bouligandJacobian H a := by
    ext M; simp only [mem_bouligandJacobian_iff]
    refine ⟨fun ⟨u, hu0, hud, huf⟩ ↦ ?_, fun ⟨u, hua, hud, huf⟩ ↦ ?_⟩
    · have hd (k : ℕ) : DifferentiableAt ℝ H (a + u k) := by
        have hEq : H = (fun y ↦ H (a + y)) ∘ fun y ↦ y - a := by ext y; simp
        rw [hEq]; exact DifferentiableAt.comp (a + u k)
          (by simpa using hud k : DifferentiableAt ℝ (fun y ↦ H (a + y)) (a + u k - a))
          (differentiableAt_id.sub_const a)
      exact ⟨fun k ↦ a + u k, by simpa using tendsto_const_nhds.add hu0, hd, huf.congr fun k ↦ by
        simpa [Function.comp_def] using
          ((hd k).hasFDerivAt.comp (u k) ((hasFDerivAt_id (u k)).const_add a)).fderiv⟩
    · have hd (k : ℕ) : DifferentiableAt ℝ (fun y ↦ H (a + y)) (u k - a) :=
        (by simpa using hud k : DifferentiableAt ℝ H (a + (u k - a))).comp (u k - a)
          (differentiableAt_id.const_add a)
      exact ⟨fun k ↦ u k - a, by simpa using hua.sub_const a, hd, huf.congr fun k ↦ by
        simpa [Function.comp_def] using ((by simpa using (hud k).hasFDerivAt :
          HasFDerivAt H (fderiv ℝ H (u k)) (a + (u k - a))).comp (u k - a)
            ((hasFDerivAt_id (u k - a)).const_add a)).fderiv.symm⟩
  rw [clarkeJacobian_def, clarkeJacobian_def, hbou]
end ElementaryCalculus

/-! ### Finite-Dimensional Cube-FTC Engine, Null-Set Avoidance, Sum Rule, and Chain Rule -/

section FiniteDimCalculus

private def bouligandJacobianAvoid {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (S : Set E) (x : E) : Set (E →L[ℝ] F) :=
  {M | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ S ∧ DifferentiableAt ℝ G (u k)) ∧
    Tendsto (fun k ↦ fderiv ℝ G (u k)) atTop (𝓝 M)}
private lemma measure_not_diff_eq_zero_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {G : E → F} {K : ℝ≥0} {x : E} {r : ℝ} (hG : LipschitzOnWith K G (Metric.ball x r)) :
    μ {z ∈ Metric.ball x r | ¬ DifferentiableAt ℝ G z} = 0 := by
  rw [show {z ∈ Metric.ball x r | ¬ DifferentiableAt ℝ G z} =
      {z | ¬ (z ∈ Metric.ball x r → DifferentiableAt ℝ G z)} by ext; simp]
  exact ae_iff.1 (LocallyLipschitzOn.ae_differentiableAt_of_mem (μ := μ)
    (fun _ hz ↦ ⟨K, Metric.ball x r, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz), hG⟩)
    Metric.isOpen_ball)
private noncomputable def coordDualComponent {m : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    (Λ : ((Fin m → ℝ) →L[ℝ] W) →L[ℝ] ℝ) (j : Fin m) : W →L[ℝ] ℝ :=
  Λ.comp (ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) W (ContinuousLinearMap.proj j))
private lemma apply_eq_sum_coordDualComponent {m : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    (Λ : ((Fin m → ℝ) →L[ℝ] W) →L[ℝ] ℝ) (A : (Fin m → ℝ) →L[ℝ] W) :
    Λ A = ∑ j : Fin m, coordDualComponent Λ j (A (Pi.single j 1)) := by
  have hA : A = ∑ j : Fin m, (ContinuousLinearMap.proj j).smulRight (A (Pi.single j 1)) := by
    ext u; conv_lhs => rw [show u = ∑ j : Fin m, u j • Pi.single j (1 : ℝ) by
      ext i; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp [ContinuousLinearMap.smulRight_apply]
  conv_lhs => rw [hA, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl
private lemma hasDerivAt_update_self_pi {m : ℕ} (v : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ Function.update v j t) (Pi.single j (1 : ℝ)) (v j) := by
  rw [show (fun t : ℝ ↦ Function.update v j t) = fun t ↦ v + (t - v j) • Pi.single j (1 : ℝ) by
    ext t i; rcases eq_or_ne i j with rfl | hi <;>
      simp [Function.update_of_ne, Pi.single_eq_of_ne, *]]
  simpa using (((hasDerivAt_id (v j)).sub_const (v j)).smul_const (Pi.single j (1 : ℝ))).const_add v
private lemma norm_sub_le_r_of_mem_cube {m : ℕ} {z₀ v : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hv : v ∈ Set.univ.pi fun i : Fin m ↦ Icc (z₀ i) (z₀ i + r)) : ‖v - z₀‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun i ↦ by
    have hi := hv i (mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hi.1)]; linarith [hi.2]
private lemma insertNth_sub_eq_smul {n : ℕ} (z₀ : Fin (n + 1) → ℝ) (r : ℝ)
    (j : Fin (n + 1)) (u' : Fin n → ℝ) :
    j.insertNth (α := fun _ ↦ ℝ) (z₀ j + r) u' - j.insertNth (α := fun _ ↦ ℝ) (z₀ j) u' =
      r • Pi.single j (1 : ℝ) := by
  ext i; induction i using j.succAboveCases <;> simp [j.succAbove_ne]
private lemma norm_insertNth_sub_le {n : ℕ} {z₀ : Fin (n + 1) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (j : Fin (n + 1)) {s : ℝ} (hs : s ∈ Icc (z₀ j) (z₀ j + r)) {u' : Fin n → ℝ}
    (hu' : u' ∈ univ.pi fun i ↦ Icc (z₀ (j.succAbove i)) (z₀ (j.succAbove i) + r)) :
    ‖j.insertNth (α := fun _ ↦ ℝ) s u' - z₀‖ ≤ r :=
  norm_sub_le_r_of_mem_cube hr fun i _ ↦ by
    induction i using j.succAboveCases with
    | x => simpa using hs
    | p m => simpa using hu' m (mem_univ m)
private lemma volume_real_cube_pos {m : ℕ} (z₀ : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (univ.pi fun i : Fin m ↦ Icc (z₀ i) (z₀ i + r)) := by
  have hfin : volume (univ.pi fun i : Fin m ↦ Icc (z₀ i) (z₀ i + r)) < ⊤ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hsub : Metric.ball (fun i : Fin m ↦ z₀ i + r / 2) (r / 2) ⊆
      univ.pi fun i : Fin m ↦ Icc (z₀ i) (z₀ i + r) := fun v hv i _ ↦ by
    have hvi := (dist_pi_lt_iff (half_pos hr)).1 (Metric.mem_ball.1 hv) i
    rw [Real.dist_eq, abs_lt] at hvi; exact ⟨by linarith, by linarith⟩
  exact ENNReal.toReal_pos ((Metric.measure_ball_pos volume _ (half_pos hr)).trans_le
    (measure_mono hsub)).ne' hfin.ne

private lemma setIntegral_partialDeriv_cube_pi {n : ℕ} {z₀ : Fin (n + 1) → ℝ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {g : (Fin (n + 1) → ℝ) → ℝ} {K : ℝ≥0}
    (hg : LipschitzOnWith K g (Metric.ball z₀ R)) (j : Fin (n + 1)) :
    let Q : Set (Fin (n + 1) → ℝ) := univ.pi fun i ↦ Icc (z₀ i) (z₀ i + r)
    let Q' : Set (Fin n → ℝ) := univ.pi fun i ↦ Icc (z₀ (j.succAbove i)) (z₀ (j.succAbove i) + r)
    IntegrableOn (fun v ↦ deriv (fun t ↦ g (Function.update v j t)) (v j)) Q volume ∧
      volume.real Q = r * volume.real Q' ∧
      ∫ v in Q, deriv (fun t ↦ g (Function.update v j t)) (v j) =
        ∫ u in Q', (g (j.insertNth (z₀ j + r) u) - g (j.insertNth (z₀ j) u)) := by
  intro Q Q'
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ'_meas : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ_sub : Q ⊆ Metric.ball z₀ R := fun v hv ↦ Metric.mem_ball.2 <|
    (dist_eq_norm v z₀).trans_lt ((norm_sub_le_r_of_mem_cube hr.le hv).trans_lt hrR)
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
  have he_pre : e ⁻¹' Q = Icc (z₀ j) (z₀ j + r) ×ˢ Q' := by
    ext ⟨t, u⟩; simp only [mem_preimage, mem_prod, mem_univ_pi, Q, Q', e,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    refine ⟨fun h ↦ ⟨by simpa using h j, fun i ↦ by simpa using h (j.succAbove i)⟩,
      fun ⟨ht, hu⟩ i ↦ ?_⟩
    induction i using j.succAboveCases with
    | x => simpa using ht
    | p m => simpa using hu m
  have hvol_eq : volume.real Q = r * volume.real Q' := by
    have hvol : volume Q = volume (Icc (z₀ j) (z₀ j + r) ×ˢ Q') := by
      rw [← he_pre]; exact (he_mp.measure_preimage_emb e.measurableEmbedding Q).symm
    rw [Measure.real, hvol, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hr.le]; rfl
  let dj (v : Fin (n + 1) → ℝ) : ℝ := deriv (fun t ↦ g (Function.update v j t)) (v j)
  have hdj_bound : ∀ v ∈ Q, ‖dj v‖ ≤ K := fun v hv ↦ by
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds (hQ_sub hv))
    have hline : LipschitzOnWith K (fun t ↦ g (Function.update v j t)) (Metric.ball (v j) δ) :=
      lipschitzOnWith_iff_dist_le_mul.2 fun s hs t ht ↦ by
        have hupd (a : ℝ) (ha : a ∈ Metric.ball (v j) δ) :
            Function.update v j a ∈ Metric.ball z₀ R :=
          hδb <| Metric.mem_ball.2 <| (dist_eq_norm _ _).trans_lt <|
            (pi_norm_lt_iff hδ).2 fun i ↦ by
              rcases eq_or_ne i j with rfl | hi
              · simpa [Real.dist_eq, Real.norm_eq_abs] using Metric.mem_ball.1 ha
              · simp [Function.update_of_ne hi, hδ]
        refine (hg.dist_le_mul _ (hupd s hs) _ (hupd t ht)).trans
          (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        rw [dist_eq_norm]; exact (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun i ↦ by
          rcases eq_or_ne i j with rfl | hi <;>
            simp [Function.update_of_ne, Real.dist_eq, Real.norm_eq_abs, *]
    simpa [dj] using norm_deriv_le_of_lipschitzOn (Metric.ball_mem_nhds (v j) hδ) hline
  have hdj_int : IntegrableOn dj Q volume := by
    let sm (m : ℕ) : ℝ := ((R - r) / 2) * ((m : ℝ) + 1)⁻¹
    have hsm_pos (m : ℕ) : 0 < sm m := mul_pos (half_pos (sub_pos.2 hrR)) (by positivity)
    have hsm_lim : Tendsto sm atTop (𝓝 (0 : ℝ)) := by
      simpa using tendsto_inv_add_one.const_mul ((R - r) / 2)
    let q (m : ℕ) (v : Fin (n + 1) → ℝ) : ℝ :=
      (sm m)⁻¹ * (g (Function.update v j (v j + sm m)) - g v)
    have hq_meas (m : ℕ) : AEStronglyMeasurable (q m) (volume.restrict Q) := by
      have hupd_cont : Continuous (fun v : Fin (n + 1) → ℝ ↦ Function.update v j (v j + sm m)) :=
        continuous_pi fun i ↦ by
          rcases eq_or_ne i j with rfl | hi
          · exact (continuous_apply i).add continuous_const |>
              Continuous.congr <| fun v ↦ (Function.update_self i (v i + sm m) v).symm
          · exact (continuous_apply i).congr fun v ↦ (Function.update_of_ne hi _ v).symm
      have hmaps : MapsTo (fun v : Fin (n + 1) → ℝ ↦ Function.update v j (v j + sm m)) Q
          (Metric.ball z₀ R) := fun v hv ↦ Metric.mem_ball.2 <| (dist_eq_norm _ _).trans_lt <|
        (pi_norm_lt_iff (hr.trans hrR)).2 fun i ↦ by
          rcases eq_or_ne i j with rfl | hi
          · have h1 := hv i (mem_univ i)
            have hsm_le : sm m ≤ (R - r) / 2 := mul_le_of_le_one_right (by linarith)
              (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
            change ‖Function.update v i (v i + sm m) i - z₀ i‖ < R
            rw [Function.update_self, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [h1.1, hsm_pos m])]; linarith [h1.2]
          · have h1 := hv i (mem_univ i)
            change ‖Function.update v j (v j + sm m) i - z₀ i‖ < R
            rw [Function.update_of_ne hi, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1.1)]
            linarith [h1.2]
      exact (continuousOn_const.mul ((hg.continuousOn.comp hupd_cont.continuousOn hmaps).sub
        (hg.continuousOn.mono hQ_sub))).aestronglyMeasurable hQ_meas
    have hq_lim : ∀ᵐ v ∂(volume.restrict Q), Tendsto (fun m ↦ q m v) atTop (𝓝 (dj v)) := by
      have hae := LocallyLipschitzOn.ae_differentiableAt_of_mem (μ := volume)
        (fun _ hz ↦ ⟨K, Metric.ball z₀ R, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz), hg⟩)
        Metric.isOpen_ball
      filter_upwards [ae_restrict_mem hQ_meas, ae_restrict_of_ae hae] with v hvQ hv
      have h1 : HasDerivAt (fun t : ℝ ↦ g (Function.update v j t))
          (fderiv ℝ g v (Pi.single j 1)) (v j) :=
        (by simpa [Function.update_eq_self] using (hv (hQ_sub hvQ)).hasFDerivAt :
          HasFDerivAt g (fderiv ℝ g v) (Function.update v j (v j))).comp_hasDerivAt (v j)
            (hasDerivAt_update_self_pi v j)
      have hhd : HasDerivAt (fun t : ℝ ↦ g (Function.update v j t)) (dj v) (v j) := by
        simpa [dj, h1.deriv] using h1
      exact ((hasDerivAt_iff_tendsto_slope.1 hhd).comp
        (tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hsm_lim,
          .of_forall fun m ↦ by simp [(hsm_pos m).ne']⟩)).congr fun m ↦ by
        simp [q, slope, vsub_eq_sub, Function.update_eq_self, smul_eq_mul]
    have hfin : volume Q < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hfin]⟩
    exact Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hq_meas hq_lim) (K : ℝ)
      ((ae_restrict_mem hQ_meas).mono fun v hv ↦ hdj_bound v hv)
  refine ⟨hdj_int, hvol_eq, ?_⟩
  have hdj_e : ∫ v in Q, dj v = ∫ p in Icc (z₀ j) (z₀ j + r) ×ˢ Q', dj (e p) := by
    rw [← he_pre]; exact (he_mp.setIntegral_preimage_emb e.measurableEmbedding dj Q).symm
  have hdj_e_int : Integrable (fun p ↦ dj (e p))
      ((volume.restrict (Icc (z₀ j) (z₀ j + r))).prod (volume.restrict Q')) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← he_pre]
    exact (he_mp.integrableOn_comp_preimage e.measurableEmbedding).2 hdj_int
  rw [hdj_e, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hdj_e_int]
  refine MeasureTheory.setIntegral_congr_fun hQ'_meas fun u hu ↦ ?_
  have hfun_eq : ∀ t : ℝ, dj (e (t, u)) = deriv (fun s : ℝ ↦ g (j.insertNth s u)) t := fun t ↦ by
    dsimp only [dj, e]
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      j.insertNth_apply_same]
    congr 1; ext s; congr 1; ext i; induction i using j.succAboveCases <;> simp
  simp_rw [hfun_eq]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : z₀ j ≤ z₀ j + r)]
  have hline_lip : LipschitzOnWith K (fun s : ℝ ↦ g (j.insertNth s u)) (uIcc (z₀ j) (z₀ j + r)) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun s hs t ht ↦ by
      have hins (a : ℝ) (ha : a ∈ uIcc (z₀ j) (z₀ j + r)) : j.insertNth a u ∈ Metric.ball z₀ R :=
        Metric.mem_ball.2 <| (dist_eq_norm _ _).trans_lt <|
          (norm_insertNth_sub_le hr.le j
            (uIcc_of_le (by linarith : z₀ j ≤ z₀ j + r) ▸ ha) hu).trans_lt hrR
      refine (hg.dist_le_mul _ (hins s hs) _ (hins t ht)).trans
        (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      rw [dist_eq_norm]; exact (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun i ↦ by
        induction i using j.succAboveCases with
        | x => simp [Real.dist_eq, Real.norm_eq_abs]
        | p m => simp
  exact hline_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub

private lemma cube_ftc_bound {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : (Fin (n + 1) → ℝ) → W} {K : ℝ≥0} {z₀ : Fin (n + 1) → ℝ}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hf : LipschitzOnWith K f (Metric.ball z₀ R))
    (T : (Fin (n + 1) → ℝ) →L[ℝ] W) (Λ : ((Fin (n + 1) → ℝ) →L[ℝ] W) →L[ℝ] ℝ)
    {c η : ℝ} (hface : ∀ (j : Fin (n + 1)) (u : Fin n → ℝ),
      u ∈ (univ.pi fun i ↦ Icc (z₀ (j.succAbove i)) (z₀ (j.succAbove i) + r)) →
      ‖f (j.insertNth (α := fun _ ↦ ℝ) (z₀ j + r) u) - f (j.insertNth (α := fun _ ↦ ℝ) (z₀ j) u) -
        r • T (Pi.single j 1)‖ ≤ η * r)
    (hae : ∀ᵐ v ∂(volume.restrict (univ.pi fun i ↦ Icc (z₀ i) (z₀ i + r))),
      DifferentiableAt ℝ f v ∧ Λ (fderiv ℝ f v) ≤ c) :
    Λ T - (∑ j : Fin (n + 1), ‖coordDualComponent Λ j‖) * η ≤ c := by
  let Q : Set (Fin (n + 1) → ℝ) := univ.pi fun i ↦ Icc (z₀ i) (z₀ i + r)
  have hQ_fin : volume Q < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hQ_pos : 0 < volume.real Q := volume_real_cube_pos z₀ hr
  let φ (j : Fin (n + 1)) : W →L[ℝ] ℝ := coordDualComponent Λ j
  let dj (j : Fin (n + 1)) (v : Fin (n + 1) → ℝ) : ℝ :=
    deriv (fun t ↦ (φ j ∘ f) (Function.update v j t)) (v j)
  have hcube (j : Fin (n + 1)) :=
    setIntegral_partialDeriv_cube_pi hr hrR ((φ j).lipschitzWith.comp_lipschitzOnWith hf) j
  have hj_lb (j : Fin (n + 1)) :
      (φ j (T (Pi.single j 1)) - ‖φ j‖ * η) * volume.real Q ≤ ∫ v in Q, dj j v := by
    obtain ⟨_, hvol_j, hint_j⟩ := hcube j
    let Q' : Set (Fin n → ℝ) := univ.pi fun i ↦ Icc (z₀ (j.succAbove i)) (z₀ (j.succAbove i) + r)
    have hpw : ∀ u ∈ Q', r * φ j (T (Pi.single j 1)) - ‖φ j‖ * η * r ≤
        (φ j ∘ f) (j.insertNth (z₀ j + r) u) - (φ j ∘ f) (j.insertNth (z₀ j) u) := fun u hu ↦ by
      have hbd : |φ j (f (j.insertNth (z₀ j + r) u)) - φ j (f (j.insertNth (z₀ j) u)) -
          r * φ j (T (Pi.single j 1))| ≤ ‖φ j‖ * (η * r) := by
        rw [show φ j (f (j.insertNth (z₀ j + r) u)) - φ j (f (j.insertNth (z₀ j) u)) -
            r * φ j (T (Pi.single j 1)) =
            φ j (f (j.insertNth (z₀ j + r) u) - f (j.insertNth (z₀ j) u) -
              r • T (Pi.single j 1)) by simp [map_sub, map_smul], ← Real.norm_eq_abs]
        exact ((φ j).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hface j u hu) (norm_nonneg _))
      dsimp only [Function.comp_apply]; linarith [(abs_le.1 hbd).1]
    have hcont_ins (s : ℝ) : Continuous (j.insertNth (α := fun _ ↦ ℝ) s) :=
      continuous_pi fun i ↦ by
        induction i using j.succAboveCases with
        | x => simpa using continuous_const
        | p m => simpa using continuous_apply m
    have hmaps (s : ℝ) (hs : s ∈ Icc (z₀ j) (z₀ j + r)) :
        MapsTo (j.insertNth (α := fun _ ↦ ℝ) s) Q' (Metric.ball z₀ R) := fun u hu ↦
      Metric.mem_ball.2 <| (dist_eq_norm _ _).trans_lt <|
        (norm_insertNth_sub_le hr.le j hs hu).trans_lt hrR
    have hface_int : IntegrableOn (fun u ↦ (φ j ∘ f) (j.insertNth (z₀ j + r) u) -
        (φ j ∘ f) (j.insertNth (z₀ j) u)) Q' volume :=
      (((φ j).continuous.comp_continuousOn
          (hf.continuousOn.comp (hcont_ins _).continuousOn (hmaps _ ⟨by linarith, le_rfl⟩))).sub
        ((φ j).continuous.comp_continuousOn
          (hf.continuousOn.comp (hcont_ins _).continuousOn (hmaps _ ⟨le_rfl, by linarith⟩))))
        |>.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hle := setIntegral_mono_on (integrableOn_const
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne) hface_int
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hpw
    rw [setIntegral_const, smul_eq_mul] at hle
    rw [hint_j, show (φ j (T (Pi.single j 1)) - ‖φ j‖ * η) * volume.real Q =
      volume.real Q' * (r * φ j (T (Pi.single j 1)) - ‖φ j‖ * η * r) by rw [hvol_j]; ring]
    exact hle
  have hsum_lb : (Λ T - (∑ j, ‖φ j‖) * η) * volume.real Q ≤
      ∫ v in Q, ∑ j : Fin (n + 1), dj j v := by
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hcube j).1,
      show (Λ T - (∑ j, ‖φ j‖) * η) * volume.real Q =
        ∑ j : Fin (n + 1), (φ j (T (Pi.single j 1)) - ‖φ j‖ * η) * volume.real Q by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← apply_eq_sum_coordDualComponent Λ T,
          ← Finset.sum_mul]]
    exact Finset.sum_le_sum fun j _ ↦ hj_lb j
  have hae_ub : ∀ᵐ v ∂(volume.restrict Q), ∑ j : Fin (n + 1), dj j v ≤ c := by
    filter_upwards [hae] with v ⟨hvd, hvΛ⟩
    have hval (j : Fin (n + 1)) : dj j v = φ j (fderiv ℝ f v (Pi.single j 1)) :=
      ((φ j).hasFDerivAt.comp_hasDerivAt (v j)
        ((by simpa [Function.update_eq_self] using hvd.hasFDerivAt :
          HasFDerivAt f (fderiv ℝ f v) (Function.update v j (v j))).comp_hasDerivAt (v j)
            (hasDerivAt_update_self_pi v j))).deriv
    simp_rw [hval]; rw [← apply_eq_sum_coordDualComponent Λ (fderiv ℝ f v)]; exact hvΛ
  have hsum_ub : ∫ v in Q, (∑ j : Fin (n + 1), dj j v) ≤ c * volume.real Q := by
    have h1 := MeasureTheory.integral_mono_ae
      (MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hcube j).1)
      (integrableOn_const hQ_fin.ne) hae_ub
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  exact le_of_mul_le_mul_right (hsum_lb.trans hsum_ub) hQ_pos

private lemma clarkeJacobian_subset_convexHull_avoid_pi {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : (Fin (n + 1) → ℝ) → F} {S : Set (Fin (n + 1) → ℝ)} (hS : volume S = 0)
    {x : Fin (n + 1) → ℝ} (hG : LocallyLipschitzAt G x) :
    clarkeJacobian G x ⊆ convexHull ℝ (bouligandJacobianAvoid G S x) := by
  obtain ⟨K, R, hR, hlip⟩ := hG.exists_ball_lipschitzOnWith
  have hB_cpt : IsCompact (bouligandJacobianAvoid G S x) := by
    refine (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset
      (isSeqClosed_iff_isClosed.1 fun Ms M hMs hM ↦ ?_) fun M ⟨u, hux, hud, huf⟩ ↦
      mem_cb0 (norm_le_of_mem_bouligandJacobian (Metric.ball_mem_nhds x hR) hlip
        ⟨u, hux, fun k ↦ (hud k).2, huf⟩)
    choose y hyS hyd hyx hyf using fun k : ℕ ↦ show ∃ y, y ∉ S ∧ DifferentiableAt ℝ G y ∧
        dist y x < ((k : ℝ) + 1)⁻¹ ∧ dist (fderiv ℝ G y) (Ms k) < ((k : ℝ) + 1)⁻¹ by
      obtain ⟨u, hux, hud, huf⟩ := hMs k
      have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨m, hm1, hm2⟩ := ((hux.eventually (Metric.ball_mem_nhds x hkpos)).and
        (huf.eventually (Metric.ball_mem_nhds (Ms k) hkpos))).exists
      exact ⟨u m, (hud m).1, (hud m).2, Metric.mem_ball.1 hm1, Metric.mem_ball.1 hm2⟩
    exact ⟨y, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hyx k).le) tendsto_inv_add_one), fun k ↦ ⟨hyS k, hyd k⟩,
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (dist_triangle _ (Ms k) M).trans (add_le_add (hyf k).le le_rfl))
        (by simpa using tendsto_inv_add_one.add (tendsto_iff_dist_tendsto_zero.1 hM)))⟩
  rw [clarkeJacobian_def]; refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro M hM; by_contra hnot
  obtain ⟨Λ, c₀, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hB_cpt.convexHull.isClosed hnot
  let c : ℝ := (c₀ + Λ M) / 2
  have hc_gt : c₀ < c := by dsimp [c]; linarith
  have hc_lt : c < Λ M := by dsimp [c]; linarith
  have hδ_ex : ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball x δ, z ∉ S → DifferentiableAt ℝ G z →
      Λ (fderiv ℝ G z) ≤ c := by
    by_contra hno; push Not at hno
    let δn (k : ℕ) : ℝ := min (R / 2) ((k : ℝ) + 1)⁻¹
    choose z hzb hzS hzd hzgt using fun k : ℕ ↦ hno (δn k) (lt_min (half_pos hR) (by positivity))
    have hz_lim : Tendsto z atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (Metric.mem_ball.1 (hzb k)).le.trans (min_le_right _ _)) tendsto_inv_add_one
    obtain ⟨A, _, φ, hφ, hA_lim⟩ := (isCompact_closedBall (0 : (Fin (n + 1) → ℝ) →L[ℝ] F)
        (K : ℝ)).tendsto_subseq fun k ↦ mem_cb0 <| norm_fderiv_le_of_lipschitzOn ℝ
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball
        ((min_le_left _ _).trans (half_le_self hR.le)) (hzb k))) hlip
    have hA_in : A ∈ bouligandJacobianAvoid G S x :=
      ⟨z ∘ φ, hz_lim.comp hφ.tendsto_atTop, fun k ↦ ⟨hzS (φ k), hzd (φ k)⟩, hA_lim⟩
    exact (hlt A (subset_convexHull ℝ _ hA_in)).not_ge <| hc_gt.le.trans <|
      ge_of_tendsto ((Λ.continuous.tendsto A).comp hA_lim) (.of_forall fun k ↦ (hzgt (φ k)).le)
  obtain ⟨δ, hδ, hδ_le⟩ := hδ_ex; obtain ⟨u, hux, hud, huf⟩ := hM
  obtain ⟨k, hk_b, hk_Λ⟩ :=
    ((hux.eventually (Metric.ball_mem_nhds x (lt_min (half_pos hR) (half_pos hδ)))).and
      (((Λ.continuous.tendsto M).comp huf).eventually (Ioi_mem_nhds hc_lt))).exists
  let z₀ := u k; let T := fderiv ℝ G z₀; change c < Λ T at hk_Λ
  let Csum : ℝ := ∑ j : Fin (n + 1), ‖coordDualComponent Λ j‖
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let ε : ℝ := (Λ T - c) / (2 * (Csum + 1))
  have hε_pos : 0 < ε := div_pos (sub_pos.2 hk_Λ) (by positivity)
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.1
    ((Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 (hud k).hasFDerivAt))
      (half_pos hε_pos))
  let R' : ℝ := min (R / 2) (δ / 2); have hR'_pos : 0 < R' := lt_min (half_pos hR) (half_pos hδ)
  let r : ℝ := min (R' / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hR'_pos) (half_pos hr₀)
  have hrR' : r < R' := (min_le_left _ _).trans_lt (half_lt_self hR'_pos)
  have hball_sub : Metric.ball z₀ R' ⊆ Metric.ball x R := fun y hy ↦ Metric.mem_ball.2 <|
    (dist_triangle y z₀ x).trans_lt <| (add_lt_add (Metric.mem_ball.1 hy)
      (Metric.mem_ball.1 hk_b)).trans_le (by linarith [min_le_left (R / 2) (δ / 2)])
  have hball_δ : Metric.ball z₀ R' ⊆ Metric.ball x δ := fun y hy ↦ Metric.mem_ball.2 <|
    (dist_triangle y z₀ x).trans_lt <| (add_lt_add (Metric.mem_ball.1 hy)
      (Metric.mem_ball.1 hk_b)).trans_le (by linarith [min_le_right (R / 2) (δ / 2)])
  have hface : ∀ (j : Fin (n + 1)) (u' : Fin n → ℝ),
      u' ∈ (univ.pi fun i ↦ Icc (z₀ (j.succAbove i)) (z₀ (j.succAbove i) + r)) →
      ‖G (j.insertNth (α := fun _ ↦ ℝ) (z₀ j + r) u') -
        G (j.insertNth (α := fun _ ↦ ℝ) (z₀ j) u') - r • T (Pi.single j 1)‖ ≤ ε * r :=
    fun j u' hu' ↦ by
      let z₁ := j.insertNth (α := fun _ ↦ ℝ) (z₀ j + r) u'
      let z₂ := j.insertNth (α := fun _ ↦ ℝ) (z₀ j) u'
      have hz₁ := norm_insertNth_sub_le hr_pos.le j ⟨by linarith, le_rfl⟩ hu'
      have hz₂ := norm_insertNth_sub_le hr_pos.le j ⟨le_rfl, by linarith⟩ hu'
      have hrem (z : Fin (n + 1) → ℝ) (hz : ‖z - z₀‖ ≤ r) :
          ‖G z - G z₀ - T (z - z₀)‖ ≤ ε / 2 * r :=
        (hr₀_ball (Metric.mem_ball.2 <| (dist_eq_norm _ _).trans_lt
          (hz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀))))).trans
          (mul_le_mul_of_nonneg_left hz (half_pos hε_pos).le)
      rw [show G z₁ - G z₂ - r • T (Pi.single j 1) =
        (G z₁ - G z₀ - T (z₁ - z₀)) - (G z₂ - G z₀ - T (z₂ - z₀)) by
        rw [← map_smul, ← insertNth_sub_eq_smul z₀ r j u',
          show z₁ - z₂ = (z₁ - z₀) - (z₂ - z₀) by abel, map_sub]; abel]
      exact (norm_sub_le _ _).trans (by linarith [hrem z₁ hz₁, hrem z₂ hz₂])
  have hae : ∀ᵐ v ∂(volume.restrict (univ.pi fun i ↦ Icc (z₀ i) (z₀ i + r))),
      DifferentiableAt ℝ G v ∧ Λ (fderiv ℝ G v) ≤ c := by
    have hae_diff := LocallyLipschitzOn.ae_differentiableAt_of_mem (μ := volume)
      (fun _ hz ↦ ⟨K, Metric.ball z₀ R', nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz),
        hlip.mono hball_sub⟩) Metric.isOpen_ball
    have hae_notS : ∀ᵐ v ∂(volume : Measure (Fin (n + 1) → ℝ)), v ∉ S :=
      ae_iff.2 (by simpa using hS)
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      ae_restrict_of_ae hae_diff, ae_restrict_of_ae hae_notS] with v hvQ hd hvS
    have hv_b : v ∈ Metric.ball z₀ R' := Metric.mem_ball.2 <|
      (dist_eq_norm _ _).trans_lt ((norm_sub_le_r_of_mem_cube hr_pos.le hvQ).trans_lt hrR')
    exact ⟨hd hv_b, hδ_le v (hball_δ hv_b) hvS (hd hv_b)⟩
  have hbound := cube_ftc_bound hr_pos hrR' (hlip.mono hball_sub) T Λ hface hae
  have hstrict : Csum * ε < Λ T - c := by
    dsimp [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.2 hk_Λ]
  linarith

private lemma clarkeJacobian_subset_convexHull_avoid {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [Measure.IsAddHaarMeasure μ] {G : E → F} {S : Set E} (hS : μ S = 0) {x : E}
    (hG : LocallyLipschitzAt G x) :
    clarkeJacobian G x ⊆ convexHull ℝ (bouligandJacobianAvoid G S x) := by
  cases hdim : Module.finrank ℝ E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.1 hdim
    have hS_empty : S = ∅ := eq_empty_of_forall_notMem fun y hy ↦
      (isOpen_univ.measure_pos μ ⟨y, mem_univ y⟩).ne'
        (measure_mono_null (fun z _ ↦ Subsingleton.elim z y ▸ hy) hS)
    have hd : DifferentiableAt ℝ G x :=
      ((hasFDerivAt_iff_isLittleO_nhds_zero (f' := (0 : E →L[ℝ] F))).2 <|
        Asymptotics.isLittleO_iff.2 fun ε _ ↦
          .of_forall fun h ↦ by rw [Subsingleton.elim h 0]; simp).differentiableAt
    intro M _
    have hM0 : M = fderiv ℝ G x := by ext v; rw [Subsingleton.elim v 0, map_zero, map_zero]
    exact hM0 ▸ subset_convexHull ℝ _ ⟨fun _ ↦ x, tendsto_const_nhds,
      fun _ ↦ ⟨by simp [hS_empty], hd⟩, tendsto_const_nhds⟩
  | succ n =>
    let e : (Fin (n + 1) → ℝ) ≃L[ℝ] E :=
      (LinearEquiv.ofFinrankEq (Fin (n + 1) → ℝ) E (by simp [hdim])).toContinuousLinearEquiv
    have hS_vol : volume (e ⁻¹' S) = 0 := by
      have : Measure.IsAddHaarMeasure (μ.map e.symm) := e.symm.isAddHaarMeasure_map μ
      have hμ_pre : (μ.map e.symm) (e ⁻¹' S) = 0 := by
        have hme := e.symm.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) (e ⁻¹' S)
        have hpre : e.symm.toHomeomorph.toMeasurableEquiv ⁻¹' (e ⁻¹' S) = S := by
          ext z; simp [Homeomorph.toMeasurableEquiv]
        simpa [hpre, Homeomorph.toMeasurableEquiv] using hme.trans (by simpa [hpre] using hS)
      exact Measure.absolutelyContinuous_isAddHaarMeasure volume (μ.map e.symm) hμ_pre
    have hsub := clarkeJacobian_subset_convexHull_avoid_pi hS_vol
      ((by simpa using hG : LocallyLipschitzAt G (e (e.symm x))).comp
        (e.toContinuousLinearMap.lipschitzWith.locallyLipschitzAt (e.symm x)))
    intro M hM
    have hMe : M.comp e.toContinuousLinearMap ∈ clarkeJacobian (G ∘ e) (e.symm x) := by
      rw [clarkeJacobian_comp_equiv_right]; exact ⟨M, by simpa using hM, rfl⟩
    let φ : ((Fin (n + 1) → ℝ) →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] F) :=
      ((ContinuousLinearMap.compL ℝ E (Fin (n + 1) → ℝ) F).flip
        e.symm.toContinuousLinearMap).toLinearMap
    rw [show M = φ (M.comp e.toContinuousLinearMap) by ext v; simp [φ]]
    refine (φ.image_convexHull _ ▸ mem_image_of_mem φ (hsub hMe)) |> convexHull_mono ?_
    rintro _ ⟨N, ⟨u, hux, hud, huf⟩, rfl⟩
    have hudG (k : ℕ) : DifferentiableAt ℝ G (e (u k)) := by
      have hEq : G = (G ∘ e) ∘ e.symm := by ext y; simp
      rw [hEq]; exact (by simpa using (hud k).2 :
        DifferentiableAt ℝ (G ∘ e) (e.symm (e (u k)))).comp _ e.symm.differentiableAt
    exact ⟨fun k ↦ e (u k), by simpa [Function.comp_def] using
        (e.continuous.tendsto (e.symm x)).comp hux, fun k ↦ ⟨(hud k).1, hudG k⟩,
      (((ContinuousLinearMap.compL ℝ E (Fin (n + 1) → ℝ) F).flip
        e.symm.toContinuousLinearMap).continuous.tendsto N |>.comp huf).congr fun k ↦ by
          change (fderiv ℝ (G ∘ e) (u k)).comp e.symm.toContinuousLinearMap = _
          rw [((hudG k).hasFDerivAt.comp (u k) e.hasFDerivAt).fderiv]; ext v; simp⟩

/-! ### Sum Rule and Full Finite-Dimensional Chain Rule -/

section SumAndChain
variable {E F G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Finite-dimensional sum rule for Clarke generalized Jacobians:
`clarkeJacobian (F + G) x ⊆ clarkeJacobian F x + clarkeJacobian G x`. -/
theorem LocallyLipschitzAt.clarkeJacobian_add_subset {F₁ G₁ : E → F} {x : E}
    (hF : LocallyLipschitzAt F₁ x) (hG : LocallyLipschitzAt G₁ x) :
    clarkeJacobian (F₁ + G₁) x ⊆ clarkeJacobian F₁ x + clarkeJacobian G₁ x := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
  obtain ⟨KF, rF, hrF, hlipF⟩ := hF.exists_ball_lipschitzOnWith
  obtain ⟨KG, rG, hrG, hlipG⟩ := hG.exists_ball_lipschitzOnWith
  let r := min rF rG; have hr : 0 < r := lt_min hrF hrG
  let S : Set E := {z ∈ Metric.ball x r | ¬ DifferentiableAt ℝ F₁ z} ∪
    {z ∈ Metric.ball x r | ¬ DifferentiableAt ℝ G₁ z}
  have hS : μ S = 0 := measure_union_null
    (measure_not_diff_eq_zero_ball (μ := μ)
      (hlipF.mono (Metric.ball_subset_ball (min_le_left _ _))))
    (measure_not_diff_eq_zero_ball (μ := μ)
      (hlipG.mono (Metric.ball_subset_ball (min_le_right _ _))))
  refine (clarkeJacobian_subset_convexHull_avoid (μ := μ) hS (hF.add hG)).trans
    (convexHull_min ?_ ((convex_clarkeJacobian F₁ x).add (convex_clarkeJacobian G₁ x)))
  rintro M ⟨u, hux, hud, huf⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hux.eventually (Metric.ball_mem_nhds x (half_pos hr)))
  have hball (k : ℕ) : u (k + N) ∈ Metric.ball x r :=
    Metric.ball_subset_ball (half_le_self hr.le) (hN (k + N) (Nat.le_add_left N k))
  have hdF (k : ℕ) : DifferentiableAt ℝ F₁ (u (k + N)) :=
    by_contra fun hnd ↦ (hud (k + N)).1 (.inl ⟨hball k, hnd⟩)
  have hdG (k : ℕ) : DifferentiableAt ℝ G₁ (u (k + N)) :=
    by_contra fun hnd ↦ (hud (k + N)).1 (.inr ⟨hball k, hnd⟩)
  obtain ⟨⟨A, B⟩, _, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : E →L[ℝ] F) (KF : ℝ)).prod
    (isCompact_closedBall (0 : E →L[ℝ] F) (KG : ℝ))).tendsto_subseq
      (x := fun k ↦ (fderiv ℝ F₁ (u (k + N)), fderiv ℝ G₁ (u (k + N)))) fun k ↦
      ⟨mem_cb0 <| norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (min_le_left _ _) (hball k))) hlipF,
       mem_cb0 <| norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (min_le_right _ _) (hball k))) hlipG⟩
  have hu_sub := (hux.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
  have hA_lim := (continuous_fst.tendsto _).comp hlim
  have hB_lim := (continuous_snd.tendsto _).comp hlim
  have hM_eq : A + B = M := tendsto_nhds_unique
    ((hA_lim.add hB_lim).congr fun k ↦ (fderiv_add (hdF (φ k)) (hdG (φ k))).symm)
    ((huf.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)
  exact ⟨A, bouligandJacobian_subset_clarkeJacobian F₁ x ⟨_, hu_sub, fun k ↦ hdF (φ k), hA_lim⟩,
    B, bouligandJacobian_subset_clarkeJacobian G₁ x ⟨_, hu_sub, fun k ↦ hdG (φ k), hB_lim⟩, hM_eq⟩

/-- Exact finite-dimensional Clarke generalized Jacobian sum rule when the right summand is
strictly Fréchet differentiable at `x`. -/
theorem _root_.HasStrictFDerivAt.clarkeJacobian_add_right {F₁ G₁ : E → F} {L : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G₁ L x) (hF : LocallyLipschitzAt F₁ x) :
    clarkeJacobian (fun z ↦ F₁ z + G₁ z) x = (fun M ↦ M + L) '' clarkeJacobian F₁ x := by
  have hFG : (fun z ↦ F₁ z + G₁ z) = F₁ + G₁ := rfl
  rw [hFG]; refine subset_antisymm ?_ ?_
  · intro M hM
    obtain ⟨A, hA, B, hB, rfl⟩ := hF.clarkeJacobian_add_subset hG.locallyLipschitzAt hM
    rw [hG.clarkeJacobian_eq_singleton, mem_singleton_iff] at hB
    exact ⟨A, hA, by simp [hB]⟩
  · rintro _ ⟨M, hM, rfl⟩
    have hF_eq : F₁ = (F₁ + G₁) + (-G₁) := by ext z; simp
    obtain ⟨A, hA, B, hB, hAB⟩ := (hF.add hG.locallyLipschitzAt).clarkeJacobian_add_subset
      hG.neg.locallyLipschitzAt (hF_eq ▸ hM)
    rw [hG.neg.clarkeJacobian_eq_singleton, mem_singleton_iff] at hB
    have hA_eq : A = M + L := by
      change A + B = M at hAB; rw [hB] at hAB; rw [← hAB]; abel
    change M + L ∈ clarkeJacobian (F₁ + G₁) x; exact hA_eq ▸ hA

/-- Exact finite-dimensional Clarke generalized Jacobian sum rule when the right summand is $C^1$
at `x`. -/
theorem _root_.ContDiffAt.clarkeJacobian_add_right {F₁ G₁ : E → F} {x : E}
    (hG : ContDiffAt ℝ 1 G₁ x) (hF : LocallyLipschitzAt F₁ x) :
    clarkeJacobian (fun z ↦ F₁ z + G₁ z) x =
      (fun M ↦ M + fderiv ℝ G₁ x) '' clarkeJacobian F₁ x :=
  (hG.hasStrictFDerivAt_fderiv one_ne_zero).clarkeJacobian_add_right hF

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ W] in
private lemma hasFDerivAt_comp_range_factor {Φ : E → G} {Ψ : G → W} {z : E} {K : ℝ≥0} {s : Set G}
    (hΦ : DifferentiableAt ℝ Φ z) (hΨΦ : DifferentiableAt ℝ (Ψ ∘ Φ) z)
    (hs : s ∈ 𝓝 (Φ z)) (hLip : LipschitzOnWith K Ψ s) :
    ∃ T : ↥(LinearMap.range (fderiv ℝ Φ z : E →ₗ[ℝ] G)) →L[ℝ] W,
      HasFDerivAt (fun v : ↥(LinearMap.range (fderiv ℝ Φ z : E →ₗ[ℝ] G)) ↦ Ψ (Φ z + v.1)) T 0 ∧
      ∀ u : E, fderiv ℝ (Ψ ∘ Φ) z u = T ⟨fderiv ℝ Φ z u, ⟨u, rfl⟩⟩ := by
  let L := fderiv ℝ Φ z; let B := fderiv ℝ (Ψ ∘ Φ) z
  obtain ⟨S₀, hS₀⟩ := LinearMap.exists_rightInverse_of_surjective
    (L : E →ₗ[ℝ] G).rangeRestrict (LinearMap.range_rangeRestrict _)
  let S : ↥(LinearMap.range (L : E →ₗ[ℝ] G)) →L[ℝ] E := S₀.toContinuousLinearMap
  have hLS (v) : L (S v) = v.1 := congr_arg Subtype.val (LinearMap.congr_fun hS₀ v)
  have hΦ_o := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hΦ.hasFDerivAt)
  have hB_o := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hΨΦ.hasFDerivAt)
  have hker (u : E) (hu : L u = 0) : B u = 0 := by
    by_contra hBu_ne
    have hBu_pos : 0 < ‖B u‖ := norm_pos_iff.2 hBu_ne
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 fun h0 ↦ hBu_ne (by simp [h0])
    let ε : ℝ := ‖B u‖ / (4 * (((K : ℝ) + 1) * ‖u‖))
    have hγ0 : Tendsto (fun t : ℝ ↦ t • u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const u)
    have hc : Tendsto (fun t : ℝ ↦ Φ (z + t • u)) (𝓝[>] (0 : ℝ)) (𝓝 (Φ z)) :=
      hΦ.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hγ0)
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_pos, ht1, ht2, hts⟩ := (hpos_ev.and
      ((hγ0.eventually (hΦ_o (by positivity : 0 < ε))).and
        ((hγ0.eventually (hB_o (by positivity : 0 < ‖B u‖ / (4 * ‖u‖)))).and
          (hc.eventually hs)))).exists
    have ht1' : ‖Φ (z + t • u) - Φ z‖ ≤ ε * (t * ‖u‖) := by
      change ‖Φ (z + t • u) - Φ z - L (t • u)‖ ≤ ε * ‖t • u‖ at ht1
      simpa only [map_smul, hu, smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le]
        using ht1
    have ht2' : ‖Ψ (Φ (z + t • u)) - Ψ (Φ z) - t • B u‖ ≤ t * (‖B u‖ / 4) :=
      (by simpa only [map_smul, Function.comp_apply, norm_smul, Real.norm_of_nonneg ht_pos.le]
        using ht2 : ‖Ψ (Φ (z + t • u)) - Ψ (Φ z) - t • B u‖ ≤
          ‖B u‖ / (4 * ‖u‖) * (t * ‖u‖)).trans_eq (by field_simp [hu_pos.ne'])
    have hle1 : ‖Ψ (Φ (z + t • u)) - Ψ (Φ z)‖ ≤ t * (‖B u‖ / 4) :=
      ((by simpa [dist_eq_norm] using hLip.dist_le_mul _ hts _ (mem_of_mem_nhds hs) :
          ‖Ψ (Φ (z + t • u)) - Ψ (Φ z)‖ ≤ (K : ℝ) * ‖Φ (z + t • u) - Φ z‖).trans
        (mul_le_mul (le_add_of_nonneg_right zero_le_one : (K : ℝ) ≤ (K : ℝ) + 1) ht1'
          (norm_nonneg _) (by positivity))).trans_eq
        (by dsimp [ε]; field_simp [show (K : ℝ) + 1 ≠ 0 by positivity, hu_pos.ne'])
    have htri := norm_sub_le (Ψ (Φ (z + t • u)) - Ψ (Φ z))
      (Ψ (Φ (z + t • u)) - Ψ (Φ z) - t • B u)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
    nlinarith [htri.trans (add_le_add hle1 ht2'), mul_pos ht_pos hBu_pos]
  refine ⟨B.comp S, ?_, fun u ↦ by
    simpa [map_sub, sub_eq_zero] using
      hker (u - S ⟨L u, ⟨u, rfl⟩⟩) (by rw [map_sub, hLS, sub_self])⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  have hS0 : Tendsto S (𝓝 0) (𝓝 0) := by simpa using S.continuous.tendsto 0
  have hc1 : ContinuousAt (fun v : ↥(LinearMap.range (L : E →ₗ[ℝ] G)) ↦ Φ z + v.1) 0 :=
    (continuous_const.add continuous_subtype_val).continuousAt
  have hc2 : ContinuousAt (fun v : ↥(LinearMap.range (L : E →ₗ[ℝ] G)) ↦ Φ (z + S v)) 0 :=
    (by simpa using hΦ.continuousAt : ContinuousAt Φ _).comp
      (continuous_const.add S.continuous).continuousAt
  filter_upwards [hS0.eventually (hΦ_o (by positivity : 0 < ε / (2 * ((K : ℝ) + 1) * (‖S‖ + 1)))),
    hS0.eventually (hB_o (by positivity : 0 < ε / (2 * (‖S‖ + 1)))),
    hc1 (by simpa using hs), hc2 (by simpa using hs)] with v hv1 hv2 hvs1 hvs2
  change ‖Φ (z + S v) - Φ z - L (S v)‖ ≤ _ at hv1; rw [hLS v] at hv1
  change ‖Ψ (Φ (z + S v)) - Ψ (Φ z) - B (S v)‖ ≤ _ at hv2
  simp only [zero_add, ZeroMemClass.coe_zero, add_zero, ContinuousLinearMap.comp_apply]
  have hSv : ‖S v‖ ≤ (‖S‖ + 1) * ‖v‖ :=
    (S.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  have hLip_step : ‖Ψ (Φ z + v.1) - Ψ (Φ (z + S v))‖ ≤ (K : ℝ) * ‖Φ (z + S v) - Φ z - v.1‖ := by
    have h1 := hLip.dist_le_mul _ hvs1 _ hvs2
    rw [dist_eq_norm, dist_eq_norm,
      show Φ z + v.1 - Φ (z + S v) = -(Φ (z + S v) - Φ z - v.1) by abel, norm_neg] at h1
    exact h1
  have hb1 : ‖Ψ (Φ z + v.1) - Ψ (Φ (z + S v))‖ ≤ ε / 2 * ‖v‖ := by
    calc ‖Ψ (Φ z + v.1) - Ψ (Φ (z + S v))‖
        ≤ ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1) * (‖S‖ + 1)) * ‖S v‖) :=
          hLip_step.trans
            (mul_le_mul (by linarith [K.coe_nonneg]) hv1 (norm_nonneg _) (by positivity))
      _ ≤ ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1) * (‖S‖ + 1)) * ((‖S‖ + 1) * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSv (by positivity)) (by positivity)
      _ = ε / 2 * ‖v‖ := by
          field_simp [show (K : ℝ) + 1 ≠ 0 by positivity, show ‖S‖ + 1 ≠ 0 by positivity]
  have hb2 : ‖Ψ (Φ (z + S v)) - Ψ (Φ z) - B (S v)‖ ≤ ε / 2 * ‖v‖ :=
    (hv2.trans (mul_le_mul_of_nonneg_left hSv (by positivity))).trans_eq
      (by field_simp [show ‖S‖ + 1 ≠ 0 by positivity])
  rw [show Ψ (Φ z + v.1) - Ψ (Φ z) - B (S v) =
    (Ψ (Φ z + v.1) - Ψ (Φ (z + S v))) + (Ψ (Φ (z + S v)) - Ψ (Φ z) - B (S v)) by abel]
  linarith [norm_add_le (Ψ (Φ z + v.1) - Ψ (Φ (z + S v))) (Ψ (Φ (z + S v)) - Ψ (Φ z) - B (S v))]

private lemma fderiv_slice_mem_clarkeJacobian_fst {d k : ℕ}
    {Ψ : ((Fin d → ℝ) × (Fin k → ℝ)) → W} {K : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hLip : LipschitzOnWith K Ψ (Metric.ball 0 R))
    {T : (Fin d → ℝ) →L[ℝ] W} (hT : HasFDerivAt (fun v : Fin d → ℝ ↦ Ψ (v, 0)) T 0) :
    ∃ M₁ ∈ clarkeJacobian Ψ 0,
      M₁.comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin k → ℝ)) = T := by
  let inlCLM := ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin k → ℝ)
  let resCLM : (((Fin d → ℝ) × (Fin k → ℝ)) →L[ℝ] W) →L[ℝ] ((Fin d → ℝ) →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ (Fin d → ℝ) ((Fin d → ℝ) × (Fin k → ℝ)) W).flip inlCLM
  have hΨ_lip : LocallyLipschitzAt Ψ 0 := hLip.locallyLipschitzAt (Metric.ball_mem_nhds 0 hR)
  cases d with
  | zero =>
    obtain ⟨M₁, hM₁⟩ := hΨ_lip.nonempty_clarkeJacobian
    exact ⟨M₁, hM₁, by ext u; rw [Subsingleton.elim u 0, map_zero, map_zero]⟩
  | succ n =>
    by_contra hnot
    have hT_not : T ∉ resCLM '' clarkeJacobian Ψ 0 := fun ⟨M₁, hM₁, hEq⟩ ↦ hnot ⟨M₁, hM₁, hEq⟩
    obtain ⟨Λ, c₀, hΛ_lt, hc₀_lt⟩ := geometric_hahn_banach_closed_point
      ((convex_clarkeJacobian Ψ 0).linear_image resCLM.toLinearMap)
      (hΨ_lip.isCompact_clarkeJacobian.image resCLM.continuous).isClosed hT_not
    let c : ℝ := (c₀ + Λ T) / 2
    obtain ⟨δ₀, hδ₀, hball_U⟩ := hΨ_lip.exists_pos_ball_clarkeJacobian_subset_of_isOpen
      (isOpen_lt (Λ.continuous.comp resCLM.continuous) (continuous_const (y := c)))
      fun M hM ↦ (hΛ_lt _ ⟨M, hM, rfl⟩).trans (by dsimp [c]; linarith)
    let δ : ℝ := min δ₀ R; have hδ : 0 < δ := lt_min hδ₀ hR
    let Bbad := {p : (Fin (n + 1) → ℝ) × (Fin k → ℝ) |
      p ∈ Metric.ball 0 R ∧ ¬ DifferentiableAt ℝ Ψ p}
    have hBbad_zero : volume Bbad = 0 := by
      have : Measure.IsAddHaarMeasure (volume : Measure ((Fin (n + 1) → ℝ) × (Fin k → ℝ))) := by
        rw [Measure.volume_eq_prod]; infer_instance
      exact measure_not_diff_eq_zero_ball (μ := volume) hLip
    let Csum : ℝ := ∑ j : Fin (n + 1), ‖coordDualComponent Λ j‖
    have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    let ε : ℝ := (Λ T - c) / (4 * Csum + 1)
    have hε_pos : 0 < ε := div_pos (by dsimp [c]; linarith) (by positivity)
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.1
      ((Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hT)) hε_pos)
    let r : ℝ := min (δ / 2) (r₀ / 2); have hr : 0 < r := lt_min (half_pos hδ) (half_pos hr₀)
    have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hr_lt_R : r < R := hr_lt_δ.trans_le (min_le_right _ _)
    let ρ : ℝ := min (δ / 2) (ε * r / ((K : ℝ) + 1))
    have hρ : 0 < ρ := lt_min (half_pos hδ) (div_pos (mul_pos hε_pos hr) (by positivity))
    have hw_ex : ∃ w ∈ Metric.ball (0 : Fin k → ℝ) ρ, ∀ᵐ v : Fin (n + 1) → ℝ ∂volume,
        (v, w) ∉ Bbad := by
      have hswap : ∀ᵐ p : (Fin k → ℝ) × (Fin (n + 1) → ℝ) ∂(volume.prod volume),
          p.swap ∉ Bbad := by
        rw [ae_iff, show {p : (Fin k → ℝ) × (Fin (n + 1) → ℝ) | ¬ p.swap ∉ Bbad} =
          Prod.swap ⁻¹' Bbad by ext; simp]
        exact ((Measure.measurePreserving_swap (μ := (volume : Measure (Fin k → ℝ)))
          (ν := (volume : Measure (Fin (n + 1) → ℝ)))).measure_preimage_emb
            MeasurableEquiv.prodComm.measurableEmbedding Bbad).trans
          (by simpa [Measure.volume_eq_prod] using hBbad_zero)
      have hae_w := Measure.ae_ae_of_ae_prod hswap
      have hne : (ae ((volume : Measure (Fin k → ℝ)).restrict (Metric.ball 0 ρ))).NeBot :=
        ae_neBot.2 fun hz ↦ (Metric.measure_ball_pos volume (0 : Fin k → ℝ) hρ).ne'
          (by simpa using congr_arg (fun ν ↦ ν univ) hz)
      exact ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and
        (ae_restrict_of_ae hae_w)).exists
    obtain ⟨w, hwB, hwS⟩ := hw_ex
    have hw_δ : ‖w‖ < δ := (by simpa using hwB : ‖w‖ < ρ).trans_le
      ((min_le_left _ _).trans (half_le_self hδ.le))
    have hw_R : ‖w‖ < R := hw_δ.trans_le (min_le_right _ _)
    have hw_small : (K : ℝ) * ‖w‖ ≤ ε * r :=
      (mul_le_mul (by linarith [K.coe_nonneg])
        ((by simpa using hwB : ‖w‖ < ρ).le.trans (min_le_right _ _)) (norm_nonneg w)
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    have hLip_w : LipschitzOnWith K (fun v : Fin (n + 1) → ℝ ↦ Ψ (v, w)) (Metric.ball 0 R) :=
      fun v₁ hv₁ v₂ hv₂ ↦ (hLip (Metric.mem_ball.2 <| Prod.dist_eq.trans_lt
        (max_lt (Metric.mem_ball.1 hv₁) (by simpa using hw_R)))
        (Metric.mem_ball.2 <| Prod.dist_eq.trans_lt
          (max_lt (Metric.mem_ball.1 hv₂) (by simpa using hw_R)))).trans
        (mul_le_mul_of_nonneg_left (by simp [edist_dist, Prod.dist_eq]) (by positivity))
    have hface : ∀ (j : Fin (n + 1)) (u' : Fin n → ℝ),
        u' ∈ (univ.pi fun i ↦ Icc ((0 : Fin (n + 1) → ℝ) (j.succAbove i))
          ((0 : Fin (n + 1) → ℝ) (j.succAbove i) + r)) →
        ‖Ψ (j.insertNth (α := fun _ ↦ ℝ) ((0 : Fin (n + 1) → ℝ) j + r) u', w) -
          Ψ (j.insertNth (α := fun _ ↦ ℝ) ((0 : Fin (n + 1) → ℝ) j) u', w) -
          r • T (Pi.single j 1)‖ ≤ (4 * ε) * r := fun j u' hu' ↦ by
      let z₁ := j.insertNth (α := fun _ ↦ ℝ) ((0 : Fin (n + 1) → ℝ) j + r) u'
      let z₂ := j.insertNth (α := fun _ ↦ ℝ) ((0 : Fin (n + 1) → ℝ) j) u'
      have hz₁ : ‖z₁‖ ≤ r := by
        simpa [z₁] using norm_insertNth_sub_le hr.le j (z₀ := 0) ⟨by simp [hr.le], le_rfl⟩ hu'
      have hz₂ : ‖z₂‖ ≤ r := by
        simpa [z₂] using norm_insertNth_sub_le hr.le j (z₀ := 0) ⟨le_rfl, by simp [hr.le]⟩ hu'
      have hrem (z : Fin (n + 1) → ℝ) (hz : ‖z‖ ≤ r) : ‖Ψ (z, 0) - Ψ (0, 0) - T z‖ ≤ ε * r :=
        (by simpa using hr₀_ball (Metric.mem_ball.2 <| (dist_zero_right z).trans_lt
            (hz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀)))) :
            ‖Ψ (z, 0) - Ψ (0, 0) - T z‖ ≤ ε * ‖z‖).trans
          (mul_le_mul_of_nonneg_left hz hε_pos.le)
      have hwdiff (z : Fin (n + 1) → ℝ) (hz : ‖z‖ ≤ r) : ‖Ψ (z, w) - Ψ (z, 0)‖ ≤ ε * r := by
        have h1 := hLip.dist_le_mul (z, w)
          (Metric.mem_ball.2 <| Prod.dist_eq.trans_lt (max_lt (by simpa using hz.trans_lt hr_lt_R)
            (by simpa using hw_R)))
          (z, 0)
          (Metric.mem_ball.2 <| Prod.dist_eq.trans_lt (max_lt (by simpa using hz.trans_lt hr_lt_R)
            (by simpa using hr.trans hr_lt_R)))
        exact (by simpa [dist_eq_norm, Prod.dist_eq] using h1 :
          ‖Ψ (z, w) - Ψ (z, 0)‖ ≤ (K : ℝ) * ‖w‖).trans hw_small
      have hT_diff : T z₁ - T z₂ = r • T (Pi.single j 1) := by
        rw [← map_sub, insertNth_sub_eq_smul 0 r j u', map_smul]
      rw [show Ψ (z₁, w) - Ψ (z₂, w) - r • T (Pi.single j 1) =
        ((Ψ (z₁, w) - Ψ (z₁, 0)) - (Ψ (z₂, w) - Ψ (z₂, 0))) +
          ((Ψ (z₁, 0) - Ψ (0, 0) - T z₁) - (Ψ (z₂, 0) - Ψ (0, 0) - T z₂)) by rw [← hT_diff]; abel]
      have h1 := norm_add_le ((Ψ (z₁, w) - Ψ (z₁, 0)) - (Ψ (z₂, w) - Ψ (z₂, 0)))
        ((Ψ (z₁, 0) - Ψ (0, 0) - T z₁) - (Ψ (z₂, 0) - Ψ (0, 0) - T z₂))
      have h2 := norm_sub_le (Ψ (z₁, w) - Ψ (z₁, 0)) (Ψ (z₂, w) - Ψ (z₂, 0))
      have h3 := norm_sub_le (Ψ (z₁, 0) - Ψ (0, 0) - T z₁) (Ψ (z₂, 0) - Ψ (0, 0) - T z₂)
      linarith [hwdiff z₁ hz₁, hwdiff z₂ hz₂, hrem z₁ hz₁, hrem z₂ hz₂]
    have hae : ∀ᵐ v ∂(volume.restrict (univ.pi fun i ↦
        Icc ((0 : Fin (n + 1) → ℝ) i) ((0 : Fin (n + 1) → ℝ) i + r))),
        DifferentiableAt ℝ (fun v ↦ Ψ (v, w)) v ∧ Λ (fderiv ℝ (fun v ↦ Ψ (v, w)) v) ≤ c := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
        ae_restrict_of_ae hwS] with v hvQ hvS
      have hv_δ : ‖v‖ < δ :=
        (by simpa using norm_sub_le_r_of_mem_cube hr.le hvQ : ‖v‖ ≤ r).trans_lt hr_lt_δ
      have hvw_R : (v, w) ∈ Metric.ball (0 : (Fin (n + 1) → ℝ) × (Fin k → ℝ)) R :=
        Metric.mem_ball.2 <| Prod.dist_eq.trans_lt
          (max_lt (by simpa using hv_δ.trans_le (min_le_right _ _)) (by simpa using hw_R))
      have hvw_δ0 : (v, w) ∈ Metric.ball (0 : (Fin (n + 1) → ℝ) × (Fin k → ℝ)) δ₀ :=
        Metric.mem_ball.2 <| Prod.dist_eq.trans_lt
          (max_lt (by simpa using hv_δ.trans_le (min_le_left _ _))
            (by simpa using hw_δ.trans_le (min_le_left _ _)))
      have hvd : DifferentiableAt ℝ Ψ (v, w) := by_contra fun hnd ↦ hvS ⟨hvw_R, hnd⟩
      have hfw : HasFDerivAt (fun v' ↦ Ψ (v', w)) (resCLM (fderiv ℝ Ψ (v, w))) v := by
        have h1 := (by simpa [inlCLM] using hvd.hasFDerivAt :
            HasFDerivAt Ψ (fderiv ℝ Ψ (v, w)) ((0, w) + inlCLM v)).comp v
          ((inlCLM.hasFDerivAt (x := v)).const_add (0, w))
        simpa [inlCLM, resCLM, Function.comp_def] using h1
      exact ⟨hfw.differentiableAt, hfw.fderiv ▸ (hball_U (v, w) hvw_δ0
        (fderiv_mem_clarkeJacobian hvd)).le⟩
    have hbd := cube_ftc_bound hr hr_lt_R hLip_w T Λ hface hae
    have hstrict : Csum * (4 * ε) < Λ T - c := by
      dsimp [ε]; rw [show Csum * (4 * ((Λ T - c) / (4 * Csum + 1))) =
        (4 * Csum) * (Λ T - c) / (4 * Csum + 1) by ring, div_lt_iff₀ (by positivity)]
      nlinarith [show 0 < Λ T - c by dsimp [c]; linarith]
    linarith

private lemma exists_mem_clarkeJacobian_comp_fderiv {Φ : E → G} {Ψ : G → W} {z : E}
    (hΦ : DifferentiableAt ℝ Φ z) (hΨΦ : DifferentiableAt ℝ (Ψ ∘ Φ) z)
    (hΨ : LocallyLipschitzAt Ψ (Φ z)) :
    ∃ M₁ ∈ clarkeJacobian Ψ (Φ z), fderiv ℝ (Ψ ∘ Φ) z = M₁.comp (fderiv ℝ Φ z) := by
  obtain ⟨K, R, hR, hLip⟩ := hΨ.exists_ball_lipschitzOnWith
  obtain ⟨T, hT, hfac⟩ := hasFDerivAt_comp_range_factor hΦ hΨΦ (Metric.ball_mem_nhds (Φ z) hR) hLip
  let V : Submodule ℝ G := LinearMap.range (fderiv ℝ Φ z : E →ₗ[ℝ] G)
  obtain ⟨W', hVW⟩ := Submodule.exists_isCompl V
  let d := Module.finrank ℝ V; let k := Module.finrank ℝ W'
  let eV : (Fin d → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let eW : (Fin k → ℝ) ≃ₗ[ℝ] W' := LinearEquiv.ofFinrankEq _ _ (by simp [k])
  let e : ((Fin d → ℝ) × (Fin k → ℝ)) ≃L[ℝ] G :=
    ((eV.prodCongr eW).trans (Submodule.prodEquivOfIsCompl V W' hVW)).toContinuousLinearEquiv
  let eV_CLM : (Fin d → ℝ) →L[ℝ] V := eV.toContinuousLinearEquiv.toContinuousLinearMap
  let Ke : ℝ≥0 := ‖e.toContinuousLinearMap‖₊
  let R₀ : ℝ := R / ((Ke : ℝ) + 1); have hR₀ : 0 < R₀ := div_pos hR (by positivity)
  have hmaps : MapsTo (fun p ↦ Φ z + e p) (Metric.ball 0 R₀) (Metric.ball (Φ z) R) := fun p hp ↦ by
    rw [Metric.mem_ball, dist_self_add_left]; rw [Metric.mem_ball, dist_zero_right] at hp
    calc ‖e p‖ ≤ (Ke : ℝ) * ‖p‖ := e.toContinuousLinearMap.le_opNorm p
      _ ≤ ((Ke : ℝ) + 1) * ‖p‖ :=
          mul_le_mul_of_nonneg_right (by linarith [Ke.coe_nonneg]) (norm_nonneg p)
      _ < ((Ke : ℝ) + 1) * R₀ := mul_lt_mul_of_pos_left hp (by positivity)
      _ = R := mul_div_cancel₀ R (by positivity)
  have hLip₀ : LipschitzOnWith (K * Ke) (fun p ↦ Ψ (Φ z + e p)) (Metric.ball 0 R₀) :=
    hLip.comp ((LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact e.toContinuousLinearMap.le_opNorm (p₁ - p₂)).lipschitzOnWith) hmaps
  have hT₀ : HasFDerivAt (fun x : Fin d → ℝ ↦ Ψ (Φ z + e (x, 0))) (T.comp eV_CLM) 0 := by
    have hEq : (fun x : Fin d → ℝ ↦ Ψ (Φ z + e (x, 0))) =
        (fun v : V ↦ Ψ (Φ z + v.1)) ∘ eV_CLM := by ext x; simp [e, eV_CLM]
    rw [hEq]; exact (by simpa using hT : HasFDerivAt _ T (eV_CLM 0)).comp 0 eV_CLM.hasFDerivAt
  obtain ⟨M₀, hM₀, hM₀_eq⟩ := fderiv_slice_mem_clarkeJacobian_fst hR₀ hLip₀ hT₀
  have hΨ₀_jac : clarkeJacobian (fun p ↦ Ψ (Φ z + e p)) 0 =
      (fun M : G →L[ℝ] W ↦ M.comp e.toContinuousLinearMap) '' clarkeJacobian Ψ (Φ z) := by
    change clarkeJacobian ((fun y ↦ Ψ (Φ z + y)) ∘ e) 0 = _
    rw [clarkeJacobian_comp_equiv_right, map_zero, clarkeJacobian_comp_add_left]
  rw [hΨ₀_jac] at hM₀; obtain ⟨M₁, hM₁, rfl⟩ := hM₀
  refine ⟨M₁, hM₁, ?_⟩; ext u; rw [hfac u]
  let v : V := ⟨fderiv ℝ Φ z u, LinearMap.mem_range_self _ u⟩
  have hev := DFunLike.congr_fun hM₀_eq (eV.symm v)
  have hL : ((M₁.comp e.toContinuousLinearMap).comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin k → ℝ))) (eV.symm v) = M₁ (fderiv ℝ Φ z u) := by
    simp [e, v]
  have hR' : (T.comp eV_CLM) (eV.symm v) = T ⟨fderiv ℝ Φ z u, ⟨u, rfl⟩⟩ :=
    congr_arg T (eV.apply_symm_apply v)
  rw [hL, hR'] at hev; exact hev.symm

/-- **Finite-dimensional vector-valued Clarke generalized Jacobian chain rule** (Clarke 1990,
Theorem 2.6.6; Páles–Zeidan 2007). -/
theorem clarkeJacobian_comp_subset {F' : E → G} {H : G → W} {x : E}
    (hF : LocallyLipschitzAt F' x) (hH : LocallyLipschitzAt H (F' x)) :
    clarkeJacobian (H ∘ F') x ⊆ convexHull ℝ {T : E →L[ℝ] W |
      ∃ A ∈ clarkeJacobian H (F' x), ∃ B ∈ clarkeJacobian F' x, T = A.comp B} := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
  obtain ⟨KF, rF, hrF, hlipF⟩ := hF.exists_ball_lipschitzOnWith
  obtain ⟨KH, rH, hrH, hlipH⟩ := hH.exists_ball_lipschitzOnWith
  let S : Set E := {z ∈ Metric.ball x rF | ¬ DifferentiableAt ℝ F' z}
  have hS : μ S = 0 := measure_not_diff_eq_zero_ball (μ := μ) hlipF
  refine (clarkeJacobian_subset_convexHull_avoid (μ := μ) hS (hH.comp hF)).trans
    (convexHull_min ?_ (convex_convexHull ℝ _))
  rintro V ⟨u, hux, hud, huf⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hux.eventually (Metric.ball_mem_nhds x (half_pos hrF))).and
      ((hF.continuousAt.tendsto.comp hux).eventually (Metric.ball_mem_nhds (F' x) (half_pos hrH))))
  have hF_ball (k : ℕ) : u (k + N) ∈ Metric.ball x rF :=
    Metric.ball_subset_ball (half_le_self hrF.le) (hN (k + N) (Nat.le_add_left N k)).1
  have hH_ball (k : ℕ) : F' (u (k + N)) ∈ Metric.ball (F' x) rH :=
    Metric.ball_subset_ball (half_le_self hrH.le) (hN (k + N) (Nat.le_add_left N k)).2
  have hdF (k : ℕ) : DifferentiableAt ℝ F' (u (k + N)) :=
    by_contra fun hnd ↦ (hud (k + N)).1 ⟨hF_ball k, hnd⟩
  choose As hAs_mem hAs_eq using fun k : ℕ ↦ exists_mem_clarkeJacobian_comp_fderiv (hdF k)
    (hud (k + N)).2 (hlipH.locallyLipschitzAt (Metric.isOpen_ball.mem_nhds (hH_ball k)))
  obtain ⟨⟨A, B⟩, _, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : G →L[ℝ] W) (KH : ℝ)).prod
    (isCompact_closedBall (0 : E →L[ℝ] G) (KF : ℝ))).tendsto_subseq
      (x := fun k ↦ (As k, fderiv ℝ F' (u (k + N)))) fun k ↦
      ⟨mem_cb0 <| norm_le_of_mem_clarkeJacobian (Metric.isOpen_ball.mem_nhds (hH_ball k)) hlipH
          (hAs_mem k),
       mem_cb0 <| norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds (hF_ball k)) hlipF⟩
  have hu_sub := (hux.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
  have hA_lim := (continuous_fst.tendsto _).comp hlim
  have hB_lim := (continuous_snd.tendsto _).comp hlim
  have hV_eq : V = A.comp B := tendsto_nhds_unique
    ((huf.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)
    ((((ContinuousLinearMap.compL ℝ E G W).continuous₂.tendsto (A, B)).comp hlim).congr
      fun k ↦ (hAs_eq (φ k)).symm)
  exact subset_convexHull ℝ _ ⟨A, mem_clarkeJacobian_of_tendsto (Metric.ball_mem_nhds (F' x) hrH)
    hlipH (hF.continuousAt.tendsto.comp hu_sub) (fun k ↦ hAs_mem (φ k)) hA_lim,
    B, bouligandJacobian_subset_clarkeJacobian F' x ⟨_, hu_sub, fun k ↦ hdF (φ k), hB_lim⟩, hV_eq⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ W] in
private lemma hasStrictFDerivAt_zero_comp {F' : E → G} {R : G → W} {x : E}
    (hF : LocallyLipschitzAt F' x) (hR : HasStrictFDerivAt R (0 : G →L[ℝ] W) (F' x)) :
    HasStrictFDerivAt (R ∘ F') (0 : E →L[ℝ] W) x := by
  have hFc := hF.continuousAt.tendsto; obtain ⟨K, U, hU, hlip⟩ := hF
  rw [hasStrictFDerivAt_iff_isLittleO]; refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hFpair : Tendsto (fun p : E × E ↦ (F' p.1, F' p.2)) (𝓝 (x, x)) (𝓝 (F' x, F' x)) :=
    (hFc.comp (continuous_fst.continuousAt (x := (x, x)))).prodMk_nhds
      (hFc.comp (continuous_snd.continuousAt (x := (x, x))))
  filter_upwards [(by rw [nhds_prod_eq]; exact prod_mem_prod hU hU : U ×ˢ U ∈ 𝓝 (x, x)),
    hFpair.eventually (hR.isLittleO.bound (by positivity : 0 < c / ((K : ℝ) + 1)))] with p hp hRbd
  change ‖R (F' p.1) - R (F' p.2) - (0 : E →L[ℝ] W) (p.1 - p.2)‖ ≤ c * ‖p.1 - p.2‖
  change ‖R (F' p.1) - R (F' p.2) - (0 : G →L[ℝ] W) (F' p.1 - F' p.2)‖ ≤
    c / ((K : ℝ) + 1) * ‖F' p.1 - F' p.2‖ at hRbd
  simp only [zero_apply, sub_zero] at hRbd ⊢
  have hFd : ‖F' p.1 - F' p.2‖ ≤ (K : ℝ) * ‖p.1 - p.2‖ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul p.1 hp.1 p.2 hp.2
  calc ‖R (F' p.1) - R (F' p.2)‖ ≤ c / ((K : ℝ) + 1) * ((K : ℝ) * ‖p.1 - p.2‖) :=
        hRbd.trans (mul_le_mul_of_nonneg_left hFd (by positivity))
    _ ≤ c / ((K : ℝ) + 1) * (((K : ℝ) + 1) * ‖p.1 - p.2‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [K.coe_nonneg]) (norm_nonneg _)) (by positivity)
    _ = c * ‖p.1 - p.2‖ := by field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]

/-- Exact finite-dimensional Clarke generalized Jacobian chain rule when the outer map `H` is
strictly Fréchet differentiable at `F x`. -/
theorem _root_.HasStrictFDerivAt.clarkeJacobian_comp {F' : E → G} {H : G → W} {L : G →L[ℝ] W}
    {x : E} (hH : HasStrictFDerivAt H L (F' x)) (hF : LocallyLipschitzAt F' x) :
    clarkeJacobian (H ∘ F') x = (fun B : E →L[ℝ] G ↦ L.comp B) '' clarkeJacobian F' x := by
  let R : G → W := H - L
  have hR : HasStrictFDerivAt R (0 : G →L[ℝ] W) (F' x) := by
    simpa [R, sub_self] using hH.sub (L.hasStrictFDerivAt (x := F' x))
  have hRF : HasStrictFDerivAt (R ∘ F') (0 : E →L[ℝ] W) x := hasStrictFDerivAt_zero_comp hF hR
  have hsplit : H ∘ F' = fun z ↦ (L ∘ F') z + (R ∘ F') z := by ext z; simp [R]
  rw [hsplit, hRF.clarkeJacobian_add_right ((L.lipschitzWith.locallyLipschitzAt (F' x)).comp hF)]
  simp only [add_zero, image_id']
  refine subset_antisymm ?_ ?_
  · have hsub := clarkeJacobian_comp_subset hF (L.lipschitzWith.locallyLipschitzAt (F' x))
    rw [show {T : E →L[ℝ] W | ∃ A ∈ clarkeJacobian L (F' x), ∃ B ∈ clarkeJacobian F' x,
        T = A.comp B} = (fun B : E →L[ℝ] G ↦ L.comp B) '' clarkeJacobian F' x by
      ext; rw [clarkeJacobian_continuousLinearMap]; simp [eq_comm]] at hsub
    exact hsub.trans_eq ((convex_clarkeJacobian F' x).linear_image
      (ContinuousLinearMap.compL ℝ E G W L).toLinearMap).convexHull_eq
  · let φ : (E →L[ℝ] G) →ₗ[ℝ] (E →L[ℝ] W) := (ContinuousLinearMap.compL ℝ E G W L).toLinearMap
    change φ '' clarkeJacobian F' x ⊆ _
    rw [clarkeJacobian_def F' x, φ.image_convexHull]
    refine convexHull_min ?_ (convex_clarkeJacobian (L ∘ F') x)
    rintro _ ⟨B, ⟨u, hux, hud, huf⟩, rfl⟩
    refine bouligandJacobian_subset_clarkeJacobian (L ∘ F') x ⟨u, hux,
      fun k ↦ L.differentiableAt.comp (u k) (hud k),
      (((ContinuousLinearMap.compL ℝ E G W L).continuous.tendsto B).comp huf).congr fun k ↦
        (L.hasFDerivAt.comp (u k) (hud k).hasFDerivAt).fderiv.symm⟩

/-- Exact finite-dimensional Clarke generalized Jacobian chain rule when the outer map `H` is
$C^1$ at `F x`. -/
theorem _root_.ContDiffAt.clarkeJacobian_comp {F' : E → G} {H : G → W} {x : E}
    (hH : ContDiffAt ℝ 1 H (F' x)) (hF : LocallyLipschitzAt F' x) :
    clarkeJacobian (H ∘ F') x =
      (fun B : E →L[ℝ] G ↦ (fderiv ℝ H (F' x)).comp B) '' clarkeJacobian F' x :=
  (hH.hasStrictFDerivAt_fderiv one_ne_zero).clarkeJacobian_comp hF

end SumAndChain

end FiniteDimCalculus

/-! ### Clarke's Inverse Function Theorem (1976, Theorem 1) -/

section ClarkeInverseFunctionTheorem
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Clarke's Inverse Function Theorem (1976, Theorem 1)**: if `G : E → F` is locally Lipschitz
at `x₀` between finite-dimensional real normed spaces of equal dimension and has maximal-rank
Clarke generalized Jacobian at `x₀`, then `G` restricts to a local bi-Lipschitz homeomorphism on
some open ball `Metric.ball x₀ r` whose image covers an open ball `Metric.ball (G x₀) r'`. -/
theorem LocallyLipschitzAt.clarke_inverse_function {G : E → F} {x₀ : E}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hG : LocallyLipschitzAt G x₀) (hmax : HasMaximalRankClarkeJacobian G x₀) :
    ∃ r > (0 : ℝ), ∃ r' > (0 : ℝ), ∃ H : F → E,
      Metric.ball (G x₀) r' ⊆ G '' Metric.ball x₀ r ∧
      Set.InjOn G (Metric.ball x₀ r) ∧
      (∀ y ∈ Metric.ball (G x₀) r', H y ∈ Metric.ball x₀ r ∧ G (H y) = y) ∧
      (∀ x ∈ Metric.ball x₀ r, G x ∈ Metric.ball (G x₀) r' → H (G x) = x) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L H (Metric.ball (G x₀) r') := by
  classical
  by_cases hE : Subsingleton E
  · have : Subsingleton F := Module.finrank_zero_iff.1 (hdim ▸ Module.finrank_zero_of_subsingleton)
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ x₀,
      fun y _ ↦ ⟨x₀, Metric.mem_ball_self zero_lt_one, Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ ⟨Metric.mem_ball_self zero_lt_one, Subsingleton.elim _ _⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _,
      ⟨0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩⟩
  have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hE
  obtain ⟨K, r_lip, hr_lip, hlip⟩ := hG.exists_ball_lipschitzOnWith
  have hpoint : ∀ v ∈ Metric.sphere (0 : E) 1, ∃ (w : F →L[ℝ] ℝ) (ε δ ρ : ℝ),
      ‖w‖ = 1 ∧ 0 < ε ∧ 0 < δ ∧ 0 < ρ ∧
      ∀ u ∈ Metric.ball v ρ, ∀ y ∈ Metric.ball x₀ δ, ∀ M ∈ clarkeJacobian G y,
        ε ≤ w (M u) := fun v hv ↦ by
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
    have h0_not : (0 : F) ∉ ev '' clarkeJacobian G x₀ := by
      rintro ⟨M, hM, hMv⟩; exact hv_ne ((hmax M hM).1 (by simpa [ev] using hMv))
    obtain ⟨w₀, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point
      ((convex_clarkeJacobian G x₀).linear_image ev.toLinearMap)
      (hG.isCompact_clarkeJacobian.image ev.continuous).isClosed h0_not
    have hα_neg : α < 0 := by simpa using hgt
    let w₁ : F →L[ℝ] ℝ := -w₀
    have hw₁_gt : ∀ M ∈ clarkeJacobian G x₀, -α < w₁ (M v) := fun M hM ↦ by
      have := hlt (M v) ⟨M, hM, rfl⟩; simp only [w₁, neg_apply]; linarith
    have hw₁_pos : 0 < ‖w₁‖ := by
      obtain ⟨M₀, hM₀⟩ := hG.nonempty_clarkeJacobian
      have hpos : 0 < w₁ (M₀ v) := (neg_pos.2 hα_neg).trans (hw₁_gt M₀ hM₀)
      exact norm_pos_iff.2 fun h0 ↦ by simp [h0] at hpos
    let w : F →L[ℝ] ℝ := ‖w₁‖⁻¹ • w₁
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw₁_pos.le), inv_mul_cancel₀ hw₁_pos.ne']
    let ε : ℝ := (-α) / (2 * ‖w₁‖)
    have hε_pos : 0 < ε := div_pos (neg_pos.2 hα_neg) (by positivity)
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := hG.exists_pos_ball_clarkeJacobian_subset_of_isOpen
      (isOpen_lt continuous_const (w.continuous.comp ev.continuous)) fun M hM ↦ by
        change 2 * ε < w (M v)
        rw [show 2 * ε = (-α) / ‖w₁‖ by dsimp [ε]; field_simp [hw₁_pos.ne'],
          smul_apply, smul_eq_mul, inv_mul_eq_div]
        exact div_lt_div_of_pos_right (hw₁_gt M hM) hw₁_pos
    let δ : ℝ := min δ₀ (r_lip / 2); have hδ : 0 < δ := lt_min hδ₀ (half_pos hr_lip)
    let ρ : ℝ := ε / ((K : ℝ) + 1); have hρ : 0 < ρ := div_pos hε_pos (by positivity)
    refine ⟨w, ε, δ, ρ, hw_norm, hε_pos, hδ, hρ, fun u hu y hy M hM ↦ ?_⟩
    have hM_norm : ‖M‖ ≤ K := norm_le_of_mem_clarkeJacobian
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball
        ((min_le_right _ _).trans (half_le_self hr_lip.le)) hy)) hlip hM
    have h2ε : 2 * ε < w (M v) := hδ₀_sub y (Metric.ball_subset_ball (min_le_left _ _) hy) hM
    have herr : |w (M (u - v))| ≤ ε := by
      rw [← Real.norm_eq_abs]
      calc ‖w (M (u - v))‖ ≤ ‖w‖ * (‖M‖ * ‖u - v‖) :=
            (w.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _))
        _ ≤ 1 * ((K : ℝ) * ρ) := by
            rw [hw_norm]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul hM_norm (dist_eq_norm u v ▸ (Metric.mem_ball.1 hu).le) (norm_nonneg _)
                K.coe_nonneg) zero_le_one
        _ ≤ ((K : ℝ) + 1) * ρ := by nlinarith [hρ]
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hlin : w (M u) = w (M v) + w (M (u - v)) := by rw [map_sub, map_sub]; ring
    linarith [hlin, (abs_le.1 herr).1]
  choose wf εf δf ρf hwf_norm hεf hδf hρf hcov_pt using hpoint
  have hs_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover
    (fun v ↦ if hv : v ∈ Metric.sphere (0 : E) 1 then Metric.ball v (ρf v hv) else ∅) fun v hv ↦ by
      simp only [hv, ↓reduceDIte]; exact Metric.ball_mem_nhds v (hρf v hv)
  have ht_ne : t.Nonempty := by
    obtain ⟨u, hu⟩ := hs_ne; obtain ⟨v, hvt, _⟩ := mem_iUnion₂.1 (ht_cov hu); exact ⟨v, hvt⟩
  let ε : ℝ := t.attach.inf' (Finset.attach_nonempty_iff.2 ht_ne) fun p ↦ εf p.1 (ht_sub p.1 p.2)
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 fun p _ ↦ hεf p.1 (ht_sub p.1 p.2)
  let r : ℝ := min (r_lip / 2)
    (t.attach.inf' (Finset.attach_nonempty_iff.2 ht_ne) fun p ↦ δf p.1 (ht_sub p.1 p.2))
  have hr : 0 < r :=
    lt_min (half_pos hr_lip) ((Finset.lt_inf'_iff _).2 fun p _ ↦ hδf p.1 (ht_sub p.1 p.2))
  have hbilip : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, ε * ‖x - y‖ ≤ ‖G x - G y‖ := by
    intro x hx y hy; by_cases hxy : x = y
    · simp [hxy]
    have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
    let u : E := ‖y - x‖⁻¹ • (y - x)
    have hu_sph : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hne]
    obtain ⟨v, hvt, huv⟩ := mem_iUnion₂.1 (ht_cov hu_sph)
    have hv : v ∈ Metric.sphere (0 : E) 1 := ht_sub v hvt
    simp only [hv, ↓reduceDIte] at huv
    let w : F →L[ℝ] ℝ := wf v hv
    have hseg : ∀ z ∈ segment ℝ x y, IsLocallyLipschitzAt (w ∘ G) z := fun z hz ↦ by
      have hz_b : z ∈ Metric.ball x₀ r := (convex_ball x₀ r).segment_subset hx hy hz
      exact locallyLipschitzAt_iff_isLocallyLipschitzAt.1 <|
        (w.lipschitzWith.locallyLipschitzAt (G z)).comp
          (hlip.locallyLipschitzAt (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr_lip.le)) hz_b)))
    obtain ⟨z, hz_open, ξ, hξ, hmv⟩ := exists_mem_openSegment_clarkeSubdiff_eq hxy hseg
    have hz_b : z ∈ Metric.ball x₀ r :=
      (convex_ball x₀ r).segment_subset hx hy (openSegment_subset_segment ℝ x y hz_open)
    have hξ_img := clarkeSubdiff_comp_eq_of_hasStrictFDerivAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball
        ((min_le_left _ _).trans (half_le_self hr_lip.le)) hz_b)) hlip
      (w.hasStrictFDerivAt (x := G z))
    rw [hξ_img] at hξ; obtain ⟨M, hM, rfl⟩ := hξ
    have hε_le : ε ≤ w (M u) :=
      (Finset.inf'_le (f := fun p : t ↦ εf p.1 (ht_sub p.1 p.2))
        (Finset.mem_attach t ⟨v, hvt⟩)).trans
        (hcov_pt v hv u huv z (Metric.ball_subset_ball
          ((min_le_right _ _).trans (Finset.inf'_le (f := fun p : t ↦ δf p.1 (ht_sub p.1 p.2))
            (Finset.mem_attach t ⟨v, hvt⟩))) hz_b) M hM)
    have hcalc : ε * ‖y - x‖ ≤ w (G y - G x) := by
      change w (G y) - w (G x) = (w.comp M) (y - x) at hmv
      rw [map_sub, hmv, ContinuousLinearMap.comp_apply]
      conv_rhs => rw [show y - x = ‖y - x‖ • u by simp [u, smul_inv_smul₀ hne]]
      rw [map_smul, map_smul, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hε_le (norm_nonneg _)).trans_eq (mul_comm _ _)
    rw [norm_sub_rev x y, norm_sub_rev (G x) (G y)]
    exact hcalc.trans <| (Real.le_norm_self _).trans <|
      (w.le_opNorm _).trans_eq (by rw [hwf_norm v hv, one_mul])
  have hinj : Set.InjOn G (Metric.ball x₀ r) := fun x hx y hy hGxy ↦ by
    have h0 := hbilip x hx y hy; rw [hGxy, sub_self, norm_zero] at h0
    exact sub_eq_zero.1 <| norm_eq_zero.1 <|
      le_antisymm (nonpos_of_mul_nonpos_right h0 hε) (norm_nonneg _)
  have hopen : IsOpen (G '' Metric.ball x₀ r) :=
    Metric.isOpen_ball.image_of_continuousOn_of_injOn
      (hlip.continuousOn.mono (Metric.ball_subset_ball
        ((min_le_left _ _).trans (half_le_self hr_lip.le)))) hinj hdim
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1 hopen (G x₀) ⟨x₀, Metric.mem_ball_self hr, rfl⟩
  let H : F → E := fun y ↦ if hy : ∃ x ∈ Metric.ball x₀ r, G x = y then Classical.choose hy else x₀
  have hH_spec : ∀ y ∈ Metric.ball (G x₀) r', H y ∈ Metric.ball x₀ r ∧ G (H y) = y := fun y hy ↦ by
    have hex : ∃ x ∈ Metric.ball x₀ r, G x = y := hball' hy
    simp only [H, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  let L : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.2 hε.le⟩
  refine ⟨r, hr, r', hr', H, hball', hinj, hH_spec, fun x hx hGx ↦
      hinj (hH_spec (G x) hGx).1 hx (hH_spec (G x) hGx).2,
    ⟨L, lipschitzOnWith_iff_dist_le_mul.2 fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩⟩
  have h1 := hbilip (H y₁) (hH_spec y₁ hy₁).1 (H y₂) (hH_spec y₂ hy₂).1
  rw [(hH_spec y₁ hy₁).2, (hH_spec y₂ hy₂).2] at h1
  rw [dist_eq_norm, dist_eq_norm, show (L : ℝ) = ε⁻¹ from rfl, inv_mul_eq_div]
  exact (le_div_iff₀' hε).2 h1

/-- Open-ball image corollary of Clarke's Inverse Function Theorem. -/
theorem LocallyLipschitzAt.exists_ball_subset_image_of_hasMaximalRankClarkeJacobian
    {G : E → F} {x₀ : E} (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hG : LocallyLipschitzAt G x₀) (hmax : HasMaximalRankClarkeJacobian G x₀) :
    ∃ r > (0 : ℝ), ∃ r' > (0 : ℝ), Metric.ball (G x₀) r' ⊆ G '' Metric.ball x₀ r :=
  let ⟨r, hr, r', hr', _, hsub, _⟩ := hG.clarke_inverse_function hdim hmax
  ⟨r, hr, r', hr', hsub⟩

end ClarkeInverseFunctionTheorem

/-! ### Non-Degenerate Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: `id` has maximal-rank Clarke generalized Jacobian everywhere. -/
theorem hasMaximalRankClarkeJacobian_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : HasMaximalRankClarkeJacobian (id : E → E) x :=
  (hasStrictFDerivAt_id x).hasMaximalRankClarkeJacobian_iff.2 Function.bijective_id
/-- Negative witness on `ℝ`: `abs` fails `HasMaximalRankClarkeJacobian` at `0`. -/
theorem not_hasMaximalRankClarkeJacobian_abs_zero :
    ¬ HasMaximalRankClarkeJacobian (abs : ℝ → ℝ) 0 := fun hmax ↦ by
  have h0 : (0 : ℝ →L[ℝ] ℝ) ∈ clarkeJacobian (abs : ℝ → ℝ) 0 := by
    rw [clarkeJacobian_abs_zero]; exact ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ _⟩
  have h1 := (hmax 0 h0).1 (show (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) = (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) by simp)
  norm_num at h1
/-- Negative smooth witness on `ℝ`: `x ↦ x ^ 2` fails `HasMaximalRankClarkeJacobian` at `0`. -/
theorem not_hasMaximalRankClarkeJacobian_sq_zero :
    ¬ HasMaximalRankClarkeJacobian (fun x : ℝ ↦ x ^ 2) 0 := by
  have hstrict : HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictDerivAt_pow 2 (0 : ℝ)).hasStrictFDerivAt
  rw [hstrict.hasMaximalRankClarkeJacobian_iff]
  intro hbij; have := hbij.1 (show (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) = (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) by simp)
  norm_num at this
/-- Nontrivial positive witness for `LocallyLipschitzAt` on any nontrivial normed group. -/
theorem exists_nontrivial_locallyLipschitzAt (E : Type*) [NormedAddCommGroup E]
    [Nontrivial E] : ∃ (G : E → E) (x y : E), G x ≠ G y ∧ LocallyLipschitzAt G x :=
  let ⟨y, hy⟩ := exists_ne (0 : E)
  ⟨id, 0, y, hy.symm, LipschitzWith.id.locallyLipschitzAt 0⟩
/-- Nontrivial negative witness for `LocallyLipschitzAt` on any nontrivial real normed space. -/
theorem exists_nontrivial_not_locallyLipschitzAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x : E), Continuous f ∧ ¬ LocallyLipschitzAt f x :=
  ⟨fun z ↦ Real.sqrt ‖z‖, 0, Real.continuous_sqrt.comp continuous_norm,
    fun h ↦ not_isLocallyLipschitzAt_sqrt_norm_zero
      (locallyLipschitzAt_iff_isLocallyLipschitzAt.1 h)⟩
/-- Nontrivial positive witness for `HasMaximalRankClarkeJacobian`. -/
theorem exists_nontrivial_hasMaximalRankClarkeJacobian (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (G : E → E) (x y : E), G x ≠ G y ∧ LocallyLipschitzAt G x ∧
      HasMaximalRankClarkeJacobian G x :=
  let ⟨y, hy⟩ := exists_ne (0 : E)
  ⟨id, 0, y, hy.symm, LipschitzWith.id.locallyLipschitzAt 0, hasMaximalRankClarkeJacobian_id 0⟩
/-- Nontrivial negative witness for `HasMaximalRankClarkeJacobian`. -/
theorem exists_nontrivial_not_hasMaximalRankClarkeJacobian (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (G : E → E) (x : E), LocallyLipschitzAt G x ∧ ¬ HasMaximalRankClarkeJacobian G x := by
  refine ⟨fun _ ↦ (0 : E), 0, (hasStrictFDerivAt_const (0 : E) (0 : E)).locallyLipschitzAt, ?_⟩
  rw [(hasStrictFDerivAt_const (0 : E) (0 : E)).hasMaximalRankClarkeJacobian_iff]
  intro hbij; obtain ⟨y, hy⟩ := exists_ne (0 : E)
  exact hy (hbij.1 (show (0 : E →L[ℝ] E) y = (0 : E →L[ℝ] E) 0 by simp))

end Witnesses

end VariationalAnalysis
