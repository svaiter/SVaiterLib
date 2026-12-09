/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Geometry/Euclidean/FedererReach.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Geometry/Euclidean/FedererReach.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Normal Cones, Bilateral Tangent Subspaces, and Federer's Reach

Polar cones, Federer's contingent normal cones, bilateral tangent subspaces, and Federer's local
and global reach in real inner product spaces (`Metric` namespace).

## Main declarations

- `Metric.polarCone`, `Metric.federerNormalCone`, `Metric.IsBilateralTangentSubspace`: polar cone,
  Federer normal cone, and bilateral tangent subspace predicate.
- `Metric.federerReachAtEdist`, `Metric.federerReachEdist`, `Metric.federerReach`: Federer's
  pointwise extended reach, global extended reach, and real reach.
- `Metric.ofReal_le_federerReachEdist_tfae`, `Metric.federerReachEdist_le_medialReachEdist`:
  three-way characterization of $R \le \mathrm{reach}_{\mathrm{e}}(S)$ and comparison with
  $\mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$.
- `Metric.hasFDerivAt_infDist_sq`,
  `Metric.lipschitzOnWith_nearestPointProj_of_le_federerReachEdist`: squared-distance Fréchet
  derivative on $\mathrm{Unp}(S)$ and $\frac{R}{R - r}$-Lipschitz regularity of $\pi_S$.
- `Metric.planarCornerSet`: non-convex planar corner witnessing zero reach and non-bilateral
  tangency at the origin.
-/

public section

open Asymptotics Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

section Definitions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The polar cone $K^\circ = \{v \in V \mid \forall w \in K,\; \langle v, w \rangle \le 0\}$. -/
def polarCone (K : Set V) : Set V := {v : V | ∀ w ∈ K, ⟪v, w⟫ ≤ 0}

/-- Definitional set-builder unfolding of `Metric.polarCone`. -/
lemma polarCone_def (K : Set V) : polarCone K = {v : V | ∀ w ∈ K, ⟪v, w⟫ ≤ 0} := by rfl

/-- Membership characterization of `Metric.polarCone`. -/
@[simp, grind =]
lemma mem_polarCone_iff {K : Set V} {v : V} : v ∈ polarCone K ↔ ∀ w ∈ K, ⟪v, w⟫ ≤ 0 := Iff.rfl

/-- The zero vector belongs to every polar cone $K^\circ$. -/
lemma zero_mem_polarCone (K : Set V) : (0 : V) ∈ polarCone K := by simp

/-- The polar cone of the empty set is `Set.univ`. -/
@[simp] lemma polarCone_empty : polarCone (∅ : Set V) = Set.univ := by ext; simp

/-- The polar cone of `{0}` is `Set.univ`. -/
@[simp] lemma polarCone_singleton_zero : polarCone ({0} : Set V) = Set.univ := by ext; simp

/-- Federer's contingent normal cone $N(S, p) = \mathrm{Tan}^+(S, p)^\circ$ to $S$ at $p$. -/
def federerNormalCone (S : Set V) (p : V) : Set V := polarCone (tangentConeAt ℝ≥0 S p)

/-- Definitional unfolding of `Metric.federerNormalCone`. -/
lemma federerNormalCone_def (S : Set V) (p : V) :
    federerNormalCone S p = polarCone (tangentConeAt ℝ≥0 S p) := by rfl

/-- Membership characterization of `Metric.federerNormalCone`. -/
@[simp, grind =]
lemma mem_federerNormalCone_iff {S : Set V} {p v : V} :
    v ∈ federerNormalCone S p ↔ ∀ w ∈ tangentConeAt ℝ≥0 S p, ⟪v, w⟫ ≤ 0 := Iff.rfl

/-- The zero vector belongs to Federer's normal cone $N(S, p)$ at every point. -/
lemma zero_mem_federerNormalCone (S : Set V) (p : V) : (0 : V) ∈ federerNormalCone S p := by simp

/-- Predicate asserting that $W$ is a bilateral tangent subspace to $S$ at $p$
($\mathrm{Tan}^+(S, p) = W$). -/
def IsBilateralTangentSubspace (S : Set V) (p : V) (W : Submodule ℝ V) : Prop :=
  tangentConeAt ℝ≥0 S p = (W : Set V)

/-- Definitional unfolding of `Metric.IsBilateralTangentSubspace`. -/
lemma isBilateralTangentSubspace_def (S : Set V) (p : V) (W : Submodule ℝ V) :
    IsBilateralTangentSubspace S p W = (tangentConeAt ℝ≥0 S p = (W : Set V)) := by rfl

/-- Equivalence unfolding of `Metric.IsBilateralTangentSubspace`. -/
@[simp, grind =]
lemma isBilateralTangentSubspace_iff {S : Set V} {p : V} {W : Submodule ℝ V} :
    IsBilateralTangentSubspace S p W ↔ tangentConeAt ℝ≥0 S p = (W : Set V) := Iff.rfl

/-- Federer's pointwise extended normal-cone reach $\mathrm{reach}_{\mathrm{e}}(S, p) \in
[0, \infty]$ of $S$ at $p \in V$. -/
noncomputable def federerReachAtEdist (S : Set V) (p : V) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∀ v ∈ federerNormalCone S p, ENNReal.ofReal ‖v‖ < r →
    p ∈ metricProjSet S (p + v)}

/-- Definitional supremum unfolding of `Metric.federerReachAtEdist`. -/
lemma federerReachAtEdist_def (S : Set V) (p : V) :
    federerReachAtEdist S p = sSup {r : ℝ≥0∞ | ∀ v ∈ federerNormalCone S p,
      ENNReal.ofReal ‖v‖ < r → p ∈ metricProjSet S (p + v)} := by rfl

/-- Federer's global extended reach $\mathrm{reach}_{\mathrm{e}}(S) = \inf_{p \in S}
\mathrm{reach}_{\mathrm{e}}(S, p) \in [0, \infty]$. -/
noncomputable def federerReachEdist (S : Set V) : ℝ≥0∞ := ⨅ p ∈ S, federerReachAtEdist S p

/-- Definitional infimum unfolding of `Metric.federerReachEdist`. -/
lemma federerReachEdist_def (S : Set V) :
    federerReachEdist S = ⨅ p ∈ S, federerReachAtEdist S p := by rfl

/-- The empty set has infinite extended Federer reach. -/
@[simp, grind =]
lemma federerReachEdist_empty : federerReachEdist (∅ : Set V) = ⊤ := by simp [federerReachEdist_def]

/-- Federer's real reach $\mathrm{reach}(S) \in [0, \infty)$, equal to the finite value of
`federerReachEdist S` when finite and $0$ when `federerReachEdist S = ⊤`. -/
noncomputable def federerReach (S : Set V) : ℝ := (federerReachEdist S).toReal

/-- Definitional `ENNReal.toReal` unfolding of `Metric.federerReach`. -/
lemma federerReach_def (S : Set V) : federerReach S = (federerReachEdist S).toReal := by rfl

/-- Federer's real reach is nonnegative for every subset $S \subseteq V$. -/
lemma federerReach_nonneg (S : Set V) : 0 ≤ federerReach S := ENNReal.toReal_nonneg

/-- When `federerReachEdist S ≠ ⊤`, coercing `federerReach S` recovers `federerReachEdist S`. -/
lemma ofReal_federerReach {S : Set V} (h : federerReachEdist S ≠ ⊤) :
    ENNReal.ofReal (federerReach S) = federerReachEdist S := ENNReal.ofReal_toReal h

/-- The empty set has real Federer reach equal to `0` (as `⊤.toReal = 0`). -/
@[simp] lemma federerReach_empty : federerReach (∅ : Set V) = 0 := by simp [federerReach_def]

end Definitions

section PolarAndNormalCones

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For every subset $K \subseteq V$, the polar cone $K^\circ$ is closed in $V$. -/
theorem isClosed_polarCone (K : Set V) : IsClosed (polarCone K) := by
  rw [show polarCone K = ⋂ w ∈ K, {v : V | ⟪v, w⟫ ≤ 0} by ext; simp]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- The polar cone $K^\circ$ is closed under vector addition. -/
theorem add_mem_polarCone {K : Set V} {u v : V} (hu : u ∈ polarCone K) (hv : v ∈ polarCone K) :
    u + v ∈ polarCone K :=
  fun w hw ↦ by rw [inner_add_left]; exact add_nonpos (hu w hw) (hv w hw)

/-- The polar cone $K^\circ$ is closed under nonnegative scalar multiplication. -/
theorem smul_mem_polarCone {K : Set V} {c : ℝ} (hc : 0 ≤ c) {v : V} (hv : v ∈ polarCone K) :
    c • v ∈ polarCone K :=
  fun w hw ↦ by rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc (hv w hw)

/-- For every subset $K \subseteq V$, the polar cone $K^\circ$ is convex. -/
theorem convex_polarCone (K : Set V) : Convex ℝ (polarCone K) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_polarCone (smul_mem_polarCone ha hu) (smul_mem_polarCone hb hv)

/-- Polar-cone formation is antitone with respect to set inclusion. -/
theorem polarCone_antitone : Antitone (polarCone (V := V)) :=
  fun _ _ hsub _ hv w hw ↦ hv w (hsub hw)

private lemma smul_mem_federerNormalCone {S : Set V} {p v : V} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ federerNormalCone S p) : c • v ∈ federerNormalCone S p :=
  smul_mem_polarCone hc hv

/-- The polar cone of any linear subspace $W \subseteq V$ equals its orthogonal complement. -/
@[simp]
theorem polarCone_submodule (W : Submodule ℝ V) : polarCone (W : Set V) = (Wᗮ : Set V) := by
  ext v; simp only [mem_polarCone_iff, SetLike.mem_coe, Submodule.mem_orthogonal]
  refine ⟨fun hv w hw ↦ ?_, fun hv w hw ↦ by rw [real_inner_comm, hv w hw]⟩
  have h2 := hv (-w) (W.neg_mem hw)
  rw [inner_neg_right] at h2; rw [real_inner_comm]; linarith [hv w hw]

/-- If $W$ is a bilateral tangent subspace to $S$ at $p$, then $N(S, p) = W^\perp$. -/
theorem IsBilateralTangentSubspace.federerNormalCone_eq {S : Set V} {p : V} {W : Submodule ℝ V}
    (h : IsBilateralTangentSubspace S p W) : federerNormalCone S p = (Wᗮ : Set V) := by
  rw [federerNormalCone_def, isBilateralTangentSubspace_iff.mp h, polarCone_submodule]

/-- Proximal-to-normal inclusion: $p \in \Pi_S(x)$ implies $x - p \in N(S, p)$. -/
theorem sub_mem_federerNormalCone_of_mem_metricProjSet {S : Set V} {x p : V}
    (hp : p ∈ metricProjSet S x) : x - p ∈ federerNormalCone S p := by
  obtain ⟨_, hproj⟩ := mem_metricProjSet_iff_inner_le_norm_sq.mp hp
  intro w hw
  rcases exists_fun_of_mem_tangentConeAt hw with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
  have hc_real : Tendsto (fun n ↦ (c n : ℝ) • d n) l (𝓝 w) := by
    simpa only [NNReal.smul_def] using hcd
  have hlhs : Tendsto (fun n ↦ 2 * ⟪x - p, (c n : ℝ) • d n⟫) l (𝓝 (2 * ⟪x - p, w⟫)) :=
    ((continuous_const.inner continuous_id).tendsto w |>.comp hc_real).const_mul 2
  have hrhs : Tendsto (fun n ↦ ‖(c n : ℝ) • d n‖ * ‖d n‖) l (𝓝 0) := by
    simpa using hc_real.norm.mul (tendsto_zero_iff_norm_tendsto_zero.mp hd₀)
  have hle_ev : (fun n ↦ 2 * ⟪x - p, (c n : ℝ) • d n⟫) ≤ᶠ[l]
      fun n ↦ ‖(c n : ℝ) • d n‖ * ‖d n‖ := by
    filter_upwards [hds] with n hn
    have hq := hproj (p + d n) hn
    rw [add_sub_cancel_left] at hq
    have hcn : ‖(c n : ℝ)‖ = (c n : ℝ) := Real.norm_of_nonneg (c n).2
    rw [real_inner_smul_right, show 2 * ((c n : ℝ) * ⟪x - p, d n⟫) =
      (c n : ℝ) * (2 * ⟪x - p, d n⟫) by ring,
      show ‖(c n : ℝ) • d n‖ * ‖d n‖ = (c n : ℝ) * ‖d n‖ ^ 2 by rw [norm_smul, hcn]; ring]
    exact mul_le_mul_of_nonneg_left hq (c n).2
  linarith [le_of_tendsto_of_tendsto hlhs hrhs hle_ev]

end PolarAndNormalCones

section ChartBridges

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma mem_posTangentConeAt_of_ray {S : Set V} {p w : V}
    (hmem : ∀ n : ℕ, p + ((n : ℝ) + 1)⁻¹ • w ∈ S) : w ∈ tangentConeAt ℝ≥0 S p :=
  mem_tangentConeAt_of_add_smul_mem (l := atTop) (c := fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹)
    (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0),
        Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩)
    (Eventually.of_forall fun n ↦ by simpa only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_add,
      NNReal.coe_natCast, NNReal.coe_one] using hmem n)

/-- Smooth parametrization tangent inclusion: if $g \colon E \to V$ has Fréchet derivative $L$ at
$u_0$ with $g(u_0) = p$ and $g(u) \in S$ eventually near $u_0$, then $\mathrm{range}(L) \subseteq
\mathrm{Tan}^+(S, p)$. -/
theorem range_fderiv_subset_posTangentConeAt {S : Set V} {p : V} {g : E → V} {L : E →L[ℝ] V}
    {u₀ : E} (hg : HasFDerivAt g L u₀) (hp : g u₀ = p) (hmem : ∀ᶠ u in 𝓝 u₀, g u ∈ S) :
    (LinearMap.range L.toLinearMap : Set V) ⊆ tangentConeAt ℝ≥0 S p := by
  rintro _ ⟨h, rfl⟩
  let c : ℕ → ℝ≥0 := fun n ↦ n + 1
  let d : ℕ → E := fun n ↦ ((n : ℝ) + 1)⁻¹ • h
  have hd₀ : Tendsto d atTop (𝓝 0) := by
    simpa only [d, one_div, zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const h
  have hcd : Tendsto (fun n ↦ (c n : ℝ) • d n) atTop (𝓝 h) :=
    tendsto_const_nhds.congr' <| Eventually.of_forall fun n ↦ by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [c, d, smul_smul, mul_inv_cancel₀ hne]
  have hu : Tendsto (fun n ↦ u₀ + d n) atTop (𝓝 u₀) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := u₀)).add hd₀
  refine mem_tangentConeAt_of_seq atTop c (fun n ↦ g (u₀ + d n) - g u₀) ?_ ?_ ?_
  · rw [tendsto_sub_nhds_zero_iff]; exact hg.continuousAt.tendsto.comp hu
  · filter_upwards [hu.eventually hmem] with n hn; simpa only [hp, add_sub_cancel] using hn
  · simpa only [NNReal.smul_def, ContinuousLinearMap.coe_coe] using
      hg.hasFDerivWithinAt.lim hd₀ (Eventually.of_forall fun _ ↦ mem_univ _) hcd

/-- Under a local Fréchet parametrization $g$ into $S$ at $u_0$ with $g(u_0) = p$ and derivative
$L$, $N(S, p) \subseteq \mathrm{range}(L)^\perp$. -/
theorem federerNormalCone_subset_orthogonal_range_fderiv {S : Set V} {p : V} {g : E → V}
    {L : E →L[ℝ] V} {u₀ : E} (hg : HasFDerivAt g L u₀) (hp : g u₀ = p)
    (hmem : ∀ᶠ u in 𝓝 u₀, g u ∈ S) :
    federerNormalCone S p ⊆ ((LinearMap.range L.toLinearMap)ᗮ : Set V) := by
  rw [federerNormalCone_def, ← polarCone_submodule (LinearMap.range L.toLinearMap)]
  exact polarCone_antitone (range_fderiv_subset_posTangentConeAt hg hp hmem)

/-- Bilateral tangency under a local Fréchet parametrization $g$ and local Fréchet retraction
$\psi$ on $S \cap V_0$: $\mathrm{Tan}^+(S, p) = \mathrm{range}(L)$. -/
theorem isBilateralTangentSubspace_of_hasFDerivAt_retraction {S : Set V} {p : V} {g : E → V}
    {L : E →L[ℝ] V} {u₀ : E} (hg : HasFDerivAt g L u₀) (hp : g u₀ = p)
    (hmem : ∀ᶠ u in 𝓝 u₀, g u ∈ S) {ψ : V → E} {Lψ : V →L[ℝ] E} (hψ : HasFDerivAt ψ Lψ p)
    (hψp : ψ p = u₀) {V₀ : Set V} (hV₀ : V₀ ∈ 𝓝 p) (hret : ∀ y ∈ S ∩ V₀, g (ψ y) = y) :
    IsBilateralTangentSubspace S p (LinearMap.range L.toLinearMap) := by
  rw [isBilateralTangentSubspace_iff]
  refine Subset.antisymm ?_ (range_fderiv_subset_posTangentConeAt hg hp hmem)
  intro w hw
  rcases exists_fun_of_mem_tangentConeAt hw with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
  have hcomp : HasFDerivAt (g ∘ ψ) (L.comp Lψ) p := (hψp.symm ▸ hg).comp p hψ
  have hc_real : Tendsto (fun n ↦ (c n : ℝ) • d n) l (𝓝 w) := by
    simpa only [NNReal.smul_def] using hcd
  have hlim := hcomp.hasFDerivWithinAt.lim hd₀ (Eventually.of_forall fun _ ↦ mem_univ _) hc_real
  have hpd : Tendsto (fun n ↦ p + d n) l (𝓝 p) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := p)).add hd₀
  have heq : (fun n ↦ (c n : ℝ) • ((g ∘ ψ) (p + d n) - (g ∘ ψ) p)) =ᶠ[l]
      fun n ↦ (c n : ℝ) • d n := by
    have hp_eq : (g ∘ ψ) p = p := by simp [Function.comp_apply, hψp, hp]
    filter_upwards [hds, hpd.eventually hV₀] with n hnS hnV₀
    rw [Function.comp_apply, hret (p + d n) ⟨hnS, hnV₀⟩, hp_eq, add_sub_cancel_left]
  exact ⟨Lψ w, by simpa using tendsto_nhds_unique hlim (hc_real.congr' heq.symm)⟩

/-- Under a local Fréchet parametrization $g$ and local Fréchet retraction $\psi$ on $S \cap V_0$,
Federer's normal cone equals $\mathrm{range}(L)^\perp$. -/
theorem federerNormalCone_eq_orthogonal_of_hasFDerivAt_retraction {S : Set V} {p : V} {g : E → V}
    {L : E →L[ℝ] V} {u₀ : E} (hg : HasFDerivAt g L u₀) (hp : g u₀ = p)
    (hmem : ∀ᶠ u in 𝓝 u₀, g u ∈ S) {ψ : V → E} {Lψ : V →L[ℝ] E} (hψ : HasFDerivAt ψ Lψ p)
    (hψp : ψ p = u₀) {V₀ : Set V} (hV₀ : V₀ ∈ 𝓝 p) (hret : ∀ y ∈ S ∩ V₀, g (ψ y) = y) :
    federerNormalCone S p = ((LinearMap.range L.toLinearMap)ᗮ : Set V) :=
  (isBilateralTangentSubspace_of_hasFDerivAt_retraction hg hp hmem hψ hψp hV₀ hret)
    |>.federerNormalCone_eq

end ChartBridges

section FedererCharacterizations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma inner_le_of_le_federerReachEdist {S : Set V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) :
    ∀ p ∈ S, ∀ q ∈ S, ∀ v ∈ federerNormalCone S p,
      2 * ⟪v, q - p⟫ ≤ (‖v‖ / R) * ‖q - p‖ ^ 2 := by
  intro p hp q hq v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hp_reach : ENNReal.ofReal R ≤ federerReachAtEdist S p := hreach.trans (iInf₂_le p hp)
    have hfor_r : ∀ r ∈ Ioo 0 R, 2 * ⟪v, q - p⟫ ≤ (‖v‖ / r) * ‖q - p‖ ^ 2 := by
      rintro r ⟨hr_pos, hr_lt⟩
      have hlt_reach := (ENNReal.ofReal_lt_ofReal_iff hR).mpr hr_lt |>.trans_le hp_reach
      rw [federerReachAtEdist_def, lt_sSup_iff] at hlt_reach
      obtain ⟨s, hs, hrs⟩ := hlt_reach
      set w : V := (r / ‖v‖) • v
      have hw_mem := smul_mem_federerNormalCone (div_nonneg hr_pos.le hvn.le) hv
      have hw_norm : ‖w‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hvn.le), div_mul_cancel₀ _ hvn.ne']
      have hinner := (mem_metricProjSet_iff_inner_le_norm_sq.mp
        (hs w hw_mem (hw_norm ▸ hrs))).2 q hq
      rw [add_sub_cancel_left, real_inner_smul_left] at hinner
      have hmul := mul_le_mul_of_nonneg_left hinner (div_nonneg hvn.le hr_pos.le)
      linarith [show (‖v‖ / r) * (2 * (r / ‖v‖ * ⟪v, q - p⟫)) = 2 * ⟪v, q - p⟫ by
        field_simp [hvn.ne', hr_pos.ne']]
    let rseq : ℕ → ℝ := fun n ↦ R * (1 - (((n + 1 : ℕ) : ℝ) + 1)⁻¹)
    have hr_mem : ∀ n : ℕ, rseq n ∈ Ioo 0 R := fun n ↦ by
      set m : ℝ := ((n + 1 : ℕ) : ℝ) + 1
      have hm : 1 < m := by simp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨mul_pos hR (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm)),
        by nlinarith [inv_pos.mpr (zero_lt_one.trans hm)]⟩
    have hr_tend : Tendsto rseq atTop (𝓝 R) := by
      have ht₂ : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa only [Function.comp_def, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [rseq, sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ht₂).const_mul R
    exact ge_of_tendsto ((tendsto_const_nhds.div hr_tend hR.ne').mul tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ hfor_r (rseq n) (hr_mem n))

private lemma norm_sub_add_smul_unit_sq (p q : V) {u : V} {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ = 1) :
    ‖q - (p + R • u)‖ ^ 2 = ‖q - p‖ ^ 2 - 2 * R * ⟪u, q - p⟫ + R ^ 2 := by
  rw [show q - (p + R • u) = (q - p) - R • u by abel, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm (q - p) u, norm_smul, hu, mul_one, Real.norm_of_nonneg hR]; ring

private lemma disjoint_ball_of_inner_le {S : Set V} {R : ℝ} (hR : 0 < R)
    (hinner : ∀ p ∈ S, ∀ q ∈ S, ∀ v ∈ federerNormalCone S p,
      2 * ⟪v, q - p⟫ ≤ (‖v‖ / R) * ‖q - p‖ ^ 2) :
    ∀ p ∈ S, ∀ u ∈ federerNormalCone S p, ‖u‖ = 1 → Disjoint (ball (p + R • u) R) S := by
  intro p hp u hu hu_norm
  rw [Set.disjoint_left]
  intro q hq_ball hqS
  rw [mem_ball, dist_eq_norm] at hq_ball
  have hineq := hinner p hp q hqS u hu
  rw [hu_norm] at hineq
  have hmul : 2 * R * ⟪u, q - p⟫ ≤ ‖q - p‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hineq hR.le
    linarith [show R * (1 / R * ‖q - p‖ ^ 2) = ‖q - p‖ ^ 2 by field_simp [hR.ne']]
  have hlt_sq : ‖q - (p + R • u)‖ ^ 2 < R ^ 2 := by gcongr
  linarith [norm_sub_add_smul_unit_sq p q hR.le hu_norm]

private lemma inner_le_of_disjoint_ball {S : Set V} {R : ℝ} (hR : 0 < R)
    (hball : ∀ p ∈ S, ∀ u ∈ federerNormalCone S p, ‖u‖ = 1 → Disjoint (ball (p + R • u) R) S) :
    ∀ p ∈ S, ∀ q ∈ S, ∀ v ∈ federerNormalCone S p,
      2 * ⟪v, q - p⟫ ≤ (‖v‖ / R) * ‖q - p‖ ^ 2 := by
  intro p hp q hq v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set u : V := ‖v‖⁻¹ • v
    have hu_mem := smul_mem_federerNormalCone (inv_nonneg.mpr hvn.le) hv
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    have hnot_ball := Set.disjoint_right.mp (hball p hp u hu_mem hu_norm) hq
    rw [mem_ball, dist_eq_norm, not_lt] at hnot_ball
    have hge_sq : R ^ 2 ≤ ‖q - (p + R • u)‖ ^ 2 := by gcongr
    have hu_ineq : 2 * R * ⟪u, q - p⟫ ≤ ‖q - p‖ ^ 2 := by
      linarith [norm_sub_add_smul_unit_sq p q hR.le hu_norm]
    have hmul := mul_le_mul_of_nonneg_left hu_ineq (div_nonneg hvn.le hR.le)
    linarith [show (‖v‖ / R) * (2 * R * ⟪u, q - p⟫) = 2 * ⟪v, q - p⟫ by
      dsimp [u]; rw [real_inner_smul_left]; field_simp [hR.ne', hvn.ne']]

private lemma le_federerReachEdist_and_proj_singleton_of_inner_le {S : Set V} {R : ℝ} (hR : 0 < R)
    (hinner : ∀ p ∈ S, ∀ q ∈ S, ∀ v ∈ federerNormalCone S p,
      2 * ⟪v, q - p⟫ ≤ (‖v‖ / R) * ‖q - p‖ ^ 2) :
    ENNReal.ofReal R ≤ federerReachEdist S ∧
      ∀ p ∈ S, ∀ v ∈ federerNormalCone S p, ‖v‖ < R → metricProjSet S (p + v) = {p} := by
  have hsingle : ∀ p ∈ S, ∀ v ∈ federerNormalCone S p, ‖v‖ < R →
      metricProjSet S (p + v) = {p} := by
    intro p hp v hv hlt
    have hdiff : ∀ q ∈ S, (1 - ‖v‖ / R) * ‖q - p‖ ^ 2 ≤ ‖(p + v) - q‖ ^ 2 - ‖v‖ ^ 2 := fun q hq ↦ by
      have hsq : ‖(p + v) - q‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, q - p⟫ + ‖q - p‖ ^ 2 := by
        rw [show (p + v) - q = v - (q - p) by abel, norm_sub_sq_real]
      linarith [hinner p hp q hq v hv]
    have hcoeff_pos : 0 < 1 - ‖v‖ / R := sub_pos.mpr ((div_lt_one hR).mpr hlt)
    have hp_mem : p ∈ metricProjSet S (p + v) := mem_metricProjSet_iff_norm.mpr
      ⟨hp, fun q hq ↦ by
        rw [add_sub_cancel_left]
        nlinarith [hdiff q hq, mul_nonneg hcoeff_pos.le (sq_nonneg ‖q - p‖), norm_nonneg v,
          norm_nonneg ((p + v) - q)]⟩
    ext q; simp only [mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp_mem⟩
    obtain ⟨hqS, hle⟩ := mem_metricProjSet_iff_norm.mp hq
    have hqp := hle p hp; rw [add_sub_cancel_left] at hqp
    have hsq_le : ‖(p + v) - q‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
    have hzero : ‖q - p‖ ^ 2 ≤ 0 := by nlinarith [hdiff q hqS]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q - p), sq_nonneg ‖q - p‖]))
  refine ⟨le_iInf₂ fun p hp ↦ le_sSup fun v hv hlt ↦ ?_, hsingle⟩
  rw [hsingle p hp v hv ((ENNReal.ofReal_lt_ofReal_iff hR).mp hlt)]; exact mem_singleton p

/-- Federer's three-way equivalence (`List.TFAE`) for $R > 0$:
(1) $\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$,
(2) $2 \langle v, q - p \rangle \le (\|v\| / R) \|q - p\|^2$ for all $p, q \in S$ and
$v \in N(S, p)$, and
(3) every open tangent ball $B(p + R u, R)$ along a unit normal $u \in N(S, p)$ at $p \in S$ is
disjoint from $S$. -/
theorem ofReal_le_federerReachEdist_tfae (S : Set V) {R : ℝ} (hR : 0 < R) :
    List.TFAE
      [ENNReal.ofReal R ≤ federerReachEdist S,
       ∀ p ∈ S, ∀ q ∈ S, ∀ v ∈ federerNormalCone S p,
         2 * ⟪v, q - p⟫ ≤ (‖v‖ / R) * ‖q - p‖ ^ 2,
       ∀ p ∈ S, ∀ u ∈ federerNormalCone S p, ‖u‖ = 1 → Disjoint (ball (p + R • u) R) S] := by
  tfae_have 1 → 2 := inner_le_of_le_federerReachEdist hR
  tfae_have 2 → 3 := disjoint_ball_of_inner_le hR
  tfae_have 3 → 1 := fun h3 ↦
    (le_federerReachEdist_and_proj_singleton_of_inner_le hR (inner_le_of_disjoint_ball hR h3)).1
  tfae_finish

/-- Normal-cone quadratic inequality characterization of $R \le \mathrm{reach}_{\mathrm{e}}(S)$. -/
theorem ofReal_le_federerReachEdist_iff_inner_le {S : Set V} {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal R ≤ federerReachEdist S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ v ∈ federerNormalCone S p,
        2 * ⟪v, q - p⟫ ≤ (‖v‖ / R) * ‖q - p‖ ^ 2 :=
  ⟨inner_le_of_le_federerReachEdist hR,
    fun h ↦ (le_federerReachEdist_and_proj_singleton_of_inner_le hR h).1⟩

/-- Disjoint open tangent-ball characterization of $R \le \mathrm{reach}_{\mathrm{e}}(S)$. -/
theorem ofReal_le_federerReachEdist_iff_disjoint_ball {S : Set V} {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal R ≤ federerReachEdist S ↔
      ∀ p ∈ S, ∀ u ∈ federerNormalCone S p, ‖u‖ = 1 → Disjoint (ball (p + R • u) R) S :=
  ⟨fun h ↦ disjoint_ball_of_inner_le hR (inner_le_of_le_federerReachEdist hR h),
    fun h ↦ (le_federerReachEdist_and_proj_singleton_of_inner_le hR
      (inner_le_of_disjoint_ball hR h)).1⟩

/-- Pairwise equivalence between the normal-cone inequality and disjoint open tangent balls. -/
theorem inner_le_iff_disjoint_ball_of_pos {S : Set V} {R : ℝ} (hR : 0 < R) :
    (∀ p ∈ S, ∀ q ∈ S, ∀ v ∈ federerNormalCone S p,
        2 * ⟪v, q - p⟫ ≤ (‖v‖ / R) * ‖q - p‖ ^ 2) ↔
      ∀ p ∈ S, ∀ u ∈ federerNormalCone S p, ‖u‖ = 1 → Disjoint (ball (p + R • u) R) S :=
  ⟨disjoint_ball_of_inner_le hR, inner_le_of_disjoint_ball hR⟩

/-- If $R \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$), every $v \in N(S, p)$ at $p \in S$ with
$\|v\| < R$ satisfies $\Pi_S(p + v) = \{p\}$. -/
theorem metricProjSet_add_eq_singleton_of_le_federerReachEdist {S : Set V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p v : V} (hp : p ∈ S)
    (hv : v ∈ federerNormalCone S p) (hlt : ‖v‖ < R) :
    metricProjSet S (p + v) = {p} :=
  (le_federerReachEdist_and_proj_singleton_of_inner_le hR
    (inner_le_of_le_federerReachEdist hR hreach)).2 p hp v hv hlt

private lemma proximal_coercivity_of_le_federerReachEdist {S : Set V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {x y p q : V}
    (hp : p ∈ metricProjSet S x) (hq : q ∈ metricProjSet S y) :
    (1 - (‖x - p‖ + ‖y - q‖) / (2 * R)) * ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
  have hinner := inner_le_of_le_federerReachEdist hR hreach
  have hpS : p ∈ S := metricProjSet_subset S x hp
  have hqS : q ∈ S := metricProjSet_subset S y hq
  have h1 := hinner p hpS q hqS (x - p) (sub_mem_federerNormalCone_of_mem_metricProjSet hp)
  have h2 := hinner q hqS p hpS (y - q) (sub_mem_federerNormalCone_of_mem_metricProjSet hq)
  rw [norm_sub_rev q p] at h1
  have hsum : 2 * ⟪x - p, q - p⟫ + 2 * ⟪y - q, p - q⟫ =
      2 * ‖p - q‖ ^ 2 - 2 * ⟪x - y, p - q⟫ := by
    rw [show q - p = -(p - q) by abel, inner_neg_right,
      show 2 * -⟪x - p, p - q⟫ + 2 * ⟪y - q, p - q⟫ = 2 * (⟪y - q, p - q⟫ - ⟪x - p, p - q⟫) by ring,
      ← inner_sub_left, show (y - q) - (x - p) = (p - q) - (x - y) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq]; ring
  have hcoerc : (1 - (‖x - p‖ + ‖y - q‖) / (2 * R)) * ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
    linarith [show (1 - (‖x - p‖ + ‖y - q‖) / (2 * R)) * ‖p - q‖ ^ 2 =
      ‖p - q‖ ^ 2 - ((‖x - p‖ / R) * ‖p - q‖ ^ 2 + (‖y - q‖ / R) * ‖p - q‖ ^ 2) / 2 by
        field_simp [hR.ne']]
  exact hcoerc.trans (real_inner_le_norm (x - y) (p - q))

/-- Federer's global extended reach never exceeds the extended medial reach:
$\mathrm{reach}_{\mathrm{e}}(S) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$. -/
theorem federerReachEdist_le_medialReachEdist (S : Set V) :
    federerReachEdist S ≤ medialReachEdist S := by
  rw [medialReachEdist_eq_iInf_medialAxisCore_infEDist]
  refine le_iInf₂ fun x hx ↦ ?_
  obtain ⟨p, hp, q, hq, hpq⟩ := mem_medialAxisCore_iff.mp hx
  rw [← (mem_metricProjSet_iff_edist_eq_infEDist.mp hp).2, edist_dist, dist_eq_norm]
  by_contra! hlt
  obtain ⟨r, hlt_r, hr_lt⟩ := exists_between hlt
  set R : ℝ := r.toReal
  have hofReal : ENNReal.ofReal R = r := ENNReal.ofReal_toReal (ne_top_of_lt hr_lt)
  have hR_pos : 0 < R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg le_rfl).mp
    (by simpa [hofReal] using (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ‖x - p‖).trans_lt hlt_r)
  have hxp_lt : ‖x - p‖ < R := (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp (hofReal.symm ▸ hlt_r)
  have hyq_eq : ‖x - q‖ = ‖x - p‖ := by
    simpa only [dist_eq_norm] using (dist_eq_of_mem_metricProjSet hp hq).symm
  have hcoerc := proximal_coercivity_of_le_federerReachEdist hR_pos (hofReal.symm ▸ hr_lt.le) hp hq
  rw [sub_self, norm_zero, zero_mul, hyq_eq] at hcoerc
  have hcoeff_pos : 0 < 1 - (‖x - p‖ + ‖x - p‖) / (2 * R) := by
    rw [show (‖x - p‖ + ‖x - p‖) / (2 * R) = ‖x - p‖ / R by field_simp [hR_pos.ne']; ring]
    exact sub_pos.mpr ((div_lt_one hR_pos).mpr hxp_lt)
  linarith [mul_pos hcoeff_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq)))]

end FedererCharacterizations

section ProperTubularLipschitz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

/-- In a proper real inner product space, for any nonempty closed subset $S \subseteq V$ and every
$x \in \mathrm{Unp}(S)$, $y \mapsto d(y, S)^2$ has Fréchet derivative
$h \mapsto 2 \langle x - \pi_S(x), h \rangle$ at $x$. -/
theorem hasFDerivAt_infDist_sq {S : Set V} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    {x : V} (hx : x ∈ unpSet S) :
    HasFDerivAt (fun y ↦ infDist y S ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - nearestPointProj S x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set p := nearestPointProj S x
  have hxp : ‖x - p‖ = infDist x S := by
    rw [← dist_eq_norm]; exact dist_nearestPointProj_of_mem_unpSet hx
  have hsub_zero : Tendsto (fun h : V ↦ p - nearestPointProj S (x + h)) (𝓝 0) (𝓝 0) := by
    have hxh : Tendsto (fun h : V ↦ x + h) (𝓝 (0 : V)) (𝓝 x) := by
      simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 0))
    simpa only [p, sub_self, Function.comp_def] using (tendsto_const_nhds (x := p)).sub
      ((continuousAt_nearestPointProj hS_ne hS_closed hx).tendsto.comp hxh)
  have hbound_norm : Tendsto (fun h : V ↦ 2 * ‖p - nearestPointProj S (x + h)‖ + ‖h‖)
      (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : V ↦ 2 * ‖p - nearestPointProj S (x + h)‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hsub_zero).const_mul 2
    simpa using h1.add tendsto_norm_zero
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [hbound_norm.eventually (gt_mem_nhds hε)] with h hh
  set q := nearestPointProj S (x + h)
  have hne_xh := metricProjSet_nonempty hS_ne hS_closed (x + h)
  have hxhq : ‖x + h - q‖ = infDist (x + h) S := by
    rw [← dist_eq_norm]; exact dist_nearestPointProj hne_xh
  have hupper : infDist (x + h) S ^ 2 - infDist x S ^ 2 - 2 * ⟪x - p, h⟫ ≤ ‖h‖ ^ 2 := by
    have hle : infDist (x + h) S ≤ ‖x + h - p‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (nearestPointProj_mem_of_mem_unpSet hx)
    have hsq1 : infDist (x + h) S ^ 2 ≤ ‖x + h - p‖ ^ 2 := by
      have := infDist_nonneg (x := x + h) (s := S); gcongr
    rw [← hxp]; linarith [show ‖x + h - p‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, h⟫ + ‖h‖ ^ 2 by
      rw [show x + h - p = (x - p) + h by abel, norm_add_sq_real]]
  have hlower : 2 * ⟪p - q, h⟫ + ‖h‖ ^ 2 ≤
      infDist (x + h) S ^ 2 - infDist x S ^ 2 - 2 * ⟪x - p, h⟫ := by
    have hle : infDist x S ≤ ‖x - q‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (nearestPointProj_mem hne_xh)
    have hsq1 : infDist x S ^ 2 ≤ ‖x - q‖ ^ 2 := by
      have := infDist_nonneg (x := x) (s := S); gcongr
    have hinner_split : ⟪x - q, h⟫ - ⟪x - p, h⟫ = ⟪p - q, h⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [← hxhq]; linarith [show ‖x + h - q‖ ^ 2 = ‖x - q‖ ^ 2 + 2 * ⟪x - q, h⟫ + ‖h‖ ^ 2 by
      rw [show x + h - q = (x - q) + h by abel, norm_add_sq_real]]
  have hcs : -2 * ‖p - q‖ * ‖h‖ ≤ 2 * ⟪p - q, h⟫ := by
    linarith [neg_abs_le ⟪p - q, h⟫, abs_real_inner_le_norm (p - q) h]
  set Δ := infDist (x + h) S ^ 2 - infDist x S ^ 2 - ((2 : ℝ) • innerSL ℝ (x - p)) h
  have hΔ_eq : Δ = infDist (x + h) S ^ 2 - infDist x S ^ 2 - 2 * ⟪x - p, h⟫ := by
    simp [Δ, inner_sub_left]
  have habs : |Δ| ≤ (2 * ‖p - q‖ + ‖h‖) * ‖h‖ := abs_le.mpr
    ⟨by nlinarith [hΔ_eq, hlower, hcs, sq_nonneg ‖h‖],
      by nlinarith [hΔ_eq, hupper, norm_nonneg (p - q), norm_nonneg h]⟩
  rw [Real.norm_eq_abs]
  exact habs.trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

/-- If $S \subseteq V$ is nonempty and closed and $R \le \mathrm{reach}_{\mathrm{e}}(S)$, then
$\{x \in V \mid d(x, S) < R\} \subseteq \mathrm{Unp}(S)$. -/
theorem infDist_lt_subset_unpSet_of_le_federerReachEdist {S : Set V} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {R : ℝ} (hreach : ENNReal.ofReal R ≤ federerReachEdist S) :
    {x : V | infDist x S < R} ⊆ unpSet S :=
  (infDist_lt_subset_unpSet_iff hS_ne hS_closed R).mpr
    (hreach.trans (federerReachEdist_le_medialReachEdist S))

/-- Explicit norm Lipschitz estimate for $\pi_S$ on $U_r(S) = \{z \in V \mid d(z, S) \le r\}$
whenever $0 < R$, $r < R$, and $\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$. -/
theorem norm_nearestPointProj_sub_le_of_le_federerReachEdist {S : Set V} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {R r : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hr_lt : r < R) :
    ∀ x ∈ {z : V | infDist z S ≤ r}, ∀ y ∈ {z : V | infDist z S ≤ r},
      ‖nearestPointProj S x - nearestPointProj S y‖ ≤ (R / (R - r)) * ‖x - y‖ := by
  intro x hx y hy
  have hp := nearestPointProj_mem_metricProjSet (metricProjSet_nonempty hS_ne hS_closed x)
  have hq := nearestPointProj_mem_metricProjSet (metricProjSet_nonempty hS_ne hS_closed y)
  set p := nearestPointProj S x
  set q := nearestPointProj S y
  by_cases hpq : p = q
  · rw [hpq, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg hR.le (sub_pos.mpr hr_lt).le) (norm_nonneg _)
  · have hpq_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hxp_le : ‖x - p‖ ≤ r := by
      rw [← dist_eq_norm]; exact (mem_metricProjSet_iff_dist_eq_infDist.mp hp).2.trans_le hx
    have hyq_le : ‖y - q‖ ≤ r := by
      rw [← dist_eq_norm]; exact (mem_metricProjSet_iff_dist_eq_infDist.mp hq).2.trans_le hy
    have hcoerc := proximal_coercivity_of_le_federerReachEdist hR hreach hp hq
    have hcoeff_ge : (R - r) / R ≤ 1 - (‖x - p‖ + ‖y - q‖) / (2 * R) := by
      have hsum_le : (‖x - p‖ + ‖y - q‖) / (2 * R) ≤ r / R := by
        rw [div_le_div_iff₀ (by positivity) hR]; nlinarith [norm_nonneg (x - p)]
      linarith [show 1 - r / R = (R - r) / R by field_simp [hR.ne']]
    have hchain := (mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg _)).trans hcoerc
    have hlin : ((R - r) / R) * ‖p - q‖ ≤ ‖x - y‖ := by
      rw [show ((R - r) / R) * ‖p - q‖ ^ 2 = (((R - r) / R) * ‖p - q‖) * ‖p - q‖ by ring]
        at hchain
      exact le_of_mul_le_mul_right hchain hpq_pos
    have hRr_pos : 0 < R - r := sub_pos.mpr hr_lt
    have hmul := mul_le_mul_of_nonneg_left hlin (div_nonneg hR.le hRr_pos.le)
    linarith [show (R / (R - r)) * (((R - r) / R) * ‖p - q‖) = ‖p - q‖ by
      field_simp [hR.ne', hRr_pos.ne']]

/-- Bundled `LipschitzOnWith` regularity of $\pi_S$ with constant $\frac{R}{R - r}$ on
$\{z \in V \mid d(z, S) \le r\}$ for $r < R$. -/
theorem lipschitzOnWith_nearestPointProj_of_le_federerReachEdist {S : Set V} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {R r : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hr_lt : r < R) :
    LipschitzOnWith (Real.toNNReal (R / (R - r))) (nearestPointProj S)
      {z : V | infDist z S ≤ r} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (div_nonneg hR.le (sub_pos.mpr hr_lt).le), dist_eq_norm, dist_eq_norm]
  exact norm_nearestPointProj_sub_le_of_le_federerReachEdist hS_ne hS_closed hR hreach hr_lt
    x hx y hy

end ProperTubularLipschitz

section ConvexAndAffineSubspaces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every convex subset $C \subseteq V$ has infinite Federer reach. -/
theorem federerReachEdist_eq_top_of_convex {C : Set V} (hC : Convex ℝ C) :
    federerReachEdist C = ⊤ := by
  by_contra hne_top
  set R : ℝ := (federerReachEdist C).toReal + 1
  have hR_pos : 0 < R := by positivity
  have hle : ENNReal.ofReal R ≤ federerReachEdist C :=
    (ofReal_le_federerReachEdist_iff_inner_le hR_pos).mpr fun p hp q hq v hv ↦ by
      have hnonpos : ⟪v, q - p⟫ ≤ 0 :=
        hv (q - p) (sub_mem_posTangentConeAt_of_openSegment_subset (hC.openSegment_subset hp hq))
      linarith [mul_nonneg (div_nonneg (norm_nonneg v) hR_pos.le) (sq_nonneg ‖q - p‖)]
  have hgt : federerReachEdist C < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (by linarith)
  exact not_lt_of_ge hle hgt

/-- For any affine subspace $A \subseteq V$ and $p \in A$, $\mathrm{Tan}^+(A, p) =
\overline{A_{\mathrm{dir}}}$. -/
theorem posTangentConeAt_affineSubspace_eq_closure_direction (A : AffineSubspace ℝ V) {p : V}
    (hp : p ∈ A) : tangentConeAt ℝ≥0 (A : Set V) p = closure (A.direction : Set V) := by
  have hmem_iff : ∀ u : V, p + u ∈ (A : Set V) ↔ u ∈ A.direction := fun u ↦ by
    rw [SetLike.mem_coe, add_comm, ← vadd_eq_add, AffineSubspace.vadd_mem_iff_mem_direction _ hp]
  refine Subset.antisymm (fun w hw ↦ ?_) ?_
  · rcases exists_fun_of_mem_tangentConeAt hw with ⟨α, l, hl, c, d, _, hds, hcd⟩
    refine mem_closure_of_tendsto hcd ?_
    filter_upwards [hds] with n hn
    exact A.direction.smul_mem (c n : ℝ) ((hmem_iff (d n)).mp hn)
  · rw [← tangentConeAt_closure]
    intro w hw
    refine mem_posTangentConeAt_of_ray fun n ↦ ?_
    have hd_cl : ((n : ℝ) + 1)⁻¹ • w ∈ closure (A.direction : Set V) := by
      rw [← A.direction.topologicalClosure_coe] at hw ⊢
      exact A.direction.topologicalClosure.smul_mem _ hw
    have hsub : (p + ·) '' (A.direction : Set V) ⊆ (A : Set V) := by
      rintro _ ⟨u, hu, rfl⟩; exact (hmem_iff u).mpr hu
    exact closure_mono hsub
      (image_closure_subset_closure_image (continuous_const_add p) ⟨_, hd_cl, rfl⟩)

/-- Every closed affine subspace $A \subseteq V$ has bilateral tangent subspace $A_{\mathrm{dir}}$
at every $p \in A$. -/
theorem isBilateralTangentSubspace_affineSubspace_of_isClosed (A : AffineSubspace ℝ V)
    (hA : IsClosed (A : Set V)) {p : V} (hp : p ∈ A) :
    IsBilateralTangentSubspace (A : Set V) p A.direction := by
  rw [isBilateralTangentSubspace_iff, posTangentConeAt_affineSubspace_eq_closure_direction A hp]
  exact (A.isClosed_direction_iff.mpr hA).closure_eq

/-- In a finite-dimensional real inner product space, every affine subspace $A$ has bilateral
tangent subspace $A_{\mathrm{dir}}$ at every $p \in A$. -/
theorem isBilateralTangentSubspace_affineSubspace [FiniteDimensional ℝ V] (A : AffineSubspace ℝ V)
    {p : V} (hp : p ∈ A) : IsBilateralTangentSubspace (A : Set V) p A.direction :=
  isBilateralTangentSubspace_affineSubspace_of_isClosed A A.isClosed_of_finiteDimensional hp

/-- For any affine subspace $A \subseteq V$ and $p \in A$, $N(A, p) = A_{\mathrm{dir}}^\perp$. -/
theorem federerNormalCone_affineSubspace (A : AffineSubspace ℝ V) {p : V} (hp : p ∈ A) :
    federerNormalCone (A : Set V) p = (A.directionᗮ : Set V) := by
  rw [federerNormalCone_def, posTangentConeAt_affineSubspace_eq_closure_direction A hp,
    ← A.direction.topologicalClosure_coe, polarCone_submodule]
  congr 1
  refine le_antisymm (Submodule.orthogonal_le A.direction.le_topologicalClosure) fun v hv w hw ↦ ?_
  have hw_cl : w ∈ closure (A.direction : Set V) := by rwa [← A.direction.topologicalClosure_coe]
  exact closure_minimal (fun u hu ↦ hv u hu)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hw_cl

/-- Every affine subspace $A \subseteq V$ has infinite extended Federer reach. -/
@[simp]
theorem federerReachEdist_affineSubspace (A : AffineSubspace ℝ V) :
    federerReachEdist (A : Set V) = ⊤ :=
  federerReachEdist_eq_top_of_convex A.convex

end ConvexAndAffineSubspaces

section Spheres

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At every point $p \in S(c, r)$ ($r > 0$), $(\mathbb{R}(p - c))^\perp$ is a bilateral tangent
subspace to $S(c, r)$. -/
theorem isBilateralTangentSubspace_sphere {c p : V} {r : ℝ} (hr : 0 < r) (hp : p ∈ sphere c r) :
    IsBilateralTangentSubspace (sphere c r) p (ℝ ∙ (p - c))ᗮ := by
  rw [isBilateralTangentSubspace_iff]
  have hp_norm : ‖p - c‖ = r := by simpa [dist_eq_norm] using hp
  refine Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · rcases exists_fun_of_mem_tangentConeAt hw with ⟨α, l, hl, κ, d, hd₀, hds, hcd⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hc_real : Tendsto (fun n ↦ (κ n : ℝ) • d n) l (𝓝 w) := by
      simpa only [NNReal.smul_def] using hcd
    have hinner : Tendsto (fun n ↦ 2 * ⟪p - c, (κ n : ℝ) • d n⟫) l (𝓝 (2 * ⟪p - c, w⟫)) :=
      ((continuous_const.inner continuous_id).tendsto w |>.comp hc_real).const_mul 2
    have hzero : Tendsto (fun n ↦ -((κ n : ℝ) * ‖d n‖ ^ 2)) l (𝓝 0) := by
      have hprod : Tendsto (fun n ↦ -(‖(κ n : ℝ) • d n‖ * ‖d n‖)) l (𝓝 0) := by
        simpa using (hc_real.norm.mul (tendsto_zero_iff_norm_tendsto_zero.mp hd₀)).neg
      refine hprod.congr' <| Eventually.of_forall fun n ↦ ?_
      have hκn : ‖(κ n : ℝ)‖ = (κ n : ℝ) := Real.norm_of_nonneg (κ n).2
      rw [norm_smul, hκn]; ring
    have heq : (fun n ↦ 2 * ⟪p - c, (κ n : ℝ) • d n⟫) =ᶠ[l]
        fun n ↦ -((κ n : ℝ) * ‖d n‖ ^ 2) := by
      filter_upwards [hds] with n hn
      have hn_norm : ‖(p - c) + d n‖ = r := by
        rw [show (p - c) + d n = p + d n - c by abel]; simpa [dist_eq_norm] using hn
      have hsq : ‖(p - c) + d n‖ ^ 2 = r ^ 2 := by rw [hn_norm]
      rw [norm_add_sq_real, hp_norm] at hsq
      rw [real_inner_smul_right, show 2 * ((κ n : ℝ) * ⟪p - c, d n⟫) =
        (κ n : ℝ) * (2 * ⟪p - c, d n⟫) by ring,
        show 2 * ⟪p - c, d n⟫ = -(‖d n‖ ^ 2) by linarith]; ring
    rw [real_inner_comm]; linarith [tendsto_nhds_unique hinner (hzero.congr' heq.symm)]
  · rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
    by_cases hw0 : w = 0
    · subst hw0; exact zero_mem_tangentConeAt (subset_closure hp)
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let γ : ℝ → V := fun t ↦ c + Real.cos t • (p - c) + Real.sin t • ((r / ‖w‖) • w)
      have hγ_mem : ∀ t : ℝ, γ t ∈ sphere c r := fun t ↦ by
        rw [mem_sphere, dist_eq_norm]
        have hpw : ⟪p - c, w⟫ = 0 := by rwa [real_inner_comm]
        have horth : ⟪Real.cos t • (p - c), Real.sin t • ((r / ‖w‖) • w)⟫ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hpw]; ring
        have hsq : ‖γ t - c‖ ^ 2 = r ^ 2 := by
          rw [show γ t - c = Real.cos t • (p - c) + Real.sin t • ((r / ‖w‖) • w) by dsimp [γ]; abel,
            norm_add_sq_real, horth, norm_smul, norm_smul, norm_smul, hp_norm, Real.norm_eq_abs,
            Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hr.le hwn.le),
            div_mul_cancel₀ _ hwn.ne', mul_pow, mul_pow, sq_abs, sq_abs]
          nlinarith [Real.cos_sq_add_sin_sq t]
        nlinarith [norm_nonneg (γ t - c), sq_nonneg ‖γ t - c‖]
      have hderiv : HasDerivAt γ ((r / ‖w‖) • w) 0 := by
        convert ((hasDerivAt_const (0 : ℝ) c).add ((Real.hasDerivAt_cos 0).smul_const (p - c))).add
          ((Real.hasDerivAt_sin 0).smul_const ((r / ‖w‖) • w)) using 1; simp
      refine range_fderiv_subset_posTangentConeAt hderiv.hasFDerivAt (by simp [γ])
        (Eventually.of_forall hγ_mem) ⟨‖w‖ / r, ?_⟩
      change (‖w‖ / r) • ((r / ‖w‖) • w) = w
      rw [smul_smul, div_mul_div_cancel₀ hr.ne', div_self hwn.ne', one_smul]

/-- At every point $p \in S(c, r)$ ($r > 0$), $N(S(c, r), p) = \mathbb{R}(p - c)$. -/
theorem federerNormalCone_sphere {c p : V} {r : ℝ} (hr : 0 < r) (hp : p ∈ sphere c r) :
    federerNormalCone (sphere c r) p = ((ℝ ∙ (p - c)) : Set V) := by
  rw [(isBilateralTangentSubspace_sphere hr hp).federerNormalCone_eq,
    Submodule.orthogonal_orthogonal]

private lemma ofReal_le_federerReachEdist_sphere {c : V} {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r ≤ federerReachEdist (sphere c r) := by
  rw [ofReal_le_federerReachEdist_iff_inner_le hr]
  intro p hp q hq v hv
  rw [federerNormalCone_sphere hr hp, SetLike.mem_coe, Submodule.mem_span_singleton] at hv
  obtain ⟨a, rfl⟩ := hv
  have hp_norm : ‖p - c‖ = r := by simpa [dist_eq_norm] using hp
  have hq_norm : ‖q - c‖ = r := by simpa [dist_eq_norm] using hq
  have hchord : ‖q - p‖ ^ 2 = -2 * ⟪p - c, q - p⟫ := by
    have hsq : ‖q - c‖ ^ 2 = ‖p - c‖ ^ 2 + 2 * ⟪p - c, q - p⟫ + ‖q - p‖ ^ 2 := by
      rw [show q - c = (p - c) + (q - p) by abel, norm_add_sq_real]
    rw [hp_norm, hq_norm] at hsq; linarith
  rw [real_inner_smul_left, norm_smul, hp_norm, Real.norm_eq_abs, mul_div_cancel_right₀ _ hr.ne',
    show 2 * (a * ⟪p - c, q - p⟫) = (-a) * ‖q - p‖ ^ 2 by rw [hchord]; ring]
  exact mul_le_mul_of_nonneg_right (neg_le_abs a) (sq_nonneg _)

private lemma medialReachEdist_sphere_le_ofReal [Nontrivial V] {c : V} {r : ℝ} (hr : 0 < r) :
    medialReachEdist (sphere c r) ≤ ENNReal.ofReal r := by
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  set u : V := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hwn]
  set p₁ : V := c + r • u
  set p₂ : V := c - r • u
  have hp₁_mem : p₁ ∈ sphere c r := by simp [p₁, norm_smul, hu, abs_of_pos hr]
  have hp₂_mem : p₂ ∈ sphere c r := by simp [p₂, norm_smul, hu, abs_of_pos hr]
  have hc_proj₁ : p₁ ∈ metricProjSet (sphere c r) c := mem_metricProjSet_iff.mpr
    ⟨hp₁_mem, fun q hq ↦ by rw [dist_comm c p₁, mem_sphere.mp hp₁_mem, dist_comm c q,
      mem_sphere.mp hq]⟩
  have hc_proj₂ : p₂ ∈ metricProjSet (sphere c r) c := mem_metricProjSet_iff.mpr
    ⟨hp₂_mem, fun q hq ↦ by rw [dist_comm c p₂, mem_sphere.mp hp₂_mem, dist_comm c q,
      mem_sphere.mp hq]⟩
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
    have hnorm : ‖p₁ - p₂‖ = 2 * r := by
      rw [show p₁ - p₂ = (2 * r) • u by dsimp [p₁, p₂]; rw [two_mul, add_smul]; abel,
        norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [heq, sub_self, norm_zero] at hnorm; linarith
  have hc_med := mem_medialAxisCore_iff.mpr ⟨p₁, hc_proj₁, p₂, hc_proj₂, hp_ne⟩
  rw [medialReachEdist_eq_biInf_edist]
  exact (iInf₂_le_of_le p₁ hp₁_mem (iInf₂_le c hc_med)).trans_eq
    (by rw [edist_dist, mem_sphere.mp hp₁_mem])

/-- In a nontrivial real inner product space, $\mathrm{reach}_{\mathrm{e}}(S(c, r)) = r$. -/
theorem federerReachEdist_sphere [Nontrivial V] (c : V) {r : ℝ} (hr : 0 < r) :
    federerReachEdist (sphere c r) = ENNReal.ofReal r :=
  le_antisymm
    ((federerReachEdist_le_medialReachEdist _).trans (medialReachEdist_sphere_le_ofReal hr))
    (ofReal_le_federerReachEdist_sphere hr)

/-- In a nontrivial real inner product space, $\mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S(c, r)) =
r$. -/
theorem medialReachEdist_sphere [Nontrivial V] (c : V) {r : ℝ} (hr : 0 < r) :
    medialReachEdist (sphere c r) = ENNReal.ofReal r :=
  le_antisymm (medialReachEdist_sphere_le_ofReal hr)
    ((ofReal_le_federerReachEdist_sphere hr).trans (federerReachEdist_le_medialReachEdist _))

/-- In a nontrivial real inner product space, $\mathrm{reach}(S(c, r)) = r$ ($r > 0$). -/
theorem federerReach_sphere [Nontrivial V] (c : V) {r : ℝ} (hr : 0 < r) :
    federerReach (sphere c r) = r := by
  rw [federerReach_def, federerReachEdist_sphere c hr, ENNReal.toReal_ofReal hr.le]

/-- In a nontrivial real inner product space, $\mathrm{reach}^{\mathrm{med}}(S(c, r)) = r$. -/
theorem medialReach_sphere [Nontrivial V] (c : V) {r : ℝ} (hr : 0 < r) :
    medialReach (sphere c r) = r := by
  rw [medialReach_def, medialReachEdist_sphere c hr, ENNReal.toReal_ofReal hr.le]

end Spheres

section PlanarCornerAndWitnesses

/-- The non-convex planar coordinate-ray corner
$L_{\mathrm{corner}} = \{(x, 0) \mid x \ge 0\} \cup \{(0, y) \mid y \ge 0\}$ in $\mathbb{R}^2$. -/
def planarCornerSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 1 = 0} ∪ {p | p 0 = 0 ∧ 0 ≤ p 1}

/-- Definitional union unfolding of `Metric.planarCornerSet`. -/
lemma planarCornerSet_def :
    planarCornerSet = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 1 = 0} ∪
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 ≤ p 1} := by rfl

/-- Membership characterization of `Metric.planarCornerSet`. -/
@[simp, grind =]
lemma mem_planarCornerSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarCornerSet ↔ (0 ≤ p 0 ∧ p 1 = 0) ∨ (p 0 = 0 ∧ 0 ≤ p 1) := Iff.rfl

/-- The origin belongs to `planarCornerSet`. -/
lemma zero_mem_planarCornerSet : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarCornerSet :=
  Or.inl ⟨le_rfl, rfl⟩

/-- Every positive diagonal point $(t, t)$ ($t > 0$) belongs to $\Sigma_0(L_{\mathrm{corner}})$. -/
theorem vec_mem_medialAxisCore_planarCornerSet {t : ℝ} (ht : 0 < t) :
    !₂[t, t] ∈ medialAxisCore planarCornerSet := by
  set z : EuclideanSpace ℝ (Fin 2) := !₂[t, t]
  set p₁ : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]
  set p₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, t]
  have hmin : ∀ q ∈ planarCornerSet, t ^ 2 ≤ ‖z - q‖ ^ 2 := fun q hq ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, show (z - q) 0 = t - q 0 by simp [z],
      show (z - q) 1 = t - q 1 by simp [z]]
    rcases hq with ⟨_, hq1⟩ | ⟨hq0, _⟩
    · rw [hq1, sub_zero]; linarith [sq_nonneg (t - q 0)]
    · rw [hq0, sub_zero]; linarith [sq_nonneg (t - q 1)]
  have hp₁_proj : p₁ ∈ metricProjSet planarCornerSet z := mem_metricProjSet_iff_norm.mpr
    ⟨Or.inl ⟨ht.le, by simp [p₁]⟩, fun q hq ↦ by
      have hzp₁ : ‖z - p₁‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [z, p₁]
      nlinarith [hzp₁ ▸ hmin q hq, norm_nonneg (z - p₁), norm_nonneg (z - q)]⟩
  have hp₂_proj : p₂ ∈ metricProjSet planarCornerSet z := mem_metricProjSet_iff_norm.mpr
    ⟨Or.inr ⟨by simp [p₂], ht.le⟩, fun q hq ↦ by
      have hzp₂ : ‖z - p₂‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [z, p₂]
      nlinarith [hzp₂ ▸ hmin q hq, norm_nonneg (z - p₂), norm_nonneg (z - q)]⟩
  have hne : p₁ ≠ p₂ := fun heq ↦ by
    have h0 : p₁ 0 = p₂ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [p₁, p₂] at h0; linarith
  exact mem_medialAxisCore_iff.mpr ⟨p₁, hp₁_proj, p₂, hp₂_proj, hne⟩

/-- The corner vertex $(0, 0)$ belongs to the closed medial axis $\Sigma(L_{\mathrm{corner}})$. -/
theorem zero_mem_medialAxis_planarCornerSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ medialAxis planarCornerSet := by
  rw [medialAxis_def]
  let diagOne : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let zseq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[((n : ℝ) + 1)⁻¹, ((n : ℝ) + 1)⁻¹]
  have hz_tend : Tendsto zseq atTop (𝓝 0) := by
    rw [show zseq = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • diagOne by
      ext n i; fin_cases i <;> simp [zseq, diagOne]]
    simpa only [one_div, zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const diagOne
  exact mem_closure_of_tendsto hz_tend
    (Eventually.of_forall fun _ ↦ vec_mem_medialAxisCore_planarCornerSet (by positivity))

/-- The planar corner $L_{\mathrm{corner}}$ has extended medial reach $0$. -/
@[simp]
theorem medialReachEdist_planarCornerSet : medialReachEdist planarCornerSet = 0 := by
  rw [← nonpos_iff_eq_zero, medialReachEdist_eq_iInf_medialAxis]
  exact (iInf₂_le (0 : EuclideanSpace ℝ (Fin 2)) zero_mem_planarCornerSet).trans
    ((infEDist_le_edist_of_mem zero_mem_medialAxis_planarCornerSet).trans_eq (edist_self 0))

/-- The planar corner $L_{\mathrm{corner}}$ has extended Federer reach $0$. -/
@[simp]
theorem federerReachEdist_planarCornerSet : federerReachEdist planarCornerSet = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (federerReachEdist_le_medialReachEdist planarCornerSet).trans_eq
    medialReachEdist_planarCornerSet

/-- The planar corner $L_{\mathrm{corner}}$ has real Federer reach $0$. -/
@[simp]
theorem federerReach_planarCornerSet : federerReach planarCornerSet = 0 := by
  simp [federerReach_def]

/-- The planar corner $L_{\mathrm{corner}}$ has real medial reach $0$. -/
@[simp]
theorem medialReach_planarCornerSet : medialReach planarCornerSet = 0 := by simp [medialReach_def]

/-- Positive witness for `IsBilateralTangentSubspace` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isBilateralTangentSubspace_euclideanSpace_fin_two :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
      (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      p ∈ S ∧ W ≠ ⊥ ∧ IsBilateralTangentSubspace S p W := by
  set p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set q : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p]
    nlinarith [norm_nonneg p]
  refine ⟨sphere 0 1, p, (ℝ ∙ (p - 0))ᗮ, hp, fun hbot ↦ ?_,
    isBilateralTangentSubspace_sphere zero_lt_one hp⟩
  have hq_mem : q ∈ (ℝ ∙ (p - 0))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, sub_zero, PiLp.inner_apply,
      Fin.sum_univ_two]; simp [p, q]
  rw [hbot, Submodule.mem_bot] at hq_mem
  linarith [show q 1 = 0 by simp [hq_mem], show q 1 = 1 by simp [q]]

/-- Negative witness for `IsBilateralTangentSubspace` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isBilateralTangentSubspace_euclideanSpace_fin_two :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)),
      p ∈ S ∧ ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), ¬IsBilateralTangentSubspace S p W := by
  refine ⟨planarCornerSet, 0, zero_mem_planarCornerSet, fun W hW ↦ ?_⟩
  rw [isBilateralTangentSubspace_iff] at hW
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀_tan : e₀ ∈ tangentConeAt ℝ≥0 planarCornerSet 0 :=
    mem_posTangentConeAt_of_ray fun _ ↦
      Or.inl ⟨by simp only [e₀, Fin.isValue, zero_add, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]; positivity, by simp [e₀]⟩
  have hneg_mem : -e₀ ∈ tangentConeAt ℝ≥0 planarCornerSet 0 := by
    rw [hW] at he₀_tan ⊢; exact W.neg_mem he₀_tan
  rcases exists_fun_of_mem_tangentConeAt hneg_mem with ⟨α, l, hl, c, d, _, hds, hcd⟩
  have hcoord := ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto (-e₀)).comp hcd
  have hnonneg : ∀ᶠ n in l, 0 ≤ (c n • d n) 0 := by
    filter_upwards [hds] with n hn
    simp only [zero_add] at hn
    have hd0 : 0 ≤ d n 0 := by rcases hn with ⟨h0, _⟩ | ⟨h0, _⟩; exacts [h0, h0.ge]
    simp only [NNReal.smul_def, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (c n).2 hd0
  linarith [ge_of_tendsto hcoord hnonneg, show (-e₀) 0 = -1 by simp [e₀]]

end PlanarCornerAndWitnesses

end Metric
