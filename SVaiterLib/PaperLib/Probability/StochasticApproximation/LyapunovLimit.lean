/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Probability/StochasticApproximation/LyapunovLimit.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Probability/StochasticApproximation/LyapunovLimit.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Dynamics.Semigroup.LyapunovFunction
public import SVaiterLib.PaperLib.Probability.StochasticApproximation.Pseudotrajectory

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Limit-Set Invariance and Borkar–Benaïm Global Lyapunov ODE Convergence

Topological properties and strict invariance of sequential continuous-time $\omega$-limit sets of
asymptotic pseudotrajectories, stationary-point existence under strict Lyapunov functions, global
convergence to a unique equilibrium on compact forward-invariant sets, and the discrete-iterate
Kushner–Clark–Borkar–Benaïm ODE convergence theorem.

## Main declarations

* `ProbabilityTheory.isClosed_aptOmegaLimit`: sequential closedness of `aptOmegaLimit X` in a
  pseudometric space.
* `ProbabilityTheory.aptOmegaLimit_nonempty_and_subset_of_isCompact`: nonemptiness, inclusion in
  `K`, and compactness of `aptOmegaLimit X` when `X` eventually lies in a compact set `K` of a
  metric space.
* `ProbabilityTheory.IsAsymptoticPseudotrajectory.mapsTo_aptOmegaLimit`,
  `ProbabilityTheory.IsAsymptoticPseudotrajectory.isStrictlyInvariant_aptOmegaLimit`: forward and
  strict invariance of `aptOmegaLimit X` along continuous dynamical semigroups.
* `ProbabilityTheory.IsAsymptoticPseudotrajectory.exists_mem_aptOmegaLimit_isStationaryPoint`:
  existence of a stationary point in `aptOmegaLimit X` when `S` admits a strict Lyapunov function
  on `K`.
* `ProbabilityTheory.tendsto_orbit_of_unique_isStationaryPoint`,
  `ProbabilityTheory.IsAsymptoticPseudotrajectory.aptOmegaLimit_eq_singleton_and_tendsto`: orbit
  convergence and global convergence `X(t) → x⋆` to a unique stationary point in `K`.
* `ProbabilityTheory.interpolatedPath_mem_of_convex`,
  `ProbabilityTheory.tendsto_of_ode_gronwall_lyapunov`,
  `ProbabilityTheory.tendsto_of_ode_gronwall_lyapunov_convex`: convex invariance of
  `interpolatedPath` and discrete-iterate Kushner–Clark–Borkar–Benaïm convergence `x_n → x⋆`.
* `ProbabilityTheory.isContinuousSemigroup_of_continuousOn_uncurry`,
  `ProbabilityTheory.exists_tendsto_of_ode_gronwall_lyapunov_convex`: joint-continuity semigroup
  bridge and nontrivial concrete ODE-Lyapunov convergence witness on any proper nontrivial real
  normed space.
* `Dynamics.Semigroup.IsInternallyChainTransitive`,
  `Dynamics.Semigroup.IsInternallyChainTransitive.const_and_subset_of_setLyapunov`,
  `ProbabilityTheory.IsAsymptoticPseudotrajectory.isInternallyChainTransitive_aptOmegaLimit`:
  internally chain transitive sets, Benaïm's set-Lyapunov invariance principle under
  $\mathrm{int}(V(\Lambda)) = \emptyset$, and internal chain transitivity of $\omega$-limit sets of
  bounded asymptotic pseudotrajectories.
-/

public section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Joint-continuity bridge to continuous dynamical semigroups -/

/-- Any semiflow `S : ℝ → H → H` satisfying `S 0 = id`, `S (t + s) = S t ∘ S s` for `t, s ≥ 0`,
and joint continuity of `(t, y) ↦ S t y` on `[0, ∞) × H` is a continuous dynamical semigroup in
the sense of `PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`. -/
theorem isContinuousSemigroup_of_continuousOn_uncurry {H : Type*} [TopologicalSpace H]
    {S : ℝ → H → H} (hS_zero : ∀ y : H, S 0 y = y)
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ y : H, S (t + s) y = S t (S s y))
    (hS_cont : ContinuousOn (Function.uncurry S) (Set.Ici 0 ×ˢ Set.univ)) :
    PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S :=
  ⟨hS_zero, hS_add, fun _ ht ↦
    hS_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩⟩

/-! ### Topological and invariance properties of `aptOmegaLimit` -/

section PseudoMetricLimitSet

variable {M : Type*} [PseudoMetricSpace M]

/-- In any pseudometric space `M`, the sequential continuous-time $\omega$-limit set
`aptOmegaLimit X` of any curve `X : ℝ → M` is closed. -/
theorem isClosed_aptOmegaLimit (X : ℝ → M) : IsClosed (aptOmegaLimit X) := by
  rw [← isSeqClosed_iff_isClosed]
  intro zseq z hz_mem hz_lim
  have hex : ∀ m : ℕ, ∃ τ : ℝ, (m : ℝ) ≤ τ ∧ dist (X τ) (zseq m) < ((m : ℝ) + 1)⁻¹ := by
    intro m
    obtain ⟨σ, hσ_top, hσ_lim⟩ := mem_aptOmegaLimit_iff.mp (hz_mem m)
    have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨k, hk_ge, hk_dist⟩ :=
      ((hσ_top.eventually_ge_atTop (m : ℝ)).and
        (hσ_lim.eventually (Metric.ball_mem_nhds (zseq m) hpos))).exists
    exact ⟨σ k, hk_ge, Metric.mem_ball.mp hk_dist⟩
  choose τ hτ_ge hτ_dist using hex
  have hτ_top : Tendsto τ atTop atTop :=
    tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine mem_aptOmegaLimit_iff.mpr ⟨τ, hτ_top, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hinv_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hz_lim (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  calc
    dist (X (τ m)) z ≤ dist (X (τ m)) (zseq m) + dist (zseq m) z := dist_triangle _ _ _
    _ < ((m : ℝ) + 1)⁻¹ + dist (zseq m) z :=
        add_lt_add_left (hτ_dist m) (dist (zseq m) z)
    _ < ε / 2 + ε / 2 :=
        add_lt_add (hN₁ m ((le_max_left _ _).trans hm)) (hN₂ m ((le_max_right _ _).trans hm))
    _ = ε := add_halves ε

/-- If `X : ℝ → M` is an asymptotic pseudotrajectory of `S : ℝ → M → M` in a pseudometric space
`M` and `S t` is continuous for a given `t ≥ 0`, then `S t` maps `aptOmegaLimit X` into itself. -/
theorem IsAsymptoticPseudotrajectory.mapsTo_aptOmegaLimit {S : ℝ → M → M} {X : ℝ → M}
    (hAPT : IsAsymptoticPseudotrajectory S X) {t : ℝ} (ht : 0 ≤ t) (hSt : Continuous (S t)) :
    MapsTo (S t) (aptOmegaLimit X) (aptOmegaLimit X) := by
  intro z hz
  obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hz
  refine mem_aptOmegaLimit_iff.mpr
    ⟨fun k ↦ τ k + t, hτ_top.atTop_add tendsto_const_nhds, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ :=
    isAsymptoticPseudotrajectory_iff.mp hAPT (t + 1) (by linarith) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hτ_top.eventually_ge_atTop t₀)
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp ((hSt.tendsto z).comp hτ_lim) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 : dist (X (τ k + t)) (S t (X (τ k))) < ε / 2 :=
    ht₀ (τ k) (hN₁ k ((le_max_left _ _).trans hk)) t ⟨ht, by linarith⟩
  have h2 : dist (S t (X (τ k))) (S t z) < ε / 2 :=
    hN₂ k ((le_max_right _ _).trans hk)
  calc
    dist (X (τ k + t)) (S t z)
      ≤ dist (X (τ k + t)) (S t (X (τ k))) + dist (S t (X (τ k))) (S t z) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end PseudoMetricLimitSet

section MetricLimitSet

variable {M : Type*} [MetricSpace M]

/-- If `X : ℝ → M` eventually lies in a compact subset `K` of a metric space `M` as `t → +∞`,
then `aptOmegaLimit X` is a nonempty compact subset of `K`. -/
theorem aptOmegaLimit_nonempty_and_subset_of_isCompact {X : ℝ → M} {K : Set M}
    (hK : IsCompact K) (hXK : ∀ᶠ t in atTop, X t ∈ K) :
    (aptOmegaLimit X).Nonempty ∧ aptOmegaLimit X ⊆ K ∧ IsCompact (aptOmegaLimit X) := by
  have hsub : aptOmegaLimit X ⊆ K := by
    intro z hz
    obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hz
    exact hK.isClosed.mem_of_tendsto hτ_lim (hτ_top.eventually hXK)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hXK
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq
    (x := fun k : ℕ ↦ X (T₀ + (k : ℝ))) fun k ↦
      hT₀ _ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hne : (aptOmegaLimit X).Nonempty :=
    ⟨z, mem_aptOmegaLimit_iff.mpr
      ⟨fun j ↦ T₀ + (φ j : ℝ),
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop,
        hφ_lim⟩⟩
  exact ⟨hne, hsub, hK.of_isClosed_subset (isClosed_aptOmegaLimit X) hsub⟩

/-- **Limit-set nonemptiness, compactness, and strict invariance**: if `X : ℝ → M` is an
asymptotic pseudotrajectory of a continuous dynamical semigroup `S` on a metric space `M` and
`X t ∈ K` for all `t ≥ 0` in a compact subset `K ⊆ M`, then `aptOmegaLimit X` is a nonempty
compact subset of `K` that is strictly invariant under `S`
(`S t '' aptOmegaLimit X = aptOmegaLimit X` for all `t ≥ 0`). -/
theorem IsAsymptoticPseudotrajectory.isStrictlyInvariant_aptOmegaLimit
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    {K : Set M} (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) :
    (aptOmegaLimit X).Nonempty ∧ aptOmegaLimit X ⊆ K ∧ IsCompact (aptOmegaLimit X) ∧
      PaperLib.Dynamics.Semigroup.IsStrictlyInvariant S (aptOmegaLimit X) := by
  have hXK_ev : ∀ᶠ t in atTop, X t ∈ K := (eventually_ge_atTop (0 : ℝ)).mono hXK
  obtain ⟨hne, hsub, hcomp⟩ := aptOmegaLimit_nonempty_and_subset_of_isCompact hK hXK_ev
  refine ⟨hne, hsub, hcomp,
    PaperLib.Dynamics.Semigroup.isStrictlyInvariant_iff.mpr fun t ht ↦ ?_⟩
  refine Subset.antisymm (mapsTo_iff_image_subset.mp
    (hAPT.mapsTo_aptOmegaLimit ht (hS.continuous_map ht))) fun z hz ↦ ?_
  obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ_top.eventually_ge_atTop t)
  let σ : ℕ → ℝ := fun k ↦ τ (k + N) - t
  have hσ_mem : ∀ k, X (σ k) ∈ K := fun k ↦
    hXK (σ k) (sub_nonneg.mpr (hN (k + N) (Nat.le_add_left N k)))
  obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hσ_mem
  have hσ_top : Tendsto (fun j ↦ σ (φ j)) atTop atTop :=
    ((hτ_top.comp (tendsto_add_atTop_nat N)).atTop_add tendsto_const_nhds).comp
      hφ_mono.tendsto_atTop
  have hw_omega : w ∈ aptOmegaLimit X :=
    mem_aptOmegaLimit_iff.mpr ⟨fun j ↦ σ (φ j), hσ_top, hφ_lim⟩
  have hAPT_step : Tendsto (fun j ↦ X (σ (φ j) + t)) atTop (𝓝 (S t w)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t₀, ht₀⟩ :=
      isAsymptoticPseudotrajectory_iff.mp hAPT (t + 1) (by linarith) (ε / 2) (half_pos hε)
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hσ_top.eventually_ge_atTop t₀)
    obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp
      (((hS.continuous_map ht).tendsto w).comp hφ_lim) (ε / 2) (half_pos hε)
    refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
    calc
      dist (X (σ (φ j) + t)) (S t w)
        ≤ dist (X (σ (φ j) + t)) (S t (X (σ (φ j)))) + dist (S t (X (σ (φ j)))) (S t w) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
          (ht₀ _ (hJ₁ j ((le_max_left _ _).trans hj)) t ⟨ht, by linarith⟩)
          (hJ₂ j ((le_max_right _ _).trans hj))
      _ = ε := add_halves ε
  have hz_sub : Tendsto (fun j ↦ X (σ (φ j) + t)) atTop (𝓝 z) := by
    have heq : (fun j ↦ X (σ (φ j) + t)) = fun j ↦ X (τ (φ j + N)) :=
      funext fun j ↦ by dsimp only [σ]; rw [sub_add_cancel]
    rw [heq]
    exact (hτ_lim.comp (tendsto_add_atTop_nat N)).comp hφ_mono.tendsto_atTop
  exact ⟨w, hw_omega, tendsto_nhds_unique hAPT_step hz_sub⟩

/-! ### Stationary point existence and global Lyapunov convergence -/

/-- **Stationary point existence under a strict Lyapunov function**: if `X : ℝ → M` is an
asymptotic pseudotrajectory of a continuous dynamical semigroup `S` on a metric space `M`,
`X t ∈ K` for all `t ≥ 0` in a compact subset `K ⊆ M`, and `V : M → ℝ` is a strict Lyapunov
function for `S` on `K`, then `aptOmegaLimit X` contains at least one stationary point of `S`. -/
theorem IsAsymptoticPseudotrajectory.exists_mem_aptOmegaLimit_isStationaryPoint
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    {K : Set M} (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K)
    {V : M → ℝ} (hV : Dynamics.Semigroup.IsStrictLyapunovFunction S K V) :
    ∃ z ∈ aptOmegaLimit X, Dynamics.Semigroup.IsStationaryPoint S z := by
  obtain ⟨hne, hsub, hcomp, hinv⟩ := hAPT.isStrictlyInvariant_aptOmegaLimit hS hK hXK
  obtain ⟨zmin, hzmin, hmin⟩ := hcomp.exists_isMinOn hne (hV.continuousOn.mono hsub)
  refine ⟨zmin, hzmin, hV.isStationaryPoint_of_forall_eq (hsub hzmin) fun t ht ↦ ?_⟩
  have hSt_mem : S t zmin ∈ aptOmegaLimit X :=
    PaperLib.Dynamics.Semigroup.IsForwardInvariant.mem_of_mem hinv.isForwardInvariant ht hzmin
  exact le_antisymm (hV.map_le (hsub hzmin) ht) (hmin hSt_mem)

/-- On a compact forward-invariant set `K` of a metric space `M` admitting a strict Lyapunov
function `V` with a unique stationary point `xStar` in `K`, every forward orbit `t ↦ S t w`
starting at `w ∈ K` converges to `xStar` as `t → +∞`. -/
theorem tendsto_orbit_of_unique_isStationaryPoint
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {K : Set M} (hK : IsCompact K) (hK_inv : IsForwardInvariant S K)
    {V : M → ℝ} (hV : Dynamics.Semigroup.IsStrictLyapunovFunction S K V)
    {xStar : M} (h_unique : {z ∈ K | Dynamics.Semigroup.IsStationaryPoint S z} = {xStar})
    {w : M} (hw : w ∈ K) :
    Tendsto (fun t ↦ S t w) atTop (𝓝 xStar) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη_pos, hseq⟩ := hnot
  have hex : ∀ k : ℕ, ∃ τ : ℝ, (k : ℝ) ≤ τ ∧ η ≤ dist (S τ w) xStar :=
    fun k ↦ hseq (k : ℝ)
  choose τ hτ_ge hτ_dist using hex
  have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ (Nat.cast_nonneg k).trans (hτ_ge k)
  obtain ⟨a, ha_K, φ, hφ_mono, hφ_lim⟩ :=
    hK.tendsto_subseq fun k ↦
      PaperLib.Dynamics.Semigroup.IsForwardInvariant.mem_of_mem hK_inv (hτ_nn k) hw
  have ha_stat : Dynamics.Semigroup.IsStationaryPoint S a :=
    Dynamics.Semigroup.isStationaryPoint_of_tendsto_orbit_of_isStrictLyapunovFunction
      hS hK_inv hV hw ha_K (fun j ↦ hτ_nn (φ j))
      ((tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop)
      hφ_lim
  have ha_eq : a = xStar :=
    mem_singleton_iff.mp (h_unique ▸ ⟨ha_K, ha_stat⟩)
  subst ha_eq
  have hdist_zero : Tendsto (fun j ↦ dist (S (τ (φ j)) w) a) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hle : η ≤ 0 := ge_of_tendsto hdist_zero (Eventually.of_forall fun j ↦ hτ_dist (φ j))
  linarith

/-- **Borkar–Benaïm global Lyapunov convergence for asymptotic pseudotrajectories**: if
`X : ℝ → M` is an asymptotic pseudotrajectory of a continuous dynamical semigroup `S` on a metric
space `M`, `X t ∈ K` for all `t ≥ 0` in a compact forward-invariant subset `K ⊆ M`, and `S`
admits a strict Lyapunov function `V` on `K` with unique stationary point `xStar` in `K`
(`{z ∈ K | IsStationaryPoint S z} = {xStar}`), then `aptOmegaLimit X = {xStar}` and
`X t → xStar` as `t → +∞`. -/
theorem IsAsymptoticPseudotrajectory.aptOmegaLimit_eq_singleton_and_tendsto
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    {K : Set M} (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K)
    (hK_inv : IsForwardInvariant S K)
    {V : M → ℝ} (hV : Dynamics.Semigroup.IsStrictLyapunovFunction S K V)
    {xStar : M} (h_unique : {z ∈ K | Dynamics.Semigroup.IsStationaryPoint S z} = {xStar}) :
    aptOmegaLimit X = {xStar} ∧ Tendsto X atTop (𝓝 xStar) := by
  obtain ⟨hne, hsub, hcomp, hinv⟩ := hAPT.isStrictlyInvariant_aptOmegaLimit hS hK hXK
  obtain ⟨z0, hz0_omega, hz0_stat⟩ := hAPT.exists_mem_aptOmegaLimit_isStationaryPoint hS hK hXK hV
  have hz0_eq : z0 = xStar :=
    mem_singleton_iff.mp (h_unique ▸ ⟨hsub hz0_omega, hz0_stat⟩)
  subst hz0_eq
  have hxStar_K : z0 ∈ K := hsub hz0_omega
  obtain ⟨zmin, hzmin, hmin⟩ := hcomp.exists_isMinOn hne (hV.continuousOn.mono hsub)
  have hzmin_stat : Dynamics.Semigroup.IsStationaryPoint S zmin :=
    hV.isStationaryPoint_of_forall_eq (hsub hzmin) fun t ht ↦
      le_antisymm (hV.map_le (hsub hzmin) ht)
        (hmin (PaperLib.Dynamics.Semigroup.IsForwardInvariant.mem_of_mem
          hinv.isForwardInvariant ht hzmin))
  have hzmin_eq : zmin = z0 :=
    mem_singleton_iff.mp (h_unique ▸ ⟨hsub hzmin, hzmin_stat⟩)
  obtain ⟨zmax, hzmax, hmax⟩ := hcomp.exists_isMaxOn hne (hV.continuousOn.mono hsub)
  have hV_max_le : V zmax ≤ V z0 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hpre : ∀ n : ℕ, ∃ w ∈ aptOmegaLimit X, S (n : ℝ) w = zmax := fun n ↦ by
      have hm : zmax ∈ S (n : ℝ) '' aptOmegaLimit X :=
        (PaperLib.Dynamics.Semigroup.isStrictlyInvariant_iff.mp hinv
          (Nat.cast_nonneg n)).symm ▸ hzmax
      exact hm
    choose w hw_omega hw_eq using hpre
    obtain ⟨wInf, hwInf_omega, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hw_omega
    have hwInf_K : wInf ∈ K := hsub hwInf_omega
    have horb := tendsto_orbit_of_unique_isStationaryPoint hS hK hK_inv hV h_unique hwInf_K
    have hV_orb : Tendsto (fun T ↦ V (S T wInf)) atTop (𝓝 (V z0)) := by
      refine (hV.continuousOn.continuousWithinAt hxStar_K).tendsto.comp ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ horb
        ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
          PaperLib.Dynamics.Semigroup.IsForwardInvariant.mem_of_mem hK_inv hT hwInf_K)
    have hlt_half : V z0 < V z0 + ε / 2 := by linarith [half_pos hε]
    obtain ⟨T, hT_nn, hT_lt⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hV_orb.eventually (gt_mem_nhds hlt_half))).exists
    have hVST_cont : ContinuousOn (fun y ↦ V (S T y)) K :=
      hV.continuousOn.comp (hS.continuous_map hT_nn).continuousOn fun _ hy ↦
        PaperLib.Dynamics.Semigroup.IsForwardInvariant.mem_of_mem hK_inv hT_nn hy
    have hVST_seq : Tendsto (fun k ↦ V (S T (w (φ k)))) atTop (𝓝 (V (S T wInf))) := by
      refine (hVST_cont.continuousWithinAt hwInf_K).tendsto.comp ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun k ↦ hsub (hw_omega (φ k)))
    have hlt_eps : V (S T wInf) < V z0 + ε := by linarith [half_lt_self hε]
    have hφ_top : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    obtain ⟨k, hk_T, hk_V⟩ :=
      ((hφ_top.eventually_ge_atTop T).and (hVST_seq.eventually (gt_mem_nhds hlt_eps))).exists
    have hsub_nn : 0 ≤ (φ k : ℝ) - T := sub_nonneg.mpr hk_T
    have hstep : S (φ k : ℝ) (w (φ k)) = S ((φ k : ℝ) - T) (S T (w (φ k))) := by
      rw [← hS.map_add hsub_nn hT_nn (w (φ k)), sub_add_cancel]
    have hV_le : V zmax ≤ V (S T (w (φ k))) := by
      rw [← hw_eq (φ k), hstep]
      exact hV.map_le (PaperLib.Dynamics.Semigroup.IsForwardInvariant.mem_of_mem hK_inv hT_nn
        (hsub (hw_omega (φ k)))) hsub_nn
    exact hV_le.trans_lt hk_V
  have homega_eq : aptOmegaLimit X = {z0} := by
    refine Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_)
      (singleton_subset_iff.mpr hz0_omega)
    have hVy_eq : ∀ y' ∈ aptOmegaLimit X, V y' = V z0 := fun y' hy' ↦
      le_antisymm ((hmax hy').trans hV_max_le) (hzmin_eq ▸ hmin hy')
    have hy_stat : Dynamics.Semigroup.IsStationaryPoint S y :=
      hV.isStationaryPoint_of_forall_eq (hsub hy) fun t ht ↦ by
        rw [hVy_eq (S t y) (PaperLib.Dynamics.Semigroup.IsForwardInvariant.mem_of_mem
          hinv.isForwardInvariant ht hy), hVy_eq y hy]
    exact mem_singleton_iff.mp (h_unique ▸ ⟨hsub hy, hy_stat⟩)
  refine ⟨homega_eq, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη_pos, hseq⟩ := hnot
  have hex : ∀ k : ℕ, ∃ τ : ℝ, (k : ℝ) ≤ τ ∧ η ≤ dist (X τ) z0 := fun k ↦ hseq (k : ℝ)
  choose τ hτ_ge hτ_dist using hex
  have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ (Nat.cast_nonneg k).trans (hτ_ge k)
  obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq fun k ↦ hXK (τ k) (hτ_nn k)
  have ha_omega : a ∈ aptOmegaLimit X :=
    mem_aptOmegaLimit_iff.mpr
      ⟨fun j ↦ τ (φ j),
        (tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop,
        hφ_lim⟩
  have ha_eq : a = z0 := mem_singleton_iff.mp (homega_eq ▸ ha_omega)
  subst ha_eq
  have hdist_zero : Tendsto (fun j ↦ dist (X (τ (φ j))) a) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hle : η ≤ 0 := ge_of_tendsto hdist_zero (Eventually.of_forall fun j ↦ hτ_dist (φ j))
  linarith

end MetricLimitSet

/-! ### Discrete-iterate Kushner–Clark–Borkar–Benaïm ODE convergence -/

section ConvexInterpolation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For positive non-summable step sizes `a`, if all iterates `x n` belong to a convex set
`K ⊆ E`, then `interpolatedPath a x t ∈ K` for every `t : ℝ`. -/
theorem interpolatedPath_mem_of_convex {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_div : ¬ Summable a) {K : Set E} (hK_conv : Convex ℝ K) {x : ℕ → E}
    (hxK : ∀ n, x n ∈ K) (t : ℝ) :
    interpolatedPath a x t ∈ K := by
  rcases le_or_gt t 0 with ht | ht
  · rw [interpolatedPath_of_nonpos ht]
    exact hxK 0
  · let n := stepClockIndex a t
    have hspec := stepClockIndex_spec ha_pos ha_div ht
    rw [interpolatedPath_eq_on_Icc ha_pos x ⟨hspec.1, hspec.2.le⟩]
    refine hK_conv.add_smul_sub_mem (hxK n) (hxK (n + 1)) ⟨?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hspec.1) (ha_pos n).le
    · exact (div_le_one (ha_pos n)).mpr (by linarith [hspec.2, stepClock_succ a n])

end ConvexInterpolation

section NormedDiscreteConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Discrete-iterate Kushner–Clark–Borkar–Benaïm Lyapunov ODE convergence**: let `h : E → E`
be `L`-Lipschitz (`0 ≤ L`) on a real normed space `E`, and let `S : ℝ → E → E` be a continuous
dynamical semigroup whose forward orbits `u ↦ S u y` are continuous on `[0, ∞)` with right
derivative `h (S s y)` on `[s, ∞)` for all `s ≥ 0`. If `a : ℕ → ℝ` satisfies `0 < a n`,
`¬ Summable a`, and `a n → 0`, `x (n + 1) = x n + a n • (h (x n) + ζ n + b n)` with
`IsKushnerClarkNoise a ζ` and `b n → 0`, and `K ⊆ E` is a compact forward-invariant set
containing `interpolatedPath a x t` for all `t ≥ 0` on which `S` admits a strict Lyapunov
function `V` with unique stationary point `xStar` in `K`, then both
`interpolatedPath a x t → xStar` as `t → +∞` and `x n → xStar` as `n → ∞`. -/
theorem tendsto_of_ode_gronwall_lyapunov
    {h : E → E} {L : ℝ} (hL : 0 ≤ L) (hh_lip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (h (x n) + ζ n + b n))
    (hζ : IsKushnerClarkNoise a ζ) (hb : Tendsto b atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hK_inv : IsForwardInvariant S K)
    (hXK : ∀ t ≥ 0, interpolatedPath a x t ∈ K)
    {V : E → ℝ} (hV : Dynamics.Semigroup.IsStrictLyapunovFunction S K V)
    {xStar : E} (h_unique : {z ∈ K | Dynamics.Semigroup.IsStationaryPoint S z} = {xStar}) :
    Tendsto (interpolatedPath a x) atTop (𝓝 xStar) ∧ Tendsto x atTop (𝓝 xStar) := by
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine hK.isBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    rw [← interpolatedPath_stepClock ha_pos x n]
    exact hXK (stepClock a n) (stepClock_nonneg (fun k ↦ (ha_pos k).le) n)
  have hS_add_rev : ∀ y : E, ∀ r ≥ 0, ∀ s ≥ 0, S (r + s) y = S s (S r y) :=
    fun y r hr s hs ↦ by rw [add_comm r s, hS.map_add hs hr y]
  have hAPT : IsAsymptoticPseudotrajectory S (interpolatedPath a x) :=
    isAsymptoticPseudotrajectory_interpolatedPath hL hh_lip hS.map_zero hS_add_rev hS_cont
      hS_deriv ha_pos ha_div ha_zero hrec hx_bdd hζ hb
  have htend_path : Tendsto (interpolatedPath a x) atTop (𝓝 xStar) :=
    (hAPT.aptOmegaLimit_eq_singleton_and_tendsto hS hK hXK hK_inv hV h_unique).2
  have htend_clock : Tendsto (stepClock a) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable fun n ↦ (ha_pos n).le).mpr ha_div
  have htend_x : Tendsto x atTop (𝓝 xStar) :=
    (htend_path.comp htend_clock).congr fun n ↦ interpolatedPath_stepClock ha_pos x n
  exact ⟨htend_path, htend_x⟩

/-- Convex-compact specialization of `ProbabilityTheory.tendsto_of_ode_gronwall_lyapunov`: when
`K` is convex and compact and contains every discrete iterate `x n`, `interpolatedPath a x t ∈ K`
holds automatically for all `t ∈ ℝ`, yielding `interpolatedPath a x t → xStar` and
`x n → xStar`. -/
theorem tendsto_of_ode_gronwall_lyapunov_convex
    {h : E → E} {L : ℝ} (hL : 0 ≤ L) (hh_lip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (h (x n) + ζ n + b n))
    (hζ : IsKushnerClarkNoise a ζ) (hb : Tendsto b atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K) (hK_inv : IsForwardInvariant S K)
    (hxK : ∀ n, x n ∈ K)
    {V : E → ℝ} (hV : Dynamics.Semigroup.IsStrictLyapunovFunction S K V)
    {xStar : E} (h_unique : {z ∈ K | Dynamics.Semigroup.IsStationaryPoint S z} = {xStar}) :
    Tendsto (interpolatedPath a x) atTop (𝓝 xStar) ∧ Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_ode_gronwall_lyapunov hL hh_lip hS hS_cont hS_deriv ha_pos ha_div ha_zero hrec hζ hb
    hK hK_inv (fun t _ ↦ interpolatedPath_mem_of_convex ha_pos ha_div hK_conv hxK t) hV h_unique

/-- Concrete end-to-end witness on any proper nontrivial real normed space `E` (such as `ℝ` or
`EuclideanSpace ℝ (Fin d)`): for the linear contraction drift `h(y) = -y` generating
`PaperLib.Dynamics.Semigroup.expContractionFlow 1`, strict Lyapunov function `V(y) = ‖y‖ ^ 2`, and
compact convex forward-invariant ball `K = Metric.closedBall 0 ‖v‖` (`v ≠ 0`), there exist
Robbins–Monro step sizes `a`, nonzero iterates `x` in `K`, Kushner–Clark noise `ζ`, and
vanishing bias `b` satisfying all hypotheses of `tendsto_of_ode_gronwall_lyapunov_convex` and
converging to `0`. -/
theorem exists_tendsto_of_ode_gronwall_lyapunov_convex [ProperSpace E] [Nontrivial E] :
    ∃ (a : ℕ → ℝ) (x ζ b : ℕ → E) (K : Set E),
      IsRobbinsMonroStepSize a ∧ (∀ n, 0 < a n) ∧
      x 0 ≠ 0 ∧ IsCompact K ∧ Convex ℝ K ∧
      IsForwardInvariant (PaperLib.Dynamics.Semigroup.expContractionFlow 1) K ∧ (∀ n, x n ∈ K) ∧
      Dynamics.Semigroup.IsStrictLyapunovFunction
        (PaperLib.Dynamics.Semigroup.expContractionFlow 1) K (fun y : E ↦ ‖y‖ ^ 2) ∧
      {z ∈ K | Dynamics.Semigroup.IsStationaryPoint
        (PaperLib.Dynamics.Semigroup.expContractionFlow 1) z} = {0} ∧
      (∀ n, x (n + 1) = x n + a n • (-x n + ζ n + b n)) ∧
      IsKushnerClarkNoise a ζ ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto (interpolatedPath a x) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let x : ℕ → E := fun n ↦ (1 / ((n : ℝ) + 1)) • v
  let ζ : ℕ → E := fun _ ↦ 0
  let b : ℕ → E := fun n ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • v
  let K : Set E := Metric.closedBall 0 ‖v‖
  have ha_rm : IsRobbinsMonroStepSize a := isRobbinsMonroStepSize_one_div_succ
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have hK_comp : IsCompact K := isCompact_closedBall 0 ‖v‖
  have hK_conv : Convex ℝ K := convex_closedBall 0 ‖v‖
  have hK_inv : IsForwardInvariant (PaperLib.Dynamics.Semigroup.expContractionFlow 1) K :=
    PaperLib.Dynamics.Semigroup.isForwardInvariant_closedBall_expContractionFlow zero_le_one ‖v‖
  have hxK : ∀ n, x n ∈ K := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg v)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hV_univ := Dynamics.Semigroup.isStrictLyapunovFunction_norm_sq_expContractionFlow
    (E := E) zero_lt_one
  have hV : Dynamics.Semigroup.IsStrictLyapunovFunction
      (PaperLib.Dynamics.Semigroup.expContractionFlow 1) K (fun y : E ↦ ‖y‖ ^ 2) :=
    ⟨hV_univ.continuousOn.mono (subset_univ K),
      fun y _ t ht ↦ hV_univ.map_le (mem_univ y) ht,
      fun y _ heq ↦ hV_univ.isStationaryPoint_of_forall_eq (mem_univ y) heq⟩
  have h_unique : {z ∈ K | Dynamics.Semigroup.IsStationaryPoint
      (PaperLib.Dynamics.Semigroup.expContractionFlow 1) z} = {0} := by
    ext z
    rw [Set.mem_ofPred_eq, ← Dynamics.Semigroup.mem_stationarySet_iff,
      Dynamics.Semigroup.stationarySet_expContractionFlow one_ne_zero, mem_singleton_iff]
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨hz ▸ Metric.mem_closedBall_self (norm_nonneg v), hz⟩⟩
  have hrec : ∀ n, x (n + 1) = x n + a n • (-x n + ζ n + b n) := fun n ↦ by
    dsimp only [a, x, ζ, b]
    push_cast
    rw [add_zero]
    have hscalar : 1 / ((n : ℝ) + 1 + 1) =
        1 / ((n : ℝ) + 1) + (1 / ((n : ℝ) + 1)) *
          (-(1 / ((n : ℝ) + 1)) + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hscalar, add_smul, mul_smul, add_smul, neg_smul]
  have hζ : IsKushnerClarkNoise a ζ := by
    refine isKushnerClarkNoise_of_tendsto (s := 0) ?_
    simp [ζ]
  have hb : Tendsto b atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp htop).congr fun n ↦ (one_div _).symm
    simpa only [b, zero_smul] using hlim.smul_const v
  have hS_deriv : ∀ y : E, ∀ u : ℝ,
      HasDerivAt (fun τ ↦ PaperLib.Dynamics.Semigroup.expContractionFlow 1 τ y)
        (-PaperLib.Dynamics.Semigroup.expContractionFlow 1 u y) u := fun y u ↦ by
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-1 * τ)) (Real.exp (-1 * u) * (-1)) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (-1)).exp
    simpa only [PaperLib.Dynamics.Semigroup.expContractionFlow_apply, mul_neg, mul_one, neg_smul]
      using hd.smul_const y
  have hh_lip : ∀ y₁ y₂ : E, ‖-y₁ - -y₂‖ ≤ 1 * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    rw [one_mul, show -y₁ - -y₂ = -(y₁ - y₂) by abel, norm_neg]
  have hconv := tendsto_of_ode_gronwall_lyapunov_convex zero_le_one hh_lip
    (PaperLib.Dynamics.Semigroup.isContinuousSemigroup_expContractionFlow 1)
    (fun y _ _ ↦ (hS_deriv y _).continuousAt.continuousWithinAt)
    (fun y s _ ↦ (hS_deriv y s).hasDerivWithinAt)
    ha_pos ha_rm.not_summable ha_rm.tendsto_zero hrec hζ hb
    hK_comp hK_conv hK_inv hxK hV h_unique
  exact ⟨a, x, ζ, b, K, ha_rm, ha_pos, by simpa [x] using hv, hK_comp, hK_conv, hK_inv, hxK, hV,
    h_unique, hrec, hζ, hb, hconv.1, hconv.2⟩

end NormedDiscreteConvergence

end ProbabilityTheory

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Internally chain transitive sets and Benaïm's set-Lyapunov principle -/

section InternallyChainTransitive

open Filter Set
open scoped Topology

variable {M : Type*} [PseudoMetricSpace M]

/-- A subset `L ⊆ M` is *internally chain transitive* for `S : ℝ → M → M` if `L` is nonempty,
compact, forward invariant under `S`, and for every `ε > 0`, `T > 0`, and `x, y ∈ L`, there
exists an `(ε, T)`-pseudo-orbit in `L` from `x` to `y` (`k ≥ 1` jumps `p 0 = x, ..., p k = y` in
`L` with step durations `t i ≥ T` and `dist (S (t i) (p i)) (p (i + 1)) < ε`). -/
def IsInternallyChainTransitive (S : ℝ → M → M) (L : Set M) : Prop :=
  L.Nonempty ∧ IsCompact L ∧ IsForwardInvariant S L ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃T : ℝ⦄, 0 < T → ∀ x ∈ L, ∀ y ∈ L,
      ∃ (k : ℕ) (p : Fin (k + 1) → M) (t : Fin k → ℝ),
        1 ≤ k ∧ (∀ i, p i ∈ L) ∧ p 0 = x ∧ p (Fin.last k) = y ∧ (∀ i, T ≤ t i) ∧
          ∀ i, dist (S (t i) (p i.castSucc)) (p i.succ) < ε

/-- Definitional equality for `Dynamics.Semigroup.IsInternallyChainTransitive`. -/
lemma isInternallyChainTransitive_def (S : ℝ → M → M) (L : Set M) :
    IsInternallyChainTransitive S L ↔
      L.Nonempty ∧ IsCompact L ∧ IsForwardInvariant S L ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃T : ℝ⦄, 0 < T → ∀ x ∈ L, ∀ y ∈ L,
          ∃ (k : ℕ) (p : Fin (k + 1) → M) (t : Fin k → ℝ),
            1 ≤ k ∧ (∀ i, p i ∈ L) ∧ p 0 = x ∧ p (Fin.last k) = y ∧ (∀ i, T ≤ t i) ∧
              ∀ i, dist (S (t i) (p i.castSucc)) (p i.succ) < ε :=
  Iff.rfl

/-- Characterization of `Dynamics.Semigroup.IsInternallyChainTransitive`. -/
@[simp, grind =]
lemma isInternallyChainTransitive_iff {S : ℝ → M → M} {L : Set M} :
    IsInternallyChainTransitive S L ↔
      L.Nonempty ∧ IsCompact L ∧ IsForwardInvariant S L ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃T : ℝ⦄, 0 < T → ∀ x ∈ L, ∀ y ∈ L,
          ∃ (k : ℕ) (p : Fin (k + 1) → M) (t : Fin k → ℝ),
            1 ≤ k ∧ (∀ i, p i ∈ L) ∧ p 0 = x ∧ p (Fin.last k) = y ∧ (∀ i, T ≤ t i) ∧
              ∀ i, dist (S (t i) (p i.castSucc)) (p i.succ) < ε :=
  Iff.rfl

/-- An internally chain transitive set is nonempty. -/
lemma IsInternallyChainTransitive.nonempty {S : ℝ → M → M} {L : Set M}
    (hL : IsInternallyChainTransitive S L) : L.Nonempty := hL.1

/-- An internally chain transitive set is compact. -/
lemma IsInternallyChainTransitive.isCompact {S : ℝ → M → M} {L : Set M}
    (hL : IsInternallyChainTransitive S L) : IsCompact L := hL.2.1

/-- An internally chain transitive set is forward invariant under `S`. -/
lemma IsInternallyChainTransitive.isForwardInvariant {S : ℝ → M → M} {L : Set M}
    (hL : IsInternallyChainTransitive S L) : IsForwardInvariant S L := hL.2.2.1

/-- Any stationary singleton `{z}` is internally chain transitive. -/
theorem isInternallyChainTransitive_singleton {S : ℝ → M → M} {z : M}
    (hz : IsStationaryPoint S z) :
    IsInternallyChainTransitive S {z} := by
  refine ⟨singleton_nonempty z, isCompact_singleton, fun t ht x hx ↦ ?_, ?_⟩
  · rw [mem_singleton_iff.mp hx, hz ht]; exact mem_singleton z
  · intro ε hε T hT x hx y hy
    rw [mem_singleton_iff] at hx hy
    refine ⟨1, fun _ ↦ z, fun _ ↦ T, le_rfl, fun _ ↦ mem_singleton z, hx.symm, hy.symm,
      fun _ ↦ le_rfl, fun _ ↦ ?_⟩
    simpa [hz hT.le] using hε

/-- **Benaïm's set-Lyapunov invariance principle on internally chain transitive sets**: let `S` be
a continuous dynamical semigroup on a pseudometric space `M`, let `L ⊆ M` be internally chain
transitive under `S`, and let `V : M → ℝ` be continuous on `L`, nonincreasing along forward orbits
in `L`, and strictly decreasing along forward orbits outside `Λ`
(`∀ x ∈ L, (∀ t ≥ 0, V (S t x) = V x) → x ∈ Λ`). If `interior (V '' Λ) = ∅`, then `V` is
constant on `L` and `L ⊆ Λ`. -/
theorem IsInternallyChainTransitive.const_and_subset_of_setLyapunov
    {S : ℝ → M → M} (hS : IsContinuousSemigroup S) {L Λ : Set M}
    (hL : IsInternallyChainTransitive S L) {V : M → ℝ} (hV_cont : ContinuousOn V L)
    (hV_le : ∀ x ∈ L, ∀ ⦃t : ℝ⦄, 0 ≤ t → V (S t x) ≤ V x)
    (hV_strict : ∀ x ∈ L, (∀ ⦃t : ℝ⦄, 0 ≤ t → V (S t x) = V x) → x ∈ Λ)
    (hV_empty : interior (V '' Λ) = ∅) :
    (∃ c : ℝ, ∀ x ∈ L, V x = c) ∧ L ⊆ Λ := by
  obtain ⟨hne, hcomp, hinv, hchain⟩ := hL
  obtain ⟨xMin, hxMin_mem, hxMin⟩ := hcomp.exists_isMinOn hne hV_cont
  obtain ⟨xMax, hxMax_mem, hxMax⟩ := hcomp.exists_isMaxOn hne hV_cont
  have hconst : ∀ x ∈ L, V x = V xMin := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnot
    have hmin_lt_max : V xMin < V xMax :=
      lt_of_le_of_ne (hxMin hxMax_mem) fun heq ↦
        hx₀_ne (le_antisymm ((hxMax hx₀_mem).trans_eq heq.symm) (hxMin hx₀_mem))
    have hnot_sub : ¬ Ioo (V xMin) (V xMax) ⊆ V '' Λ := by
      intro hsub
      have hopen_sub : Ioo (V xMin) (V xMax) ⊆ interior (V '' Λ) :=
        interior_maximal hsub isOpen_Ioo
      rw [hV_empty, subset_empty_iff] at hopen_sub
      obtain ⟨c, hc⟩ := exists_between hmin_lt_max
      have hc_in : c ∈ Ioo (V xMin) (V xMax) := hc
      rw [hopen_sub] at hc_in
      exact hc_in
    rw [not_subset] at hnot_sub
    obtain ⟨c, hc_Ioo, hc_nmem⟩ := hnot_sub
    let Lc : Set M := {x ∈ L | V x ≤ c}
    have hLc_sub : Lc ⊆ L := fun _ hx ↦ hx.1
    have hLc_closed_in_L : ∃ F : Set M, IsClosed F ∧ Lc = L ∩ F := by
      obtain ⟨F, hF_closed, hF_eq⟩ := continuousOn_iff_isClosed.mp hV_cont (Iic c) isClosed_Iic
      refine ⟨F, hF_closed, ?_⟩
      ext x
      simp only [Lc, mem_ofPred_eq, mem_inter_iff]
      have hiff := Set.ext_iff.mp hF_eq x
      simp only [mem_preimage, mem_Iic, mem_inter_iff] at hiff
      exact ⟨fun hx ↦ ⟨hx.1, (hiff.mp ⟨hx.2, hx.1⟩).1⟩,
        fun hx ↦ ⟨hx.1, (hiff.mpr ⟨hx.2, hx.1⟩).1⟩⟩
    obtain ⟨F, hF_closed, hLc_eq⟩ := hLc_closed_in_L
    have hLc_comp : IsCompact Lc := by
      rw [hLc_eq]
      exact hcomp.inter_right hF_closed
    have hLc_ne : Lc.Nonempty := ⟨xMin, hxMin_mem, hc_Ioo.1.le⟩
    have hex_tx : ∀ x ∈ Lc, ∃ t ≥ (0 : ℝ), V (S t x) < c := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with hx_lt | hx_eq
      · refine ⟨0, le_rfl, ?_⟩
        rw [hS.map_zero]
        exact hx_lt
      · have hx_nmem_Λ : x ∉ Λ := fun hxΛ ↦ hc_nmem ⟨x, hxΛ, hx_eq⟩
        have hnot_all : ¬ ∀ ⦃t : ℝ⦄, 0 ≤ t → V (S t x) = V x :=
          fun hall ↦ hx_nmem_Λ (hV_strict x hx.1 hall)
        push Not at hnot_all
        obtain ⟨t, ht_nn, ht_ne⟩ := hnot_all
        exact ⟨t, ht_nn, (lt_of_le_of_ne (hV_le x hx.1 ht_nn) ht_ne).trans_eq hx_eq⟩
    choose tx htx_nn htx_lt using fun x : Lc ↦ hex_tx x.1 x.2
    have hU_open_cov : ∀ x : Lc,
        ∃ W : Set M, IsOpen W ∧ x.1 ∈ W ∧ W ∩ L ⊆ {y ∈ L | V (S (tx x) y) < c} := by
      intro x
      have hcont : ContinuousOn (fun y ↦ V (S (tx x) y)) L :=
        hV_cont.comp (hS.continuous_map (htx_nn x)).continuousOn
          fun _ hy ↦ IsForwardInvariant.mem_of_mem hinv (htx_nn x) hy
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.continuousWithinAt_iff.mp
        (hcont.continuousWithinAt x.2.1) (c - V (S (tx x) x.1)) (sub_pos.mpr (htx_lt x))
      refine ⟨Metric.ball x.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, fun y hy ↦ ?_⟩
      refine ⟨hy.2, ?_⟩
      have hd := hr_sub hy.2 (Metric.mem_ball.mp hy.1)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    choose W hW_open hxW hW_sub using hU_open_cov
    obtain ⟨s, hs_cov⟩ := hLc_comp.elim_finite_subcover W hW_open
      fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
    classical
    let T : ℝ := 1 + ∑ x ∈ s, tx x
    have hT_pos : 0 < T := by
      have hsum_nn : 0 ≤ ∑ x ∈ s, tx x := Finset.sum_nonneg fun x _ ↦ htx_nn x
      linarith
    have hVT_lt : ∀ y ∈ Lc, V (S T y) < c := by
      intro y hy
      have hy_cov : y ∈ ⋃ x ∈ s, W x := hs_cov hy
      simp only [mem_iUnion, exists_prop] at hy_cov
      obtain ⟨x, hx_s, hy_W⟩ := hy_cov
      have hV_tx : V (S (tx x) y) < c := (hW_sub x ⟨hy_W, hy.1⟩).2
      have htx_le_T : tx x ≤ T := by
        have hx_le_sum : tx x ≤ ∑ z ∈ s, tx z :=
          Finset.single_le_sum (fun z _ ↦ htx_nn z) hx_s
        linarith
      have hsub_nn : 0 ≤ T - tx x := sub_nonneg.mpr htx_le_T
      have hS_eq : S T y = S (T - tx x) (S (tx x) y) := by
        rw [← hS.map_add hsub_nn (htx_nn x) y, sub_add_cancel]
      rw [hS_eq]
      exact (hV_le (S (tx x) y)
        (IsForwardInvariant.mem_of_mem hinv (htx_nn x) hy.1) hsub_nn).trans_lt hV_tx
    have hVST_cont : ContinuousOn (fun y ↦ V (S T y)) Lc :=
      (hV_cont.comp (hS.continuous_map hT_pos.le).continuousOn
        fun _ hy ↦ IsForwardInvariant.mem_of_mem hinv hT_pos.le hy).mono hLc_sub
    obtain ⟨yMax, hyMax_mem, hyMax⟩ := hLc_comp.exists_isMaxOn hLc_ne hVST_cont
    let c' : ℝ := V (S T yMax)
    have hc'_lt : c' < c := hVT_lt yMax hyMax_mem
    have hVt_le_c' : ∀ y ∈ Lc, ∀ ⦃t : ℝ⦄, T ≤ t → V (S t y) ≤ c' := by
      intro y hy t ht
      have hsub_nn : 0 ≤ t - T := sub_nonneg.mpr ht
      have hS_eq : S t y = S (t - T) (S T y) := by
        rw [← hS.map_add hsub_nn hT_pos.le y, sub_add_cancel]
      rw [hS_eq]
      exact (hV_le (S T y)
        (IsForwardInvariant.mem_of_mem hinv hT_pos.le hy.1) hsub_nn).trans (hyMax hy)
    have hV_unif : UniformContinuousOn V L := hcomp.uniformContinuousOn_of_continuous hV_cont
    obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hV_unif
      (c - c') (sub_pos.mpr hc'_lt)
    obtain ⟨k, p, t, _, hp_L, hp0, hpk, ht_ge, hstep⟩ :=
      hchain hδ_pos hT_pos xMin hxMin_mem xMax hxMax_mem
    have hp_Lc : ∀ i : Fin (k + 1), p i ∈ Lc := by
      intro i
      induction i using Fin.induction with
      | zero => exact hp0.symm ▸ ⟨hxMin_mem, hc_Ioo.1.le⟩
      | succ j ih =>
        refine ⟨hp_L j.succ, ?_⟩
        have hSt_L : S (t j) (p j.castSucc) ∈ L :=
          IsForwardInvariant.mem_of_mem hinv (hT_pos.le.trans (ht_ge j)) (hp_L j.castSucc)
        have hV_diff : dist (V (p j.succ)) (V (S (t j) (p j.castSucc))) < c - c' :=
          hδ_unif (p j.succ) (hp_L j.succ) (S (t j) (p j.castSucc)) hSt_L
            ((dist_comm _ _).trans_lt (hstep j))
        have hV_St : V (S (t j) (p j.castSucc)) ≤ c' := hVt_le_c' (p j.castSucc) ih (ht_ge j)
        rw [Real.dist_eq] at hV_diff
        linarith [(abs_lt.mp hV_diff).2]
    have hmax_le : V xMax ≤ c := hpk ▸ (hp_Lc (Fin.last k)).2
    linarith [hc_Ioo.2]
  refine ⟨⟨V xMin, hconst⟩, fun x hx ↦ hV_strict x hx fun t ht ↦ ?_⟩
  rw [hconst (S t x) (IsForwardInvariant.mem_of_mem hinv ht hx), hconst x hx]

/-- Non-tautology witness on any `[Nontrivial]` metric space `N`: under the identity flow
`S t x = x`, every singleton `{z}` is internally chain transitive whereas any two-point subset
`{z, w}` (`z ≠ w`) is not. -/
theorem exists_isInternallyChainTransitive_and_not {N : Type*} [MetricSpace N] [Nontrivial N] :
    ∃ (S : ℝ → N → N) (L₁ L₂ : Set N),
      IsContinuousSemigroup S ∧ IsInternallyChainTransitive S L₁ ∧
        ¬ IsInternallyChainTransitive S L₂ := by
  obtain ⟨z, w, hzw⟩ := exists_pair_ne N
  let S : ℝ → N → N := fun _ x ↦ x
  have hS : IsContinuousSemigroup S := ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ continuous_id⟩
  have hL₁ : IsInternallyChainTransitive S {z} :=
    isInternallyChainTransitive_singleton fun _ _ ↦ rfl
  have hL₂ : ¬ IsInternallyChainTransitive S {z, w} := by
    intro h
    have hchain := (isInternallyChainTransitive_iff.mp h).2.2.2
      (dist_pos.mpr hzw) zero_lt_one z (mem_insert z {w}) w (mem_insert_of_mem z rfl)
    rcases hchain with ⟨k, p, t, _, hp_mem, hp0, hpk, -, hchain_step⟩
    have hconst : ∀ i : Fin (k + 1), p i = z := by
      intro i
      induction i using Fin.induction with
      | zero => exact hp0
      | succ j ih =>
        rcases hp_mem j.succ with h_eq | h_eq
        · exact h_eq
        · rw [mem_singleton_iff] at h_eq
          have hd := hchain_step j
          dsimp only [S] at hd
          rw [ih, h_eq] at hd
          exact absurd hd (lt_irrefl _)
    exact hzw ((hconst (Fin.last k)).symm.trans hpk)
  exact ⟨S, {z}, {z, w}, hS, hL₁, hL₂⟩

/-- Concrete witness of `IsInternallyChainTransitive.const_and_subset_of_setLyapunov` on `ℝ × ℝ`
where `V` takes two distinct values on `Λ = {0} × {0, 1}` (so `V` is not constant on `Λ`, yet
`interior (V '' Λ) = ∅` holds). -/
theorem exists_const_and_subset_of_setLyapunov_nonconst :
    let S : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x ↦ (Real.exp (-t) * x.1, x.2)
    let Λ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 1)}
    let V : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2
    IsContinuousSemigroup S ∧
      (0 : ℝ × ℝ) ∈ Λ ∧ ((0 : ℝ), (1 : ℝ)) ∈ Λ ∧ V (0, 0) ≠ V (0, 1) ∧
      interior (V '' Λ) = ∅ ∧
      ∀ L : Set (ℝ × ℝ), IsInternallyChainTransitive S L →
        (∀ x ∈ L, x.2 = 0 ∨ x.2 = 1) → L ⊆ Λ := by
  intro S Λ V
  have hS : IsContinuousSemigroup S := by
    refine ⟨fun x ↦ by simp [S], fun t s _ _ x ↦ ?_, fun t _ ↦ ?_⟩
    · ext
      · dsimp only [S]; rw [show -(t + s) = -t + -s by ring, Real.exp_add, mul_assoc]
      · rfl
    · fun_prop
  have hV_cont : Continuous V := by fun_prop
  have hV_im : V '' Λ ⊆ ({0, 1} : Set ℝ) := by
    rintro y ⟨⟨x₁, x₂⟩, ⟨hx1, hx2⟩, rfl⟩
    dsimp only at hx1 hx2
    dsimp only [V]
    rw [hx1, zero_pow two_ne_zero, zero_add]
    exact hx2
  have hV_empty : interior (V '' Λ) = ∅ := by
    rw [← subset_empty_iff]
    refine (interior_mono hV_im).trans ?_
    intro u hu
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    let v : ℝ := u + min (ε / 2) (1 / 3)
    have hv_ball : v ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hpos : 0 < min (ε / 2) (1 / 3) := lt_min (half_pos hε_pos) (by norm_num)
      have hle : min (ε / 2) (1 / 3) ≤ ε / 2 := min_le_left _ _
      rw [show v - u = min (ε / 2) (1 / 3) by dsimp only [v]; ring, abs_of_pos hpos]
      linarith
    have hu_mem : u = 0 ∨ u = 1 := hball (Metric.mem_ball_self hε_pos)
    have hv_mem : v = 0 ∨ v = 1 := hball hv_ball
    have hpos : 0 < min (ε / 2) (1 / 3) := lt_min (half_pos hε_pos) (by norm_num)
    have hle : min (ε / 2) (1 / 3) ≤ 1 / 3 := min_le_right _ _
    rcases hu_mem with rfl | rfl
    · rcases hv_mem with hv0 | hv1
      · dsimp only [v] at hv0; linarith
      · dsimp only [v] at hv1; linarith
    · rcases hv_mem with hv0 | hv1
      · dsimp only [v] at hv0; linarith
      · dsimp only [v] at hv1; linarith
  refine ⟨hS, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩, by norm_num [V], hV_empty, fun L hL hL2 ↦ ?_⟩
  refine (hL.const_and_subset_of_setLyapunov hS hV_cont.continuousOn (V := V) (Λ := Λ)
    (fun x _ t ht ↦ ?_) (fun x hx heq ↦ ?_) hV_empty).2
  · dsimp only [V, S]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
    nlinarith [sq_nonneg x.1]
  · have h1 := heq zero_le_one
    dsimp only [V, S] at h1
    have hexp_sq_lt : Real.exp (-1 : ℝ) ^ 2 < 1 := by
      have hexp1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos (-1 : ℝ)]
    have hx1_sq : x.1 ^ 2 = 0 := by nlinarith [sq_nonneg x.1]
    exact ⟨sq_eq_zero_iff.mp hx1_sq, hL2 x hx⟩

end InternallyChainTransitive

end Dynamics.Semigroup

namespace ProbabilityTheory

/-! ### Limit-set distance decay and internal chain transitivity of `aptOmegaLimit` -/

section APTInternalChainTransitivity

variable {M : Type*} [MetricSpace M]

/-- If `X : ℝ → M` remains in a compact subset `K ⊆ M` for all `t ≥ 0` and
`aptOmegaLimit X ⊆ Λ`, then `Λ` is nonempty and `Metric.infDist (X t) Λ → 0` and
`Metric.infEDist (X t) Λ → 0` as `t → +∞`. -/
theorem tendsto_infDist_of_aptOmegaLimit_subset {X : ℝ → M} {K Λ : Set M}
    (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) (hsub_Λ : aptOmegaLimit X ⊆ Λ) :
    Λ.Nonempty ∧ Tendsto (fun t ↦ Metric.infEDist (X t) Λ) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (X t) Λ) atTop (𝓝 0) := by
  obtain ⟨hne, -, -⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK ((eventually_ge_atTop (0 : ℝ)).mono hXK)
  have hΛ_ne : Λ.Nonempty := hne.mono hsub_Λ
  have htend_dist : Tendsto (fun t ↦ Metric.infDist (X t) Λ) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨η, hη_pos, hseq⟩ := hnot
    choose τ hτ_ge hτ_dist using fun k : ℕ ↦ hseq (k : ℝ)
    have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ (Nat.cast_nonneg k).trans (hτ_ge k)
    obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq fun k ↦ hXK (τ k) (hτ_nn k)
    have ha_Λ : a ∈ Λ := hsub_Λ (mem_aptOmegaLimit_iff.mpr
      ⟨fun j ↦ τ (φ j),
        (tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop,
        hφ_lim⟩)
    have hinf_lim : Tendsto (fun j ↦ Metric.infDist (X (τ (φ j))) Λ) atTop
        (𝓝 (Metric.infDist a Λ)) :=
      ((Metric.continuous_infDist_pt Λ).tendsto a).comp hφ_lim
    rw [Metric.infDist_zero_of_mem ha_Λ] at hinf_lim
    have hge : ∀ j, η ≤ Metric.infDist (X (τ (φ j))) Λ := fun j ↦ by
      have hd := hτ_dist (φ j)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
    linarith [ge_of_tendsto hinf_lim (Eventually.of_forall hge)]
  have htend_edist : Tendsto (fun t ↦ Metric.infEDist (X t) Λ) atTop (𝓝 0) := by
    have hofReal : Tendsto (fun t ↦ ENNReal.ofReal (Metric.infDist (X t) Λ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htend_dist
    exact hofReal.congr fun t ↦ ENNReal.ofReal_toReal (Metric.infEDist_ne_top hΛ_ne)
  exact ⟨hΛ_ne, htend_edist, htend_dist⟩

/-- **Internal chain transitivity of $\omega$-limit sets of bounded asymptotic pseudotrajectories**:
if `X : ℝ → M` is an asymptotic pseudotrajectory of a continuous dynamical semigroup `S`,
`(t, y) ↦ S t y` is jointly continuous on `[0, ∞) × K`, and `X t ∈ K` for all `t ≥ 0` in a compact
subset `K ⊆ M`, then `aptOmegaLimit X` is internally chain transitive under `S`. -/
theorem IsAsymptoticPseudotrajectory.isInternallyChainTransitive_aptOmegaLimit
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {K : Set M} (hS_cont : ContinuousOn (Function.uncurry S) (Set.Ici 0 ×ˢ K))
    {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) :
    Dynamics.Semigroup.IsInternallyChainTransitive S (aptOmegaLimit X) := by
  obtain ⟨hne, hsub, hcomp, hinv⟩ := hAPT.isStrictlyInvariant_aptOmegaLimit hS hK hXK
  refine ⟨hne, hcomp, hinv.isForwardInvariant, fun ε hε T hT x hx y hy ↦ ?_⟩
  have hunif : UniformContinuousOn (Function.uncurry S) (Set.Icc T (2 * T) ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (hS_cont.mono (Set.prod_mono (fun _ ht ↦ hT.le.trans ht.1) Subset.rfl))
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 4) (by positivity)
  have hη_pos : 0 < min (ε / 4) δ := lt_min (by positivity) hδ_pos
  obtain ⟨-, -, hdist_zero⟩ := tendsto_infDist_of_aptOmegaLimit_subset hK hXK Subset.rfl
  obtain ⟨t₀, ht₀⟩ := isAsymptoticPseudotrajectory_iff.mp hAPT (2 * T) (by positivity)
    (ε / 4) (by positivity)
  obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hdist_zero (min (ε / 4) δ) hη_pos
  obtain ⟨σ, hσ_top, hσ_lim⟩ := mem_aptOmegaLimit_iff.mp hx
  obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hy
  obtain ⟨n₁, hn₁⟩ :=
    ((hσ_top.eventually_ge_atTop (max t₀ (max t₁ 0))).and
      (hσ_lim.eventually (Metric.ball_mem_nhds x hη_pos))).exists
  let s_start : ℝ := σ n₁
  have hs_t0 : t₀ ≤ s_start := (le_max_left _ _).trans hn₁.1
  have hs_t1 : t₁ ≤ s_start := ((le_max_left _ _).trans (le_max_right _ _)).trans hn₁.1
  have hs_nn : 0 ≤ s_start := ((le_max_right _ _).trans (le_max_right _ _)).trans hn₁.1
  obtain ⟨n₂, hn₂⟩ :=
    ((hτ_top.eventually_ge_atTop (s_start + T)).and
      (hτ_lim.eventually (Metric.ball_mem_nhds y (by positivity : 0 < ε / 4)))).exists
  let s_end : ℝ := τ n₂
  have hdiff_ge : T ≤ s_end - s_start := by linarith [hn₂.1]
  let k : ℕ := Nat.floor ((s_end - s_start) / T)
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast (one_le_div hT).mpr hdiff_ge)
  let hstep : ℝ := (s_end - s_start) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hh_ge_T : T ≤ hstep := by
    have hk_le : (k : ℝ) ≤ (s_end - s_start) / T := Nat.floor_le (div_nonneg (by linarith) hT.le)
    rw [le_div_iff₀ hk_pos]
    calc T * (k : ℝ) ≤ T * ((s_end - s_start) / T) := mul_le_mul_of_nonneg_left hk_le hT.le
      _ = s_end - s_start := mul_div_cancel₀ _ hT.ne'
  have hh_le_2T : hstep ≤ 2 * T := by
    have hlt_k1 : (s_end - s_start) / T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk1_le_2k : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_ge1]
    have hlt_2k : (s_end - s_start) / T < 2 * (k : ℝ) := hlt_k1.trans_le hk1_le_2k
    rw [div_le_iff₀ hk_pos]
    have hmul : s_end - s_start < 2 * (k : ℝ) * T := (div_lt_iff₀ hT).mp hlt_2k
    linarith
  have hsnap : ∀ u : ℝ, t₁ ≤ u → ∃ z ∈ aptOmegaLimit X, dist (X u) z < min (ε / 4) δ := by
    intro u hu1
    have hd_lt : Metric.infDist (X u) (aptOmegaLimit X) < min (ε / 4) δ := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using ht₁ u hu1
    exact (Metric.infDist_lt_iff hne).mp hd_lt
  have hex_p : ∀ i : Fin (k + 1), ∃ z ∈ aptOmegaLimit X,
      (i = 0 → z = x) ∧ (i = Fin.last k → z = y) ∧
        (i ≠ 0 → i ≠ Fin.last k →
          dist (X (s_start + (i : ℝ) * hstep)) z < min (ε / 4) δ) := by
    intro i
    by_cases hi0 : i = 0
    · refine ⟨x, hx, fun _ ↦ rfl, fun hlast ↦ absurd (hi0.symm.trans hlast) (by
        intro h; have := congrArg Fin.val h; simp at this; omega), fun h ↦ absurd hi0 h⟩
    · by_cases hil : i = Fin.last k
      · refine ⟨y, hy, fun h ↦ absurd h hi0, fun _ ↦ rfl, fun _ h ↦ absurd hil h⟩
      · obtain ⟨z, hz, hz_lt⟩ := hsnap (s_start + (i : ℝ) * hstep) (by
          have : 0 ≤ (i : ℝ) * hstep := mul_nonneg (Nat.cast_nonneg _) (hT.le.trans hh_ge_T)
          linarith)
        exact ⟨z, hz, fun h ↦ absurd h hi0, fun h ↦ absurd h hil, fun _ _ ↦ hz_lt⟩
  choose p hp_omega hp0 hpk hpmid using hex_p
  refine ⟨k, p, fun _ ↦ hstep, hk_ge1, hp_omega, hp0 _ rfl, hpk _ rfl, fun _ ↦ hh_ge_T, fun i ↦ ?_⟩
  have hpi_dist : dist (X (s_start + (i.castSucc : ℝ) * hstep)) (p i.castSucc) < min (ε / 4) δ := by
    by_cases hi0 : i.castSucc = 0
    · rw [hi0, hp0 0 rfl]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
      exact Metric.mem_ball.mp hn₁.2
    · have hil : i.castSucc ≠ Fin.last k := fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      exact hpmid i.castSucc hi0 hil
  have hpi1_dist : dist (X (s_start + (i.succ : ℝ) * hstep)) (p i.succ) < ε / 4 := by
    by_cases hil : i.succ = Fin.last k
    · rw [hil, hpk (Fin.last k) rfl]
      have harg : s_start + ((Fin.last k : Fin (k + 1)) : ℝ) * hstep = s_end := by
        rw [Fin.val_last]
        dsimp only [hstep]
        rw [mul_div_cancel₀ _ hk_pos.ne', add_sub_cancel]
      rw [harg]
      exact Metric.mem_ball.mp hn₂.2
    · have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      exact (hpmid i.succ hi0 hil).trans_le (min_le_left _ _)
  let u_i : ℝ := s_start + (i.castSucc : ℝ) * hstep
  have hu_ge_t0 : t₀ ≤ u_i := by
    have : 0 ≤ (i.castSucc : ℝ) * hstep := mul_nonneg (Nat.cast_nonneg _) (hT.le.trans hh_ge_T)
    linarith
  have hu_nn : 0 ≤ u_i := by
    have : 0 ≤ (i.castSucc : ℝ) * hstep := mul_nonneg (Nat.cast_nonneg _) (hT.le.trans hh_ge_T)
    linarith
  have hu_next : s_start + (i.succ : ℝ) * hstep = u_i + hstep := by
    simp only [u_i, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    ring
  have hapt_step : dist (X (u_i + hstep)) (S hstep (X u_i)) < ε / 4 :=
    ht₀ u_i hu_ge_t0 hstep ⟨hT.le.trans hh_ge_T, hh_le_2T⟩
  have hS_step : dist (S hstep (p i.castSucc)) (S hstep (X u_i)) < ε / 4 := by
    have hp_K : p i.castSucc ∈ K := hsub (hp_omega i.castSucc)
    have hX_K : X u_i ∈ K := hXK u_i hu_nn
    have hpair_dist : dist (hstep, p i.castSucc) (hstep, X u_i) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hpi_dist.trans_le (min_le_right _ _)
    exact hδ_unif (hstep, p i.castSucc) ⟨⟨hh_ge_T, hh_le_2T⟩, hp_K⟩
      (hstep, X u_i) ⟨⟨hh_ge_T, hh_le_2T⟩, hX_K⟩ hpair_dist
  have htri1 := dist_triangle (S hstep (p i.castSucc)) (S hstep (X u_i)) (p i.succ)
  have htri2 := dist_triangle (S hstep (X u_i)) (X (u_i + hstep)) (p i.succ)
  rw [← hu_next] at htri2
  rw [dist_comm (X (u_i + hstep)) (S hstep (X u_i))] at hapt_step
  rw [← hu_next] at hapt_step
  linarith

end APTInternalChainTransitivity

end ProbabilityTheory
