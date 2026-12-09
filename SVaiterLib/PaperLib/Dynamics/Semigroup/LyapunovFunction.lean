/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Dynamics/Semigroup/LyapunovFunction.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Dynamics/Semigroup/LyapunovFunction.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Dynamics.Semigroup.GlobalAttractor

import SVaiterLib.PaperLib.Dynamics.Semigroup.OmegaLimit
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Stationary Points, Strict Lyapunov Functions, Gradient Systems, and LaSalle's Invariance Principle

This module develops stationary points, strict Lyapunov functions, gradient dynamical systems, and
LaSalle's invariance principle for continuous-time dynamical semigroups $(S_t, H)$ on sets,
topological spaces, pseudometric spaces, metric spaces, and real normed spaces:
1. Stationary points (`Dynamics.Semigroup.IsStationaryPoint`), their characterization via
   `Function.IsFixedPt`, the stationary set `Dynamics.Semigroup.stationarySet` and its
   representation $\bigcap_{t \ge 0} \mathrm{Fix}(S_t)$, strict invariance and closedness of the
   stationary set, and inclusion of all stationary points in any global or compact global attractor.
2. Strict Lyapunov functionals (`Dynamics.Semigroup.IsStrictLyapunovFunction`) on subsets
   $B \subseteq H$, gradient dynamical systems (`Dynamics.Semigroup.IsGradientSystem`),
   antitonicity along forward trajectories, and LaSalle's invariance principle identifying
   $\omega$-limit points of trajectories in closed forward-invariant sets with stationary points.
3. Concrete witnesses and `[Nontrivial]` non-tautology counterexamples: explicit verification of the
   stationary set, global strict Lyapunov function $\Phi(x) = \|x\|^2$, and gradient-system
   structure for `PaperLib.Dynamics.Semigroup.expContractionFlow`, together with the planar rotation
   semigroup `Dynamics.Semigroup.planarRotationFlow` as a continuous dynamical semigroup on
   $\mathbb{R} \times \mathbb{R}$ that is not a gradient system.

## Main declarations

- `Dynamics.Semigroup.IsStationaryPoint`, `Dynamics.Semigroup.stationarySet`,
  `Dynamics.Semigroup.stationarySet_eq_biInter_fixedPoints`,
  `Dynamics.Semigroup.isStrictlyInvariant_stationarySet`,
  `Dynamics.Semigroup.isClosed_stationarySet`,
  `Dynamics.Semigroup.stationarySet_subset_of_isGlobalAttractor`,
  `Dynamics.Semigroup.stationarySet_subset_of_isCompactGlobalAttractor`: stationary points, strict
  invariance and closedness of the stationary set, and inclusion in global attractors.
- `Dynamics.Semigroup.IsStrictLyapunovFunction`, `Dynamics.Semigroup.IsGradientSystem`,
  `Dynamics.Semigroup.IsStrictLyapunovFunction.antitoneOn_orbit`,
  `Dynamics.Semigroup.lyapunov_eq_of_tendsto_orbit`,
  `Dynamics.Semigroup.isStationaryPoint_of_tendsto_orbit_of_isStrictLyapunovFunction`,
  `Dynamics.Semigroup.omegaLimit_singleton_subset_stationarySet_of_isStrictLyapunovFunction`:
  strict Lyapunov functions, gradient systems, and LaSalle's invariance principle.
- `Dynamics.Semigroup.stationarySet_expContractionFlow`,
  `Dynamics.Semigroup.isStrictLyapunovFunction_norm_sq_expContractionFlow`,
  `Dynamics.Semigroup.isGradientSystem_expContractionFlow`,
  `Dynamics.Semigroup.planarRotationFlow`,
  `Dynamics.Semigroup.isContinuousSemigroup_planarRotationFlow`,
  `Dynamics.Semigroup.not_isGradientSystem_planarRotationFlow`: concrete witnesses and
  non-tautology counterexamples.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Stationary points and the equilibrium set -/

section StationarySet

open Set

variable {H : Type*}

/-- A point $z \in H$ is a stationary point (equilibrium) of a family $S : \mathbb{R} \to H \to H$
if $S_t(z) = z$ for all $t \ge 0$. -/
def IsStationaryPoint (S : ℝ → H → H) (z : H) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → S t z = z

/-- Function-level definitional equality for `Dynamics.Semigroup.IsStationaryPoint`. -/
lemma isStationaryPoint_def :
    IsStationaryPoint (H := H) = fun S z ↦ ∀ ⦃t : ℝ⦄, 0 ≤ t → S t z = z :=
  rfl

/-- A point $z \in H$ is a stationary point of $S$ if and only if $S_t(z) = z$ for all
$t \ge 0$. -/
@[simp, grind =]
lemma isStationaryPoint_iff {S : ℝ → H → H} {z : H} :
    IsStationaryPoint S z ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → S t z = z :=
  Iff.rfl

/-- A point $z \in H$ is a stationary point of $S$ if and only if $z$ is a fixed point of $S_t$ for
every $t \ge 0$. -/
lemma isStationaryPoint_iff_isFixedPt {S : ℝ → H → H} {z : H} :
    IsStationaryPoint S z ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → Function.IsFixedPt (S t) z :=
  Iff.rfl

/-- The set $\mathcal{N}(S) = \{z \in H : \forall t \ge 0,\; S_t(z) = z\}$ of stationary points of
$S$. -/
def stationarySet (S : ℝ → H → H) : Set H :=
  {z : H | IsStationaryPoint S z}

/-- Function-level definitional equality for `Dynamics.Semigroup.stationarySet`. -/
lemma stationarySet_def (S : ℝ → H → H) :
    stationarySet S = {z : H | IsStationaryPoint S z} :=
  rfl

/-- Membership of $z \in H$ in the stationary set $\mathcal{N}(S)$ is equivalent to $z$ being a
stationary point of $S$. -/
@[simp, grind =]
lemma mem_stationarySet_iff {S : ℝ → H → H} {z : H} :
    z ∈ stationarySet S ↔ IsStationaryPoint S z :=
  Iff.rfl

/-- The stationary set $\mathcal{N}(S)$ equals the intersection
$\bigcap_{t \ge 0} \mathrm{Fix}(S_t)$ of the fixed-point sets of $S_t$ over $t \ge 0$. -/
lemma stationarySet_eq_biInter_fixedPoints (S : ℝ → H → H) :
    stationarySet S = ⋂ t ≥ (0 : ℝ), Function.fixedPoints (S t) := by
  ext z
  simp [stationarySet, IsStationaryPoint, Function.IsFixedPt]

/-- The set of stationary points $\mathcal{N}(S)$ is strictly invariant under $S$. -/
lemma isStrictlyInvariant_stationarySet (S : ℝ → H → H) :
    IsStrictlyInvariant S (stationarySet S) := by
  rw [isStrictlyInvariant_iff]
  intro t ht
  ext y
  simp only [mem_image, mem_stationarySet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [hz ht]
  · intro hy
    exact ⟨y, hy, hy ht⟩

/-- The set of stationary points $\mathcal{N}(S)$ is forward invariant under $S$. -/
lemma isForwardInvariant_stationarySet (S : ℝ → H → H) :
    IsForwardInvariant S (stationarySet S) :=
  (isStrictlyInvariant_stationarySet S).isForwardInvariant

end StationarySet

/-! ### Strict Lyapunov functions and gradient systems -/

section TopologicalLyapunov

open Set Filter Topology

variable {H : Type*} [TopologicalSpace H]

/-- On a Hausdorff topological space, the stationary set of a continuous semigroup is closed. -/
lemma isClosed_stationarySet [T2Space H] {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) :
    IsClosed (stationarySet S) := by
  rw [stationarySet_eq_biInter_fixedPoints]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun ht ↦ isClosed_fixedPoints (hS.continuous_map ht)

/-- A functional $\Phi : H \to \mathbb{R}$ is a strict Lyapunov function for $S$ on a subset
$B \subseteq H$ if $\Phi$ is continuous on $B$, nonincreasing along forward trajectories from $B$
($\Phi(S_t x) \le \Phi(x)$ for all $x \in B$ and $t \ge 0$), and strictly decreasing outside
stationary points ($\Phi(S_t x) = \Phi(x)$ for all $t \ge 0$ implies $x$ is a stationary point of
$S$). -/
def IsStrictLyapunovFunction (S : ℝ → H → H) (B : Set H) (Φ : H → ℝ) : Prop :=
  ContinuousOn Φ B ∧
    (∀ x ∈ B, ∀ ⦃t : ℝ⦄, 0 ≤ t → Φ (S t x) ≤ Φ x) ∧
      (∀ x ∈ B, (∀ ⦃t : ℝ⦄, 0 ≤ t → Φ (S t x) = Φ x) → IsStationaryPoint S x)

/-- Function-level definitional equality for `Dynamics.Semigroup.IsStrictLyapunovFunction`. -/
lemma isStrictLyapunovFunction_def :
    IsStrictLyapunovFunction (H := H) =
      fun S B Φ ↦
        ContinuousOn Φ B ∧
          (∀ x ∈ B, ∀ ⦃t : ℝ⦄, 0 ≤ t → Φ (S t x) ≤ Φ x) ∧
            (∀ x ∈ B, (∀ ⦃t : ℝ⦄, 0 ≤ t → Φ (S t x) = Φ x) → IsStationaryPoint S x) :=
  rfl

/-- A functional $\Phi : H \to \mathbb{R}$ is a strict Lyapunov function for $S$ on $B \subseteq H$
if and only if $\Phi$ is continuous on $B$, nonincreasing along forward trajectories from $B$, and
strictly decreasing outside stationary points. -/
@[simp, grind =]
lemma isStrictLyapunovFunction_iff {S : ℝ → H → H} {B : Set H} {Φ : H → ℝ} :
    IsStrictLyapunovFunction S B Φ ↔
      ContinuousOn Φ B ∧
        (∀ x ∈ B, ∀ ⦃t : ℝ⦄, 0 ≤ t → Φ (S t x) ≤ Φ x) ∧
          (∀ x ∈ B, (∀ ⦃t : ℝ⦄, 0 ≤ t → Φ (S t x) = Φ x) → IsStationaryPoint S x) :=
  Iff.rfl

/-- Any strict Lyapunov function $\Phi$ for $S$ on $B \subseteq H$ is continuous on $B$. -/
lemma IsStrictLyapunovFunction.continuousOn {S : ℝ → H → H} {B : Set H} {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S B Φ) :
    ContinuousOn Φ B :=
  hΦ.1

/-- Any strict Lyapunov function $\Phi$ for $S$ on $B \subseteq H$ satisfies
$\Phi(S_t x) \le \Phi(x)$ for all $x \in B$ and $t \ge 0$. -/
lemma IsStrictLyapunovFunction.map_le {S : ℝ → H → H} {B : Set H} {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S B Φ) {x : H} (hx : x ∈ B) {t : ℝ} (ht : 0 ≤ t) :
    Φ (S t x) ≤ Φ x :=
  hΦ.2.1 x hx ht

/-- For a strict Lyapunov function $\Phi$ on $B \subseteq H$, any point $x \in B$ along whose
forward trajectory $\Phi(S_t x) = \Phi(x)$ is constant for all $t \ge 0$ is a stationary point of
$S$. -/
lemma IsStrictLyapunovFunction.isStationaryPoint_of_forall_eq {S : ℝ → H → H} {B : Set H}
    {Φ : H → ℝ} (hΦ : IsStrictLyapunovFunction S B Φ) {x : H} (hx : x ∈ B)
    (heq : ∀ ⦃t : ℝ⦄, 0 ≤ t → Φ (S t x) = Φ x) :
    IsStationaryPoint S x :=
  hΦ.2.2 x hx heq

/-- For a continuous semigroup $S$ and a forward invariant subset $B \subseteq H$, any strict
Lyapunov function $\Phi$ on $B$ is antitone along every forward trajectory $t \mapsto \Phi(S_t x)$
for $x \in B$ and $t \in [0, \infty)$. -/
lemma IsStrictLyapunovFunction.antitoneOn_orbit {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {B : Set H} (hB_inv : IsForwardInvariant S B) {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S B Φ) {x : H} (hx : x ∈ B) :
    AntitoneOn (fun t : ℝ ↦ Φ (S t x)) (Ici 0) := by
  intro s hs t _ hst
  have hsub : 0 ≤ t - s := sub_nonneg.mpr hst
  have h_eq : S t x = S (t - s) (S s x) := by
    rw [← hS.map_add hsub hs x, sub_add_cancel]
  dsimp only
  rw [h_eq]
  exact hΦ.map_le (IsForwardInvariant.mem_of_mem hB_inv hs hx) hsub

/-- If $\Phi$ is a strict Lyapunov function for a continuous semigroup $S$ on a forward invariant
set $B$, and a sequence of trajectory points $S_{\tau_n} x_0$ ($x_0 \in B$, $\tau_n \ge 0$,
$\tau_n \to +\infty$) converges to $a \in B$, then $\Phi(S_t a) = \Phi(a)$ for all $t \ge 0$. -/
lemma lyapunov_eq_of_tendsto_orbit {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {B : Set H} (hB_inv : IsForwardInvariant S B) {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S B Φ) {x₀ a : H} (hx₀ : x₀ ∈ B) (ha : a ∈ B)
    {τ : ℕ → ℝ} (hτ_nonneg : ∀ n, 0 ≤ τ n) (hτ_top : Tendsto τ atTop atTop)
    (h_lim : Tendsto (fun n ↦ S (τ n) x₀) atTop (𝓝 a)) {t : ℝ} (ht : 0 ≤ t) :
    Φ (S t a) = Φ a := by
  refine le_antisymm (hΦ.map_le ha ht) ?_
  have hΦ_tendsto_a : Tendsto (fun n ↦ Φ (S (τ n) x₀)) atTop (𝓝 (Φ a)) := by
    refine (hΦ.continuousOn.continuousWithinAt ha).tendsto.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_lim
      (Eventually.of_forall fun n ↦ IsForwardInvariant.mem_of_mem hB_inv (hτ_nonneg n) hx₀)
  have h_lower : ∀ s ≥ (0 : ℝ), Φ a ≤ Φ (S s x₀) := by
    intro s hs
    refine le_of_tendsto hΦ_tendsto_a ?_
    filter_upwards [hτ_top.eventually (eventually_ge_atTop s)] with n hsn
    exact hΦ.antitoneOn_orbit hS hB_inv hx₀ hs (hτ_nonneg n) hsn
  have hSt_lim : Tendsto (fun n ↦ S t (S (τ n) x₀)) atTop (𝓝 (S t a)) :=
    ((hS.continuous_map ht).tendsto a).comp h_lim
  have hΦ_tendsto_Sta : Tendsto (fun n ↦ Φ (S t (S (τ n) x₀))) atTop (𝓝 (Φ (S t a))) := by
    refine (hΦ.continuousOn.continuousWithinAt
      (IsForwardInvariant.mem_of_mem hB_inv ht ha)).tendsto.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSt_lim
      (Eventually.of_forall fun n ↦
        IsForwardInvariant.mem_of_mem hB_inv ht
          (IsForwardInvariant.mem_of_mem hB_inv (hτ_nonneg n) hx₀))
  refine ge_of_tendsto hΦ_tendsto_Sta (Eventually.of_forall fun n ↦ ?_)
  rw [← hS.map_add ht (hτ_nonneg n) x₀]
  exact h_lower (t + τ n) (add_nonneg ht (hτ_nonneg n))

/-- **LaSalle invariance along convergent trajectory subsequences**: if $\Phi$ is a strict Lyapunov
function for a continuous semigroup $S$ on a forward invariant set $B$, and $S_{\tau_n} x_0 \to
a \in B$ with $x_0 \in B$, $\tau_n \ge 0$, and $\tau_n \to +\infty$, then $a$ is a stationary point
of $S$. -/
theorem isStationaryPoint_of_tendsto_orbit_of_isStrictLyapunovFunction {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B : Set H} (hB_inv : IsForwardInvariant S B) {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S B Φ) {x₀ a : H} (hx₀ : x₀ ∈ B) (ha : a ∈ B)
    {τ : ℕ → ℝ} (hτ_nonneg : ∀ n, 0 ≤ τ n) (hτ_top : Tendsto τ atTop atTop)
    (h_lim : Tendsto (fun n ↦ S (τ n) x₀) atTop (𝓝 a)) :
    IsStationaryPoint S a :=
  hΦ.isStationaryPoint_of_forall_eq ha fun _ ht ↦
    lyapunov_eq_of_tendsto_orbit hS hB_inv hΦ hx₀ ha hτ_nonneg hτ_top h_lim ht

/-- A dynamical system $(S_t, H)$ is a gradient system if $(S_t, H)$ is a continuous semigroup and
possesses a global strict Lyapunov function $\Phi : H \to \mathbb{R}$ on $H$. -/
def IsGradientSystem (S : ℝ → H → H) : Prop :=
  IsContinuousSemigroup S ∧ ∃ Φ : H → ℝ, IsStrictLyapunovFunction S univ Φ

/-- Function-level definitional equality for `Dynamics.Semigroup.IsGradientSystem`. -/
lemma isGradientSystem_def :
    IsGradientSystem (H := H) =
      fun S ↦ IsContinuousSemigroup S ∧ ∃ Φ : H → ℝ, IsStrictLyapunovFunction S univ Φ :=
  rfl

/-- A family $S : \mathbb{R} \to H \to H$ is a gradient system on $H$ if and only if $S$ is a
continuous semigroup and admits a global strict Lyapunov function $\Phi : H \to \mathbb{R}$ on
$H$. -/
@[simp, grind =]
lemma isGradientSystem_iff {S : ℝ → H → H} :
    IsGradientSystem S ↔
      IsContinuousSemigroup S ∧ ∃ Φ : H → ℝ, IsStrictLyapunovFunction S univ Φ :=
  Iff.rfl

/-- Every gradient system $(S_t, H)$ is a continuous dynamical semigroup. -/
lemma IsGradientSystem.isContinuousSemigroup {S : ℝ → H → H} (hS : IsGradientSystem S) :
    IsContinuousSemigroup S :=
  hS.1

/-- Every gradient system $(S_t, H)$ admits a global strict Lyapunov function on $H$. -/
lemma IsGradientSystem.exists_isStrictLyapunovFunction {S : ℝ → H → H} (hS : IsGradientSystem S) :
    ∃ Φ : H → ℝ, IsStrictLyapunovFunction S univ Φ :=
  hS.2

end TopologicalLyapunov

/-! ### Global-attractor inclusion and LaSalle invariance on pseudometric and metric spaces -/

section PseudoMetricLaSalle

open Set Filter Bornology

variable {H : Type*} [PseudoMetricSpace H]

/-- Every stationary point of $S$ belongs to any global attractor $A \subseteq H$ of $(S_t, H)$. -/
theorem stationarySet_subset_of_isGlobalAttractor {S : ℝ → H → H} {A : Set H}
    (hA : IsGlobalAttractor S A) :
    stationarySet S ⊆ A := by
  intro z hz
  have hz_inv : IsStrictlyInvariant S {z} := by
    rw [isStrictlyInvariant_iff]
    intro t ht
    ext y
    simp [hz ht, eq_comm]
  exact subset_of_isStrictlyInvariant_of_uniformlyAttracts hz_inv hA.isClosed
    (hA.uniformlyAttracts isBounded_singleton) (mem_singleton z)

/-- **LaSalle invariance principle for $\omega$-limit sets**: on a pseudometric space $H$, if
$B \subseteq H$ is closed and forward invariant under a continuous semigroup $S$, and
$\Phi : H \to \mathbb{R}$ is a strict Lyapunov function for $S$ on $B$, then for every $x_0 \in B$
the $\omega$-limit set $\omega(\{x_0\})$ consists entirely of stationary points of $S$. -/
theorem omegaLimit_singleton_subset_stationarySet_of_isStrictLyapunovFunction
    {S : ℝ → H → H} (hS : IsContinuousSemigroup S) {B : Set H}
    (hB_closed : IsClosed B) (hB_inv : IsForwardInvariant S B) {Φ : H → ℝ}
    (hΦ : IsStrictLyapunovFunction S B Φ) {x₀ : H} (hx₀ : x₀ ∈ B) :
    omegaLimit atTop S {x₀} ⊆ stationarySet S := by
  intro a ha
  have ha_B : a ∈ B := by
    have ha_cl : a ∈ closure B := by
      have h_sub : tailOrbit S {x₀} 0 ⊆ B := by
        intro _ hy
        rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, _, rfl, rfl⟩
        exact IsForwardInvariant.mem_of_mem hB_inv hτ hx₀
      exact closure_mono h_sub (omegaLimit_subset_closure_tailOrbit S {x₀} le_rfl ha)
    rwa [hB_closed.closure_eq] at ha_cl
  rcases exists_seq_tendsto_of_mem_omegaLimit_singleton ha with ⟨τ, hτ_nonneg, hτ_top, h_lim⟩
  exact isStationaryPoint_of_tendsto_orbit_of_isStrictLyapunovFunction
    hS hB_inv hΦ hx₀ ha_B hτ_nonneg hτ_top h_lim

end PseudoMetricLaSalle

section MetricLaSalle

variable {M : Type*} [MetricSpace M]

/-- Every stationary point of $S$ belongs to any compact global attractor $A \subseteq M$ of
$(S_t, M)$ on a metric space $M$. -/
theorem stationarySet_subset_of_isCompactGlobalAttractor {S : ℝ → M → M} {A : Set M}
    (hA : IsCompactGlobalAttractor S A) :
    stationarySet S ⊆ A :=
  stationarySet_subset_of_isGlobalAttractor hA.isGlobalAttractor

end MetricLaSalle

/-! ### Concrete witnesses and counterexamples on real normed spaces and the plane -/

section NormedLyapunovWitnesses

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any $\gamma \ne 0$, the stationary set of the linear contraction flow
$S_\gamma(t)(x) = e^{-\gamma t} x$ on a real normed space $E$ is the singleton $\{0\}$. -/
theorem stationarySet_expContractionFlow {γ : ℝ} (hγ : γ ≠ 0) :
    stationarySet (expContractionFlow (E := E) γ) = {0} := by
  ext x
  simp only [mem_stationarySet_iff, isStationaryPoint_iff, mem_singleton_iff,
    expContractionFlow_apply]
  constructor
  · intro hx
    have h1 := hx zero_le_one
    rw [mul_one] at h1
    have hsub : (Real.exp (-γ) - 1) • x = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp hsub with hexp | hx0
    · exfalso
      have h_eq : Real.exp (-γ) = 1 := sub_eq_zero.mp hexp
      exact hγ (neg_eq_zero.mp ((Real.exp_eq_one_iff (-γ)).mp h_eq))
    · exact hx0
  · rintro rfl _ _
    exact smul_zero _

/-- Concrete witness: for any $\gamma > 0$, the squared norm $\Phi(x) = \|x\|^2$ is a global
strict Lyapunov function for the linear exponential contraction flow
$S_\gamma(t)(x) = e^{-\gamma t} x$ on any real normed space $E$. -/
theorem isStrictLyapunovFunction_norm_sq_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsStrictLyapunovFunction (expContractionFlow (E := E) γ) univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨(continuous_norm.pow 2).continuousOn, ?_, ?_⟩
  · intro x _ t ht
    dsimp only
    rw [norm_expContractionFlow, mul_pow]
    have hexp_le : Real.exp (-γ * t) ^ 2 ≤ 1 := by
      have h1 : Real.exp (-γ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht)
      nlinarith [Real.exp_pos (-γ * t)]
    nlinarith [sq_nonneg ‖x‖]
  · intro x _ heq
    have h1 := heq zero_le_one
    dsimp only at h1
    rw [norm_expContractionFlow, mul_one, mul_pow] at h1
    have hx0 : x = 0 := by
      by_contra hx_ne
      have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
      have hexp_lt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
      have hexp_sq_lt : Real.exp (-γ) ^ 2 < 1 := by nlinarith [Real.exp_pos (-γ)]
      nlinarith
    subst hx0
    rw [isStationaryPoint_iff]
    intro _ _
    simp only [expContractionFlow_apply, smul_zero]

/-- Concrete witness: for any $\gamma > 0$, the linear exponential contraction flow
$S_\gamma(t)(x) = e^{-\gamma t} x$ is a gradient dynamical system on any real normed space $E$. -/
theorem isGradientSystem_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsGradientSystem (expContractionFlow (E := E) γ) :=
  ⟨isContinuousSemigroup_expContractionFlow γ,
    ⟨fun x : E ↦ ‖x‖ ^ 2, isStrictLyapunovFunction_norm_sq_expContractionFlow hγ⟩⟩

/-- Concrete non-tautology witness: on any nontrivial real normed space $E$, the constant function
$\Phi(x) = 1$ is not a strict Lyapunov function for the linear contraction flow with rate
$\gamma = 1$ on $E$. -/
theorem not_isStrictLyapunovFunction_const_one_expContractionFlow [Nontrivial E] :
    ¬ IsStrictLyapunovFunction (expContractionFlow (E := E) 1) univ (fun _ : E ↦ (1 : ℝ)) := by
  intro hΦ
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  have hv_stat : v ∈ stationarySet (expContractionFlow (E := E) 1) :=
    hΦ.isStationaryPoint_of_forall_eq (mem_univ v) (fun _ _ ↦ rfl)
  rw [stationarySet_expContractionFlow one_ne_zero, mem_singleton_iff] at hv_stat
  exact hv hv_stat

end NormedLyapunovWitnesses

section PlanarRotationWitness

open Set Filter Topology

/-- Concrete non-tautology witness: $(1 : \mathbb{R})$ is not a stationary point of the linear
contraction flow with rate $\gamma = 1$ on $\mathbb{R}$. -/
theorem not_isStationaryPoint_one_expContractionFlow :
    ¬ IsStationaryPoint (expContractionFlow (E := ℝ) 1) (1 : ℝ) := by
  intro h
  have hmem : (1 : ℝ) ∈ stationarySet (expContractionFlow (E := ℝ) 1) := h
  rw [stationarySet_expContractionFlow one_ne_zero, mem_singleton_iff] at hmem
  exact one_ne_zero hmem

/-- Concrete non-tautology witness: the constant family $S_t x = 1$ on $\mathbb{R}$ is not a
gradient system. -/
theorem not_isGradientSystem_const_one :
    ¬ IsGradientSystem (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) := by
  intro hG
  exact one_ne_zero (hG.isContinuousSemigroup.map_zero 0)

/-- The planar rotation flow
$R_t(x_1, x_2) = (x_1 \cos t - x_2 \sin t,\, x_1 \sin t + x_2 \cos t)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarRotationFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos t - p.2 * Real.sin t, p.1 * Real.sin t + p.2 * Real.cos t)

/-- Function-level definitional equality for `Dynamics.Semigroup.planarRotationFlow`. -/
lemma planarRotationFlow_def :
    planarRotationFlow =
      fun t p ↦ (p.1 * Real.cos t - p.2 * Real.sin t, p.1 * Real.sin t + p.2 * Real.cos t) :=
  rfl

/-- Pointwise evaluation of the planar rotation flow on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarRotationFlow_apply (t : ℝ) (p : ℝ × ℝ) :
    planarRotationFlow t p =
      (p.1 * Real.cos t - p.2 * Real.sin t, p.1 * Real.sin t + p.2 * Real.cos t) :=
  rfl

/-- First coordinate of the planar rotation flow on $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
lemma planarRotationFlow_fst (t : ℝ) (p : ℝ × ℝ) :
    (planarRotationFlow t p).1 = p.1 * Real.cos t - p.2 * Real.sin t :=
  rfl

/-- Second coordinate of the planar rotation flow on $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
lemma planarRotationFlow_snd (t : ℝ) (p : ℝ × ℝ) :
    (planarRotationFlow t p).2 = p.1 * Real.sin t + p.2 * Real.cos t :=
  rfl

/-- At time $t = 0$, the planar rotation flow acts as the identity on
$\mathbb{R} \times \mathbb{R}$. -/
lemma planarRotationFlow_zero (p : ℝ × ℝ) : planarRotationFlow 0 p = p :=
  Prod.ext (by simp) (by simp)

/-- The planar rotation flow satisfies the group law $R_{t + s} = R_t \circ R_s$ on
$\mathbb{R} \times \mathbb{R}$. -/
lemma planarRotationFlow_add (t s : ℝ) (p : ℝ × ℝ) :
    planarRotationFlow (t + s) p = planarRotationFlow t (planarRotationFlow s p) :=
  Prod.ext
    (by
      simp only [planarRotationFlow_fst, planarRotationFlow_snd, Real.cos_add, Real.sin_add]
      ring)
    (by
      simp only [planarRotationFlow_fst, planarRotationFlow_snd, Real.cos_add, Real.sin_add]
      ring)

/-- The planar rotation flow is a continuous dynamical semigroup on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isContinuousSemigroup_planarRotationFlow :
    IsContinuousSemigroup planarRotationFlow := by
  refine ⟨planarRotationFlow_zero, fun t s _ _ p ↦ planarRotationFlow_add t s p, fun t _ ↦ ?_⟩
  rw [funext (planarRotationFlow_apply t)]
  fun_prop

/-- Periodicity of the planar rotation flow at $t = 2\pi$. -/
lemma planarRotationFlow_two_pi (p : ℝ × ℝ) :
    planarRotationFlow (2 * Real.pi) p = p :=
  Prod.ext (by simp) (by simp)

/-- Periodicity of the planar rotation flow at integer multiples $2\pi n$ ($n \in \mathbb{N}$). -/
lemma planarRotationFlow_nat_mul_two_pi (n : ℕ) (p : ℝ × ℝ) :
    planarRotationFlow ((n : ℝ) * (2 * Real.pi)) p = p := by
  induction n with
  | zero => simp [planarRotationFlow_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, planarRotationFlow_add, planarRotationFlow_two_pi, ih]

/-- Concrete non-tautology witness: the planar rotation flow is a continuous dynamical semigroup on
$\mathbb{R} \times \mathbb{R}$ that is not a gradient system. -/
theorem not_isGradientSystem_planarRotationFlow :
    ¬ IsGradientSystem planarRotationFlow := by
  intro hG
  rcases hG.exists_isStrictLyapunovFunction with ⟨Φ, hΦ⟩
  let τ : ℕ → ℝ := fun n ↦ (n : ℝ) * (2 * Real.pi)
  have hτ_nonneg : ∀ n, 0 ≤ τ n := fun _ ↦ by positivity
  have hτ_top : Tendsto τ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h_lim : Tendsto (fun n ↦ planarRotationFlow (τ n) (1, 0)) atTop (𝓝 ((1, 0) : ℝ × ℝ)) := by
    simp_rw [τ, planarRotationFlow_nat_mul_two_pi]
    exact tendsto_const_nhds
  have h_stat : IsStationaryPoint planarRotationFlow (1, 0) :=
    isStationaryPoint_of_tendsto_orbit_of_isStrictLyapunovFunction
      hG.isContinuousSemigroup (isForwardInvariant_univ planarRotationFlow) hΦ (mem_univ _)
      (mem_univ _) hτ_nonneg hτ_top h_lim
  have h_pi : (planarRotationFlow Real.pi (1, 0)).1 = ((1, 0) : ℝ × ℝ).1 :=
    congr_arg Prod.fst (h_stat Real.pi_pos.le)
  simp only [planarRotationFlow_fst, Real.cos_pi, Real.sin_pi, mul_neg, mul_one, mul_zero,
    sub_zero] at h_pi
  linarith

end PlanarRotationWitness

end Dynamics.Semigroup
