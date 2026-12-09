/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Dynamics/Semigroup/OmegaLimit.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Dynamics/Semigroup/OmegaLimit.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.Dynamics.OmegaLimit

/-!
# Tail Orbits, Absorbing Tail-Orbit Reduction, and Omega-Limit Sets

This module develops tail orbits, $\omega$-limit set characterizations, canonical forward-invariant
absorbing tail orbits, and sequential cluster-point extraction for continuous-time dynamical
semigroups on sets, topological spaces, pseudometric spaces, and real normed spaces:
1. Tail orbits `Dynamics.Semigroup.tailOrbit` ($\gamma_t^+(B) = \bigcup_{\tau \ge t} S_\tau(B)$),
   monotonicity in $B$, antitonicity in $t$, and equality $\gamma_t^+(B) = S_t(B)$ on forward
   invariant subsets of continuous semigroups.
2. Topological $\omega$-limit characterizations identifying `omegaLimit` as $t \to +\infty$ in
   $\mathbb{R}$ with $\bigcap_{t \ge 0} \overline{\gamma_t^+(B)}$, with the $\omega$-limit in
   $\mathbb{R}_{\ge 0}$, and (on singletons $\{x_0\}$) with `{y | MapClusterPt y atTop (S · x₀)}`,
   together with forward invariance of tail orbits and sequential cluster-point inclusion in
   $\omega(B)$.
3. Sequential extraction in $\omega(B)$ on pseudometric spaces, the canonical self-absorption time
   `Dynamics.Semigroup.selfAbsorptionTime` and forward-invariant bounded absorbing tail orbit
   `Dynamics.Semigroup.absorbingTailOrbit` ($B_1 = \gamma_{t_0}^+(B_0)$ with
   $\omega(B_1) = \omega(B_0)$), inclusion $\omega(B) \subseteq K$ in closed uniformly attracting
   sets, compactness and uniform attraction of $\omega(D)$ from asymptotic sequential compactness,
   and concrete $\omega$-limit computations and non-vacuity witnesses for
   `PaperLib.Dynamics.Semigroup.expContractionFlow`.

## Main declarations

- `Dynamics.Semigroup.tailOrbit`, `Dynamics.Semigroup.omegaLimit_atTop_eq_biInter_tailOrbit`,
  `Dynamics.Semigroup.omegaLimit_atTop_eq_omegaLimit_nnreal`,
  `Dynamics.Semigroup.omegaLimit_atTop_singleton_eq_setOf_mapClusterPt`,
  `Dynamics.Semigroup.isForwardInvariant_tailOrbit`, `Dynamics.Semigroup.mem_omegaLimit_of_tendsto`:
  tail orbits and topological $\omega$-limit characterizations.
- `Dynamics.Semigroup.exists_seq_tendsto_of_mem_omegaLimit`,
  `Dynamics.Semigroup.exists_seq_tendsto_of_mem_omegaLimit_singleton`: sequential extraction in
  $\omega(B)$ and $\omega(\{x_0\})$.
- `Dynamics.Semigroup.selfAbsorptionTime`, `Dynamics.Semigroup.absorbingTailOrbit`,
  `Dynamics.Semigroup.exists_isForwardInvariant_isAbsorbingSet_of_isAbsorbingSet`: canonical
  forward-invariant bounded absorbing tail-orbit reduction preserving $\omega(B_0)$.
- `Dynamics.Semigroup.omegaLimit_subset_of_uniformlyAttracts`,
  `Dynamics.Semigroup.exists_subseq_tendsto_omegaLimit_of_uniformlyAttracts`,
  `Dynamics.Semigroup.isCompact_omegaLimit_of_seq_compact`,
  `Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_seq_compact`: $\omega$-limit inclusion,
  trajectory subsequence extraction, compactness, and uniform attraction.
- `Dynamics.Semigroup.omegaLimit_closedBall_expContractionFlow`,
  `Dynamics.Semigroup.omegaLimit_closedBall_one_expContractionFlow`,
  `Dynamics.Semigroup.exists_mem_not_mem_omegaLimit_closedBall_expContractionFlow`: concrete
  $\omega$-limit evaluation and `[Nontrivial]` separation witnesses for
  `PaperLib.Dynamics.Semigroup.expContractionFlow`.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Tail orbits -/

section TailOrbit

open Set

variable {H : Type*}

/-- The tail orbit $\gamma_t^+(B) = \bigcup_{\tau \ge t} S_\tau(B)$ of a subset $B \subseteq H$
under $S : \mathbb{R} \to H \to H$ starting at time $t \in \mathbb{R}$. -/
def tailOrbit (S : ℝ → H → H) (B : Set H) (t : ℝ) : Set H :=
  ⋃ τ ≥ t, S τ '' B

/-- Function-level definitional equality for `Dynamics.Semigroup.tailOrbit`. -/
lemma tailOrbit_def (S : ℝ → H → H) (B : Set H) (t : ℝ) :
    tailOrbit S B t = ⋃ τ ≥ t, S τ '' B :=
  rfl

/-- Pointwise membership characterization for the tail orbit $\gamma_t^+(B)$. -/
@[simp, grind =]
lemma mem_tailOrbit_iff {S : ℝ → H → H} {B : Set H} {t : ℝ} {y : H} :
    y ∈ tailOrbit S B t ↔ ∃ τ ≥ t, ∃ x ∈ B, S τ x = y := by
  simp [tailOrbit_def]

/-- The tail orbit of the empty set $\emptyset \subseteq H$ at any time $t \in \mathbb{R}$ is
empty. -/
@[simp, grind =]
lemma tailOrbit_empty (S : ℝ → H → H) (t : ℝ) :
    tailOrbit S (∅ : Set H) t = ∅ := by
  ext y
  simp [mem_tailOrbit_iff]

/-- The tail orbit $\gamma_t^+(B)$ coincides with the binary image $S([t, \infty) \times B)$. -/
lemma tailOrbit_eq_image2 (S : ℝ → H → H) (B : Set H) (t : ℝ) :
    tailOrbit S B t = image2 S (Ici t) B := by
  ext y
  simp [mem_tailOrbit_iff, mem_image2]

/-- The time-$t$ image $S_t(B)$ is contained in the tail orbit $\gamma_t^+(B)$. -/
lemma subset_tailOrbit_self (S : ℝ → H → H) (B : Set H) (t : ℝ) :
    S t '' B ⊆ tailOrbit S B t := by
  rintro y ⟨x, hx, rfl⟩
  exact mem_tailOrbit_iff.mpr ⟨t, le_rfl, x, hx, rfl⟩

/-- Monotonicity of the tail orbit $\gamma_t^+(B)$ with respect to the subset $B$. -/
lemma tailOrbit_mono (S : ℝ → H → H) {B₁ B₂ : Set H} (h : B₁ ⊆ B₂) (t : ℝ) :
    tailOrbit S B₁ t ⊆ tailOrbit S B₂ t := by
  intro y hy
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  exact mem_tailOrbit_iff.mpr ⟨τ, hτ, x, h hx, rfl⟩

/-- Antitonicity of the tail orbit $\gamma_t^+(B)$ with respect to the starting time $t$. -/
lemma tailOrbit_anti (S : ℝ → H → H) (B : Set H) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    tailOrbit S B t₂ ⊆ tailOrbit S B t₁ := by
  intro y hy
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  exact mem_tailOrbit_iff.mpr ⟨τ, h.trans hτ, x, hx, rfl⟩

/-- If $B \subseteq H$ is forward invariant under $S$, then $\gamma_0^+(B) \subseteq B$. -/
lemma tailOrbit_zero_subset_of_isForwardInvariant {S : ℝ → H → H} {B : Set H}
    (hB : IsForwardInvariant S B) :
    tailOrbit S B 0 ⊆ B := by
  intro y hy
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  exact IsForwardInvariant.mem_of_mem hB hτ hx

/-- If $B \subseteq H$ is forward invariant under $S$, then $\gamma_t^+(B) \subseteq B$ for all
$t \ge 0$. -/
lemma tailOrbit_subset_of_isForwardInvariant {S : ℝ → H → H} {B : Set H}
    (hB : IsForwardInvariant S B) {t : ℝ} (ht : 0 ≤ t) :
    tailOrbit S B t ⊆ B :=
  (tailOrbit_anti S B ht).trans (tailOrbit_zero_subset_of_isForwardInvariant hB)

end TailOrbit

/-! ### Topological characterizations of $\omega$-limit sets -/

section OmegaLimitTopological

open Set Filter Topology

variable {H : Type*} [TopologicalSpace H]

/-- The filter $\omega$-limit set $\omega(B)$ as $t \to +\infty$ in $\mathbb{R}$ coincides with the
intersection of the closed tail orbits $\bigcap_{t \ge 0} \overline{\gamma_t^+(B)}$. -/
theorem omegaLimit_atTop_eq_biInter_tailOrbit (S : ℝ → H → H) (B : Set H) :
    omegaLimit atTop S B = ⋂ t ≥ (0 : ℝ), closure (tailOrbit S B t) := by
  ext a
  simp only [omegaLimit_def, mem_iInter, tailOrbit_eq_image2]
  constructor
  · exact fun h t _ ↦ h (Ici t) (Ici_mem_atTop t)
  · intro h u hu
    rcases mem_atTop_sets.mp hu with ⟨T, hT⟩
    refine closure_mono (image2_subset (fun τ hτ ↦ ?_) Subset.rfl)
      (h (max T 0) (le_max_right T 0))
    exact hT τ ((le_max_left T 0).trans (mem_Ici.mp hτ))

/-- The filter $\omega$-limit set $\omega(B)$ as $t \to +\infty$ in $\mathbb{R}$ coincides with the
filter $\omega$-limit as $t \to +\infty$ in $\mathbb{R}_{\ge 0}$. -/
theorem omegaLimit_atTop_eq_omegaLimit_nnreal (S : ℝ → H → H) (B : Set H) :
    omegaLimit atTop S B = omegaLimit (atTop : Filter NNReal) (fun t : NNReal ↦ S t) B := by
  rw [omegaLimit_atTop_eq_biInter_tailOrbit]
  ext a
  simp only [omegaLimit_def, mem_iInter, tailOrbit_eq_image2]
  constructor
  · intro h u hu
    rcases mem_atTop_sets.mp hu with ⟨T, hT⟩
    refine closure_mono ?_ (h T T.coe_nonneg)
    rintro y ⟨τ, hτ : (T : ℝ) ≤ τ, x, hx, rfl⟩
    have hτ0 : 0 ≤ τ := T.coe_nonneg.trans hτ
    refine ⟨Real.toNNReal τ, hT (Real.toNNReal τ) ((Real.le_toNNReal_iff_coe_le hτ0).mpr hτ),
      x, hx, ?_⟩
    dsimp only
    rw [Real.coe_toNNReal τ hτ0]
  · intro h t _
    refine closure_mono ?_ (h (Ici (Real.toNNReal t)) (Ici_mem_atTop (Real.toNNReal t)))
    rintro y ⟨τ, hτ : Real.toNNReal t ≤ τ, x, hx, rfl⟩
    exact ⟨τ, Real.toNNReal_le_iff_le_coe.mp hτ, x, hx, rfl⟩

/-- The $\omega$-limit set of a singleton $\{x_0\}$ as $t \to +\infty$ coincides with the set of
cluster points `{y | MapClusterPt y atTop (fun t ↦ S t x₀)}` of the forward trajectory of $x_0$. -/
theorem omegaLimit_atTop_singleton_eq_setOf_mapClusterPt (S : ℝ → H → H) (x₀ : H) :
    omegaLimit atTop S {x₀} = {y | MapClusterPt y atTop fun t ↦ S t x₀} := by
  ext y
  exact mem_omegaLimit_singleton_iff_mapClusterPt atTop S x₀ y

/-- For every $t \ge 0$, the $\omega$-limit set $\omega(B)$ is contained in the closure of the tail
orbit $\gamma_t^+(B)$. -/
lemma omegaLimit_subset_closure_tailOrbit (S : ℝ → H → H) (B : Set H) {t : ℝ} (ht : 0 ≤ t) :
    omegaLimit atTop S B ⊆ closure (tailOrbit S B t) := by
  rw [omegaLimit_atTop_eq_biInter_tailOrbit]
  exact iInter₂_subset t ht

/-- The $\omega$-limit set of the empty set $\emptyset \subseteq H$ as $t \to +\infty$ is empty. -/
@[simp, grind =]
lemma omegaLimit_empty (S : ℝ → H → H) :
    omegaLimit atTop S (∅ : Set H) = ∅ := by
  refine subset_empty_iff.mp ?_
  simpa using omegaLimit_subset_closure_tailOrbit S (∅ : Set H) (le_rfl : (0 : ℝ) ≤ 0)

/-- For a continuous semigroup $S$ and a forward invariant subset $B \subseteq H$, the tail orbit
$\gamma_t^+(B)$ coincides with $S_t(B)$ for every $t \ge 0$. -/
lemma tailOrbit_eq_image_of_isForwardInvariant {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B : Set H} (hB : IsForwardInvariant S B)
    {t : ℝ} (ht : 0 ≤ t) :
    tailOrbit S B t = S t '' B := by
  refine Subset.antisymm ?_ (subset_tailOrbit_self S B t)
  intro y hy
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  have hsub : 0 ≤ τ - t := sub_nonneg.mpr hτ
  have h1 : S τ x = S (t + (τ - t)) x := by rw [add_sub_cancel]
  rw [h1, hS.map_add ht hsub x]
  exact ⟨S (τ - t) x, IsForwardInvariant.mem_of_mem hB hsub hx, rfl⟩

/-- If $B \subseteq H$ is forward invariant under $S$, then $\omega(B) \subseteq \overline{B}$. -/
lemma omegaLimit_subset_closure_of_isForwardInvariant {S : ℝ → H → H} {B : Set H}
    (hB : IsForwardInvariant S B) :
    omegaLimit atTop S B ⊆ closure B :=
  (omegaLimit_subset_closure_tailOrbit S B le_rfl).trans
    (closure_mono (tailOrbit_subset_of_isForwardInvariant hB le_rfl))

/-- For any continuous semigroup $S$ and any $t_0 \ge 0$, the tail orbit $\gamma_{t_0}^+(B)$ is
forward invariant under $S$. -/
lemma isForwardInvariant_tailOrbit {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    (B : Set H) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsForwardInvariant S (tailOrbit S B t₀) := by
  rw [isForwardInvariant_iff_image_subset]
  rintro t ht w ⟨z, hz, rfl⟩
  rcases mem_tailOrbit_iff.mp hz with ⟨τ, hτ, x, hx, rfl⟩
  refine mem_tailOrbit_iff.mpr ⟨t + τ, by linarith, x, hx, ?_⟩
  exact hS.map_add ht (ht₀.trans hτ) x

/-- If $t_n \to +\infty$, $x_n \in B$ eventually, and $S_{t_n} x_n \to a$, then
$a \in \omega(B)$. -/
lemma mem_omegaLimit_of_tendsto {S : ℝ → H → H} {B : Set H} {t : ℕ → ℝ} {x : ℕ → H} {a : H}
    (ht : Tendsto t atTop atTop) (hx : ∀ᶠ n in atTop, x n ∈ B)
    (ha : Tendsto (fun n ↦ S (t n) (x n)) atTop (𝓝 a)) :
    a ∈ omegaLimit atTop S B := by
  rw [omegaLimit_atTop_eq_biInter_tailOrbit, mem_iInter₂]
  intro T _
  refine mem_closure_of_tendsto ha ?_
  filter_upwards [ht.eventually (eventually_ge_atTop T), hx] with n htn hxn
  exact mem_tailOrbit_iff.mpr ⟨t n, htn, x n, hxn, rfl⟩

end OmegaLimitTopological

/-! ### Absorbing tail orbits and sequential $\omega$-limit extraction -/

section OmegaLimitMetric

open Set Filter Topology Bornology Metric
open scoped ENNReal

variable {H : Type*} [PseudoMetricSpace H]

private lemma exists_dist_lt_of_mem_omegaLimit {S : ℝ → H → H} {B : Set H} {a : H}
    (ha : a ∈ omegaLimit atTop S B) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ τ ≥ T, ∃ x ∈ B, dist (S τ x) a < ε := by
  have han : a ∈ closure (tailOrbit S B T) := omegaLimit_subset_closure_tailOrbit S B hT ha
  rcases Metric.mem_closure_iff.mp han ε hε with ⟨y, hy, hay⟩
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  rw [dist_comm] at hay
  exact ⟨τ, hτ, x, hx, hay⟩

/-- Sequential extraction in $\omega(B)$ on a pseudometric space: if $a \in \omega(B)$ and
$T_n \ge 0$ satisfies $T_n \to +\infty$, there exist sequences $\tau_n \ge T_n$ (so
$\tau_n \to +\infty$) and $x_n \in B$ such that $S_{\tau_n} x_n \to a$. -/
lemma exists_seq_tendsto_of_mem_omegaLimit {S : ℝ → H → H} {B : Set H} {a : H}
    (ha : a ∈ omegaLimit atTop S B) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    (hT_top : Tendsto T atTop atTop) :
    ∃ τ : ℕ → ℝ, ∃ x : ℕ → H, (∀ n, T n ≤ τ n) ∧ (∀ n, x n ∈ B) ∧
      Tendsto τ atTop atTop ∧ Tendsto (fun n ↦ S (τ n) (x n)) atTop (𝓝 a) := by
  have h_approx : ∀ n : ℕ, ∃ τ ≥ T n, ∃ x ∈ B, dist (S τ x) a < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_dist_lt_of_mem_omegaLimit ha (hT_nonneg n) (by positivity)
  choose τ hτ x hx hdist using h_approx
  refine ⟨τ, x, hτ, hx, tendsto_atTop_mono hτ hT_top, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
  exact (hdist n).trans hn

/-- Singleton specialization of sequential extraction in $\omega(\{x_0\})$: if
$a \in \omega(\{x_0\})$, there exists a sequence $\tau_n \ge 0$ with $\tau_n \to +\infty$ such
that $S_{\tau_n} x_0 \to a$. -/
lemma exists_seq_tendsto_of_mem_omegaLimit_singleton {S : ℝ → H → H} {x₀ a : H}
    (ha : a ∈ omegaLimit atTop S {x₀}) :
    ∃ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) ∧ Tendsto τ atTop atTop ∧
      Tendsto (fun n ↦ S (τ n) x₀) atTop (𝓝 a) := by
  rcases exists_seq_tendsto_of_mem_omegaLimit ha (fun n : ℕ ↦ Nat.cast_nonneg n)
      tendsto_natCast_atTop_atTop with
    ⟨τ, x, hτ, hx, hτ_top, hlim⟩
  refine ⟨τ, fun n ↦ (Nat.cast_nonneg n).trans (hτ n), hτ_top, ?_⟩
  have hxeq : ∀ n, x n = x₀ := fun n ↦ mem_singleton_iff.mp (hx n)
  simpa only [hxeq] using hlim

/-- A chosen self-absorption time $t_0 \ge 0$ for a bounded absorbing set $B_0 \subseteq H$ under
$S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ (satisfying $S_t(B_0) \subseteq B_0$ for
all $t \ge t_0$), and equal to $0$ when $B_0$ is not a bounded absorbing set. -/
noncomputable def selfAbsorptionTime (S : ℝ → H → H) (B₀ : Set H) : ℝ :=
  @dite ℝ (IsBounded B₀ ∧ IsAbsorbingSet S B₀) (Classical.propDecidable _)
    (fun h ↦ ((isAbsorbingSet_iff.mp h.2) B₀ h.1).choose) (fun _ ↦ 0)

/-- Function-level definitional equality for `Dynamics.Semigroup.selfAbsorptionTime`. -/
lemma selfAbsorptionTime_def (S : ℝ → H → H) (B₀ : Set H) :
    selfAbsorptionTime S B₀ =
      @dite ℝ (IsBounded B₀ ∧ IsAbsorbingSet S B₀) (Classical.propDecidable _)
        (fun h ↦ ((isAbsorbingSet_iff.mp h.2) B₀ h.1).choose) (fun _ ↦ 0) :=
  rfl

/-- The chosen self-absorption time $t_0(B_0)$ is nonnegative. -/
lemma selfAbsorptionTime_nonneg (S : ℝ → H → H) (B₀ : Set H) :
    0 ≤ selfAbsorptionTime S B₀ := by
  rw [selfAbsorptionTime_def]
  split_ifs with h
  · exact ((isAbsorbingSet_iff.mp h.2) B₀ h.1).choose_spec.1
  · exact le_rfl

/-- For a bounded absorbing set $B_0 \subseteq H$, $S_t(B_0) \subseteq B_0$ holds for every
$t \ge \mathrm{selfAbsorptionTime}\;S\;B_0$. -/
lemma image_subset_of_selfAbsorptionTime_le {S : ℝ → H → H} {B₀ : Set H}
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSet S B₀)
    {t : ℝ} (ht : selfAbsorptionTime S B₀ ≤ t) :
    S t '' B₀ ⊆ B₀ := by
  rw [selfAbsorptionTime_def] at ht
  split_ifs at ht with h
  · exact ((isAbsorbingSet_iff.mp h.2) B₀ h.1).choose_spec.2 ht
  · exact (h ⟨hB₀_bdd, hB₀_abs⟩).elim

/-- The canonical absorbing tail orbit $B_1 = \gamma_{t_0}^+(B_0)$ of a subset $B_0 \subseteq H$
under $S : \mathbb{R} \to H \to H$ starting at `Dynamics.Semigroup.selfAbsorptionTime`. -/
noncomputable def absorbingTailOrbit (S : ℝ → H → H) (B₀ : Set H) : Set H :=
  tailOrbit S B₀ (selfAbsorptionTime S B₀)

/-- Function-level definitional equality for `Dynamics.Semigroup.absorbingTailOrbit`. -/
lemma absorbingTailOrbit_def :
    absorbingTailOrbit (H := H) = fun S B₀ ↦ tailOrbit S B₀ (selfAbsorptionTime S B₀) :=
  rfl

/-- Unfolding characterization of the canonical absorbing tail orbit. -/
@[simp, grind =]
lemma absorbingTailOrbit_eq (S : ℝ → H → H) (B₀ : Set H) :
    absorbingTailOrbit S B₀ = tailOrbit S B₀ (selfAbsorptionTime S B₀) :=
  rfl

/-- The canonical absorbing tail orbit $B_1 = \gamma_{t_0}^+(B_0)$ is contained in $B_0$ whenever
$B_0$ is a bounded absorbing set. -/
lemma absorbingTailOrbit_subset {S : ℝ → H → H} {B₀ : Set H}
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSet S B₀) :
    absorbingTailOrbit S B₀ ⊆ B₀ := by
  intro y hy
  rw [absorbingTailOrbit_eq] at hy
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  exact image_subset_of_selfAbsorptionTime_le hB₀_bdd hB₀_abs hτ ⟨x, hx, rfl⟩

/-- The canonical absorbing tail orbit $B_1 = \gamma_{t_0}^+(B_0)$ is bounded whenever $B_0$ is a
bounded absorbing set. -/
lemma isBounded_absorbingTailOrbit {S : ℝ → H → H} {B₀ : Set H}
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSet S B₀) :
    IsBounded (absorbingTailOrbit S B₀) :=
  hB₀_bdd.subset (absorbingTailOrbit_subset hB₀_bdd hB₀_abs)

/-- The canonical absorbing tail orbit $B_1 = \gamma_{t_0}^+(B_0)$ is forward invariant under any
continuous semigroup $S$. -/
lemma isForwardInvariant_absorbingTailOrbit {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) (B₀ : Set H) :
    IsForwardInvariant S (absorbingTailOrbit S B₀) := by
  rw [absorbingTailOrbit_eq]
  exact isForwardInvariant_tailOrbit hS B₀ (selfAbsorptionTime_nonneg S B₀)

/-- The canonical absorbing tail orbit $B_1 = \gamma_{t_0}^+(B_0)$ is an absorbing set for $S$
whenever $(S_t, H)$ is a continuous semigroup and $B_0$ is an absorbing set. -/
lemma isAbsorbingSet_absorbingTailOrbit {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B₀ : Set H} (hB₀_abs : IsAbsorbingSet S B₀) :
    IsAbsorbingSet S (absorbingTailOrbit S B₀) := by
  rw [isAbsorbingSet_iff]
  intro D hD
  rcases isAbsorbingSet_iff.mp hB₀_abs D hD with ⟨t_D, ht_D, hD_abs⟩
  have ht₀ : 0 ≤ selfAbsorptionTime S B₀ := selfAbsorptionTime_nonneg S B₀
  refine ⟨selfAbsorptionTime S B₀ + t_D, add_nonneg ht₀ ht_D, fun t ht y hy ↦ ?_⟩
  rcases hy with ⟨x, hx, rfl⟩
  have h1 : S t x = S (t - t_D + t_D) x := by rw [sub_add_cancel]
  have hts : selfAbsorptionTime S B₀ ≤ t - t_D := by linarith
  rw [absorbingTailOrbit_eq, h1, hS.map_add (ht₀.trans hts) ht_D x]
  exact mem_tailOrbit_iff.mpr ⟨t - t_D, hts, S t_D x, hD_abs le_rfl ⟨x, hx, rfl⟩, rfl⟩

/-- The canonical absorbing tail orbit $B_1 = \gamma_{t_0}^+(B_0)$ has the same $\omega$-limit set
as $B_0$: $\omega(B_1) = \omega(B_0)$. -/
lemma omegaLimit_absorbingTailOrbit {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B₀ : Set H} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSet S B₀) :
    omegaLimit atTop S (absorbingTailOrbit S B₀) = omegaLimit atTop S B₀ := by
  refine Subset.antisymm
    (omegaLimit_mono_right atTop S (absorbingTailOrbit_subset hB₀_bdd hB₀_abs)) ?_
  have ht₀ : 0 ≤ selfAbsorptionTime S B₀ := selfAbsorptionTime_nonneg S B₀
  intro a ha
  rw [omegaLimit_atTop_eq_biInter_tailOrbit, mem_iInter₂] at ha ⊢
  intro t ht
  refine closure_mono ?_ (ha (t + selfAbsorptionTime S B₀) (add_nonneg ht ht₀))
  intro y hy
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  have h1 : S τ x = S (t + (τ - t)) x := by rw [add_sub_cancel]
  have hτt : selfAbsorptionTime S B₀ ≤ τ - t := by linarith
  rw [h1, hS.map_add ht (ht₀.trans hτt) x]
  refine mem_tailOrbit_iff.mpr ⟨t, le_rfl, S (τ - t) x, ?_, rfl⟩
  rw [absorbingTailOrbit_eq]
  exact mem_tailOrbit_iff.mpr ⟨τ - t, hτt, x, hx, rfl⟩

/-- Any bounded absorbing set $B_0$ contains a forward invariant bounded absorbing tail orbit
$B_1 = \gamma_{t_0}^+(B_0) \subseteq B_0$ with $\omega(B_0) = \omega(B_1)$. -/
lemma exists_isForwardInvariant_isAbsorbingSet_of_isAbsorbingSet {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B₀ : Set H} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSet S B₀) :
    ∃ t₀ ≥ 0,
      tailOrbit S B₀ t₀ ⊆ B₀ ∧
        IsBounded (tailOrbit S B₀ t₀) ∧
          IsForwardInvariant S (tailOrbit S B₀ t₀) ∧
            IsAbsorbingSet S (tailOrbit S B₀ t₀) ∧
              omegaLimit atTop S (tailOrbit S B₀ t₀) = omegaLimit atTop S B₀ :=
  ⟨selfAbsorptionTime S B₀, selfAbsorptionTime_nonneg S B₀,
    absorbingTailOrbit_subset hB₀_bdd hB₀_abs,
    isBounded_absorbingTailOrbit hB₀_bdd hB₀_abs,
    isForwardInvariant_absorbingTailOrbit hS B₀,
    isAbsorbingSet_absorbingTailOrbit hS hB₀_abs,
    omegaLimit_absorbingTailOrbit hS hB₀_bdd hB₀_abs⟩

/-- If $K$ is closed and uniformly attracts a bounded forward invariant set $B$, then
$\omega(B) \subseteq K$. -/
lemma omegaLimit_subset_of_uniformlyAttracts {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {B K : Set H} (hB_bdd : IsBounded B) (hB_inv : IsForwardInvariant S B)
    (hK_closed : IsClosed K) (hK_attr : UniformlyAttracts S K B) :
    omegaLimit atTop S B ⊆ K := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp
  · have hK_ne : K.Nonempty := hK_attr.nonempty_of_nonempty hB_ne
    intro a ha
    rw [hK_closed.mem_iff_infDist_zero hK_ne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev := (Metric.tendsto_nhds.mp hK_attr.tendsto_hausdorffSemidist) (ε / 2) hε2
    rcases eventually_atTop.mp hev with ⟨T, hT⟩
    let t := max T 0
    have ht0 : 0 ≤ t := le_max_right T 0
    have htT : T ≤ t := le_max_left T 0
    have hdist_t : hausdorffSemidist (S t '' B) K < ε / 2 := by
      have h := hT t htT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffSemidist_nonneg (S t '' B) K)] at h
      exact h
    have ha_cl : a ∈ closure (S t '' B) := by
      rw [← tailOrbit_eq_image_of_isForwardInvariant hS hB_inv ht0]
      exact omegaLimit_subset_closure_tailOrbit S B ht0 ha
    rcases Metric.mem_closure_iff.mp ha_cl (ε / 2) hε2 with ⟨y, hy, hay⟩
    have hy_bdd : IsBounded (S t '' B) :=
      hB_bdd.subset (isForwardInvariant_iff_image_subset.mp hB_inv ht0)
    have hy_inf : Metric.infDist y K ≤ hausdorffSemidist (S t '' B) K :=
      infDist_le_hausdorffSemidist hy_bdd hy
    have h_tri : Metric.infDist a K ≤ Metric.infDist y K + dist a y :=
      Metric.infDist_le_infDist_add_dist
    linarith

/-- If $K$ is compact and uniformly attracts a bounded forward invariant set $B$, then every
sequence $S_{t_n} x_n$ with $t_n \to +\infty$ and $x_n \in B$ has a subsequence converging to a
point of $\omega(B)$. -/
lemma exists_subseq_tendsto_omegaLimit_of_uniformlyAttracts {S : ℝ → H → H}
    {B K : Set H} (hB_bdd : IsBounded B) (hB_inv : IsForwardInvariant S B)
    (hK_compact : IsCompact K) (hK_attr : UniformlyAttracts S K B)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {x : ℕ → H} (hx : ∀ n, x n ∈ B) :
    ∃ a ∈ omegaLimit atTop S B, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 a) := by
  have hB_ne : B.Nonempty := ⟨x 0, hx 0⟩
  have hK_ne : K.Nonempty := hK_attr.nonempty_of_nonempty hB_ne
  have h_choose : ∀ n : ℕ, ∃ k ∈ K, Metric.infDist (S (t n) (x n)) K = dist (S (t n) (x n)) k :=
    fun n ↦ hK_compact.exists_infDist_eq_dist hK_ne (S (t n) (x n))
  choose k hk_mem hk_dist using h_choose
  rcases hK_compact.isSeqCompact hk_mem with ⟨a, _, φ, hφ_mono, hφ_tendsto⟩
  have htφ : Tendsto (t ∘ φ) atTop atTop := ht.comp hφ_mono.tendsto_atTop
  have hd_tendsto : Tendsto (fun n ↦ dist (S (t (φ n)) (x (φ n))) (k (φ n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      ((hK_attr.tendsto_hausdorffSemidist.comp ht).comp hφ_mono.tendsto_atTop)
    filter_upwards [htφ.eventually (eventually_ge_atTop 0)] with n htn
    rw [← hk_dist (φ n)]
    have h_bdd : IsBounded (S (t (φ n)) '' B) :=
      hB_bdd.subset (isForwardInvariant_iff_image_subset.mp hB_inv htn)
    exact infDist_le_hausdorffSemidist h_bdd ⟨x (φ n), hx (φ n), rfl⟩
  have hy_tendsto : Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds] at hφ_tendsto ⊢
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev₁ := (Metric.tendsto_nhds.mp hd_tendsto) (ε / 2) hε2
    have hev₂ := hφ_tendsto (ε / 2) hε2
    filter_upwards [hev₁, hev₂] with n hn₁ hn₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn₁
    calc
      dist (S (t (φ n)) (x (φ n))) a ≤
          dist (S (t (φ n)) (x (φ n))) (k (φ n)) + dist (k (φ n)) a :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hn₁ hn₂
      _ = ε := add_halves ε
  refine ⟨a, ?_, φ, hφ_mono, hy_tendsto⟩
  exact mem_omegaLimit_of_tendsto htφ (Eventually.of_forall fun n ↦ hx (φ n)) hy_tendsto

/-- If every asymptotic trajectory $S_{t_n} x_n$ ($t_n \to +\infty$, $x_n \in D$) has a convergent
subsequence in $H$, then the limit of that subsequence belongs to $\omega(D)$. -/
lemma exists_omegaLimit_tendsto_of_seq_compact {S : ℝ → H → H} {D : Set H}
    (h_seq : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ (x : ℕ → H), (∀ n, x n ∈ D) →
      ∃ a : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 a))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {x : ℕ → H} (hx : ∀ n, x n ∈ D) :
    ∃ a ∈ omegaLimit atTop S D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 a) := by
  rcases h_seq t ht x hx with ⟨a, φ, hφ_mono, hφ_lim⟩
  exact ⟨a, mem_omegaLimit_of_tendsto (ht.comp hφ_mono.tendsto_atTop)
    (Eventually.of_forall fun n ↦ hx (φ n)) hφ_lim, φ, hφ_mono, hφ_lim⟩

/-- If every asymptotic trajectory $S_{t_n} x_n$ ($t_n \to +\infty$, $x_n \in D$) has a convergent
subsequence in $H$, then $\omega(D)$ is compact. -/
lemma isCompact_omegaLimit_of_seq_compact {S : ℝ → H → H} {D : Set H}
    (h_seq : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ (x : ℕ → H), (∀ n, x n ∈ D) →
      ∃ a : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 a)) :
    IsCompact (omegaLimit atTop S D) := by
  rw [isCompact_iff_isSeqCompact]
  intro a ha
  have h_approx : ∀ n : ℕ, ∃ t ≥ (n : ℝ), ∃ x ∈ D, dist (S t x) (a n) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_dist_lt_of_mem_omegaLimit (ha n) (Nat.cast_nonneg n) (by positivity)
  choose t htn x hxD h_dist using h_approx
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono htn tendsto_natCast_atTop_atTop
  rcases exists_omegaLimit_tendsto_of_seq_compact h_seq ht_top hxD with
    ⟨a_lim, ha_lim, φ, hφ_mono, hφ_tendsto⟩
  refine ⟨a_lim, ha_lim, φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_nhds] at hφ_tendsto ⊢
  intro ε hε
  have h_inv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  filter_upwards [hφ_tendsto (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp h_inv) (ε / 2) (half_pos hε)] with k hk₁ hk₂
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk₂
  have hk_approx := h_dist (φ k)
  calc
    dist (a (φ k)) a_lim ≤
        dist (a (φ k)) (S (t (φ k)) (x (φ k))) + dist (S (t (φ k)) (x (φ k))) a_lim :=
      dist_triangle _ _ _
    _ = dist (S (t (φ k)) (x (φ k))) (a (φ k)) + dist (S (t (φ k)) (x (φ k))) a_lim := by
      rw [dist_comm (a (φ k))]
    _ < 1 / ((φ k : ℝ) + 1) + ε / 2 := add_lt_add hk_approx hk₁
    _ < ε / 2 + ε / 2 := add_lt_add_left hk₂ (ε / 2)
    _ = ε := add_halves ε

/-- If every asymptotic trajectory $S_{t_n} x_n$ ($t_n \to +\infty$, $x_n \in D$) has a convergent
subsequence in $H$, then $\omega(D)$ uniformly attracts $D$. -/
lemma uniformlyAttracts_omegaLimit_of_seq_compact {S : ℝ → H → H} {D : Set H}
    (h_seq : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ (x : ℕ → H), (∀ n, x n ∈ D) →
      ∃ a : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 a)) :
    UniformlyAttracts S (omegaLimit atTop S D) D := by
  rw [uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra h_not
  rw [eventually_atTop] at h_not
  push Not at h_not
  have h_ex :
      ∀ n : ℕ, ∃ t ≥ (n : ℝ), ∃ x ∈ D, ε < Metric.infEDist (S t x) (omegaLimit atTop S D) := by
    intro n
    rcases h_not n with ⟨t, htn, ht_dist⟩
    rcases (lt_hausdorffESemidist_iff.mp ht_dist) with ⟨y, ⟨x, hx, rfl⟩, hlt⟩
    exact ⟨t, htn, x, hx, hlt⟩
  choose t htn x hx h_inf_gt using h_ex
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono htn tendsto_natCast_atTop_atTop
  rcases exists_omegaLimit_tendsto_of_seq_compact h_seq ht_top hx with
    ⟨a, ha, φ, _, hφ_tendsto⟩
  have hev := (EMetric.tendsto_nhds.mp hφ_tendsto) ε hε
  rcases hev.exists with ⟨k, hk⟩
  have hle : Metric.infEDist (S (t (φ k)) (x (φ k))) (omegaLimit atTop S D) ≤
      edist (S (t (φ k)) (x (φ k))) a :=
    Metric.infEDist_le_edist_of_mem ha
  exact not_lt_of_ge hle (hk.trans (h_inf_gt (φ k)))

end OmegaLimitMetric

/-! ### Concrete $\omega$-limit witnesses on real normed spaces -/

section OmegaLimitWitnesses

open Set Filter Topology Bornology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every $\gamma > 0$ and $R \ge 0$ on a real normed space $E$, the $\omega$-limit set of the
closed ball $\overline{B}(0, R)$ under the linear exponential contraction flow $S_\gamma$ equals
$\{0\}$. -/
theorem omegaLimit_closedBall_expContractionFlow {γ : ℝ} (hγ : 0 < γ) {R : ℝ} (hR : 0 ≤ R) :
    omegaLimit atTop (expContractionFlow γ) (Metric.closedBall (0 : E) R) = {0} := by
  refine Subset.antisymm ?_ ?_
  · have h_attr : UniformlyAttracts (expContractionFlow γ) ({0} : Set E)
        (Metric.closedBall (0 : E) R) := by
      refine uniformlyAttracts_of_tendsto_hausdorffSemidist (fun _ ↦ singleton_nonempty 0) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset
          (isForwardInvariant_iff_image_subset.mp
            (isForwardInvariant_closedBall_expContractionFlow hγ.le R) ht)
      · refine squeeze_zero (fun _ ↦ hausdorffSemidist_nonneg _ _) (fun t ↦ ?_)
          (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ (max R 0))
        refine hausdorffSemidist_le_of_mem_dist (mul_nonneg (le_max_right R 0) (Real.exp_pos _).le)
          ?_
        rintro y ⟨x, hx, rfl⟩
        refine ⟨0, mem_singleton 0, ?_⟩
        rw [dist_zero_right, norm_expContractionFlow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((mem_closedBall_zero_iff.mp hx).trans (le_max_left R 0)) (Real.exp_pos _).le
    exact omegaLimit_subset_of_uniformlyAttracts (isContinuousSemigroup_expContractionFlow γ)
      Metric.isBounded_closedBall (isForwardInvariant_closedBall_expContractionFlow hγ.le R)
      isClosed_singleton h_attr
  · rw [singleton_subset_iff]
    refine mem_omegaLimit_of_tendsto tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun _ ↦ mem_closedBall_self hR) ?_
    simp

/-- Concrete evaluation witness: on any real normed space $E$,
$\omega(\overline{B}(0, 1)) = \{0\}$ under `expContractionFlow 1`. -/
theorem omegaLimit_closedBall_one_expContractionFlow :
    omegaLimit atTop (expContractionFlow 1) (Metric.closedBall (0 : E) 1) = {0} :=
  omegaLimit_closedBall_expContractionFlow zero_lt_one zero_le_one

/-- Concrete `[Nontrivial]` separation witness: on any nontrivial real normed space $E$, the closed
unit ball $\overline{B}(0, 1)$ is forward invariant under `expContractionFlow 1` with
$\omega(\overline{B}(0, 1)) = \{0\}$, and contains a nonzero point strictly outside its
$\omega$-limit set. -/
theorem exists_mem_not_mem_omegaLimit_closedBall_expContractionFlow [Nontrivial E] :
    ∃ v ∈ Metric.closedBall (0 : E) 1,
      v ≠ 0 ∧ v ∉ omegaLimit atTop (expContractionFlow 1) (Metric.closedBall (0 : E) 1) := by
  rcases exists_ne (0 : E) with ⟨w, hw⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : E := (‖w‖⁻¹ : ℝ) • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  refine ⟨v, mem_closedBall_zero_iff.mpr hv_norm.le, hv_ne, ?_⟩
  rw [omegaLimit_closedBall_one_expContractionFlow, mem_singleton_iff]
  exact hv_ne

end OmegaLimitWitnesses

end Dynamics.Semigroup
