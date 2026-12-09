/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Dynamics/Semigroup/GlobalAttractor.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Dynamics/Semigroup/GlobalAttractor.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.Dynamics.OmegaLimit

import SVaiterLib.PaperLib.Dynamics.Semigroup.OmegaLimit

/-!
# Characterization and Uniqueness of Compact Global Attractors

This module establishes the characterization and uniqueness theory for global and compact global
attractors of continuous-time dissipative dynamical systems on pseudometric, metric, and real
normed spaces:
1. Compactness (`Dynamics.Semigroup.isCompact_omegaLimit_of_uniformlyAttracts`) and uniform
   attraction (`Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_uniformlyAttracts`) of
   $\omega(B)$ on pseudometric spaces when a bounded forward-invariant set $B$ is uniformly
   attracted by a compact set $K$, showing that every system with a compact attracting set is
   asymptotically smooth
   (`Dynamics.Semigroup.isAsymptoticallySmooth_of_hasCompactAttractingSet`).
2. Reduction of global uniform attraction to an absorbing set
   (`Dynamics.Semigroup.uniformlyAttracts_of_isAbsorbingSet`), inclusion of strictly invariant sets
   in closed uniformly attracting targets
   (`Dynamics.Semigroup.subset_of_isStrictlyInvariant_of_uniformlyAttracts`), and uniqueness of
   global attractors (`Dynamics.Semigroup.IsGlobalAttractor.eq_of_isGlobalAttractor`).
3. Strict invariance $S_t(\omega(B)) = \omega(B)$ on metric spaces
   (`Dynamics.Semigroup.isStrictlyInvariant_omegaLimit_of_uniformlyAttracts`), identification of the
   unique compact global attractor as $A = \omega(B_0)$ for any bounded absorbing set $B_0$
   (`Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth`,
   `Dynamics.Semigroup.IsCompactGlobalAttractor.eq_omegaLimit_of_isBounded_isAbsorbingSet`), and the
   three-way equivalence between existence of a compact global attractor, having a compact
   attracting set, and asymptotic smoothness for ultimately dissipative continuous semigroups
   (`Dynamics.Semigroup.tfae_exists_isCompactGlobalAttractor`).
4. Concrete witnesses and `[Nontrivial]` non-tautology counterexamples for the linear exponential
   contraction semigroup `PaperLib.Dynamics.Semigroup.expContractionFlow`
   ($S_\gamma(t)(x) = e^{-\gamma t} x$) on real normed spaces.

## Main declarations

- `Dynamics.Semigroup.isCompact_omegaLimit_of_uniformlyAttracts`,
  `Dynamics.Semigroup.isStrictlyInvariant_omegaLimit_of_uniformlyAttracts`,
  `Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_uniformlyAttracts`: compactness, strict
  invariance, and uniform attraction of $\omega(B)$ under uniform attraction by a compact set.
- `Dynamics.Semigroup.isAsymptoticallySmooth_of_hasCompactAttractingSet`,
  `Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth`,
  `Dynamics.Semigroup.isAsymptoticallySmooth_of_isCompactGlobalAttractor`,
  `Dynamics.Semigroup.exists_isCompactGlobalAttractor_iff_isAsymptoticallySmooth`,
  `Dynamics.Semigroup.tfae_exists_isCompactGlobalAttractor`: equivalence between compact global
  attractors, compact attracting sets, and asymptotic smoothness for ultimately dissipative
  continuous semigroups.
- `Dynamics.Semigroup.IsGlobalAttractor.eq_of_isGlobalAttractor`,
  `Dynamics.Semigroup.IsCompactGlobalAttractor.eq_of_isCompactGlobalAttractor`,
  `Dynamics.Semigroup.IsCompactGlobalAttractor.eq_omegaLimit_of_isBounded_isAbsorbingSet`:
  uniqueness of global attractors and identification $A = \omega(B_0)$.
- `Dynamics.Semigroup.isCompactGlobalAttractor_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.isGlobalAttractor_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.isAbsorbingSet_closedBall_expContractionFlow`,
  `Dynamics.Semigroup.isUltimatelyDissipative_expContractionFlow`,
  `Dynamics.Semigroup.not_isUltimatelyDissipative_expContractionFlow_neg`,
  `Dynamics.Semigroup.not_hasCompactAttractingSet_expContractionFlow_zero`: concrete witnesses and
  non-tautology counterexamples for `PaperLib.Dynamics.Semigroup.expContractionFlow`.
-/

public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Compactness, uniform attraction, and uniqueness on pseudometric spaces -/

section PseudoMetricGlobalAttractor

open Set Filter Topology Bornology Metric

variable {H : Type*} [PseudoMetricSpace H]

/-- If $K$ is compact and uniformly attracts a bounded forward-invariant set $B$ in a pseudometric
space $H$, then $\omega(B)$ is compact. -/
lemma isCompact_omegaLimit_of_uniformlyAttracts
    {S : ℝ → H → H} {B K : Set H} (hB_bdd : IsBounded B) (hB_inv : IsForwardInvariant S B)
    (hK_compact : IsCompact K) (hK_attr : UniformlyAttracts S K B) :
    IsCompact (omegaLimit atTop S B) :=
  isCompact_omegaLimit_of_seq_compact fun _ ht _ hx ↦
    let ⟨a, _, φ, hφ_mono, hφ_lim⟩ :=
      exists_subseq_tendsto_omegaLimit_of_uniformlyAttracts hB_bdd hB_inv hK_compact hK_attr ht hx
    ⟨a, φ, hφ_mono, hφ_lim⟩

/-- If $K$ is compact and uniformly attracts a bounded forward-invariant set $B$ in a pseudometric
space $H$, then $\omega(B)$ uniformly attracts $B$. -/
lemma uniformlyAttracts_omegaLimit_of_uniformlyAttracts
    {S : ℝ → H → H} {B K : Set H} (hB_bdd : IsBounded B) (hB_inv : IsForwardInvariant S B)
    (hK_compact : IsCompact K) (hK_attr : UniformlyAttracts S K B) :
    UniformlyAttracts S (omegaLimit atTop S B) B :=
  uniformlyAttracts_omegaLimit_of_seq_compact fun _ ht _ hx ↦
    let ⟨a, _, φ, hφ_mono, hφ_lim⟩ :=
      exists_subseq_tendsto_omegaLimit_of_uniformlyAttracts hB_bdd hB_inv hK_compact hK_attr ht hx
    ⟨a, φ, hφ_mono, hφ_lim⟩

/-- Every family $S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ with a compact attracting
set is asymptotically smooth. -/
theorem isAsymptoticallySmooth_of_hasCompactAttractingSet {S : ℝ → H → H}
    (h_ac : HasCompactAttractingSet S) :
    IsAsymptoticallySmooth S := by
  rcases hasCompactAttractingSet_iff.mp h_ac with ⟨K, hK_compact, hK_attr⟩
  rw [isAsymptoticallySmooth_iff]
  intro D hD_bdd hD_inv
  exact ⟨omegaLimit atTop S D,
    isCompact_omegaLimit_of_uniformlyAttracts hD_bdd hD_inv hK_compact (hK_attr D hD_bdd),
    omegaLimit_subset_closure_of_isForwardInvariant hD_inv,
    uniformlyAttracts_omegaLimit_of_uniformlyAttracts hD_bdd hD_inv hK_compact (hK_attr D hD_bdd)⟩

/-- If $S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ possesses a compact global
attractor $A \subseteq H$, then $S$ is asymptotically smooth. -/
theorem isAsymptoticallySmooth_of_isCompactGlobalAttractor {S : ℝ → H → H}
    {A : Set H} (hA : IsCompactGlobalAttractor S A) :
    IsAsymptoticallySmooth S :=
  isAsymptoticallySmooth_of_hasCompactAttractingSet hA.hasCompactAttractingSet

/-- If $(S_t, H)$ is a continuous semigroup on a pseudometric space $H$, $B_1 \subseteq H$ is an
absorbing set, and $A \subseteq H$ uniformly attracts $B_1$, then $A$ uniformly attracts every
bounded subset $D \subseteq H$. -/
lemma uniformlyAttracts_of_isAbsorbingSet {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {B₁ A : Set H} (hB₁_abs : IsAbsorbingSet S B₁) (hA_attr : UniformlyAttracts S A B₁)
    {D : Set H} (hD_bdd : IsBounded D) :
    UniformlyAttracts S A D := by
  rcases isAbsorbingSet_iff.mp hB₁_abs D hD_bdd with ⟨t_D, ht_D, hD_sub⟩
  rw [uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h_sub_lim : Tendsto (fun t : ℝ ↦ t - t_D) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t_D) tendsto_id
  have hA_lim := ENNReal.tendsto_nhds_zero.mp (uniformlyAttracts_iff.mp hA_attr) ε hε
  filter_upwards [eventually_ge_atTop t_D, h_sub_lim.eventually hA_lim] with t ht h_bound
  have hts_nonneg : 0 ≤ t - t_D := sub_nonneg.mpr ht
  have h_sub_img : S t '' D ⊆ S (t - t_D) '' B₁ := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : S t x = S (t - t_D + t_D) x := by rw [sub_add_cancel]
    rw [h1, hS.map_add hts_nonneg ht_D x]
    exact ⟨S t_D x, hD_sub le_rfl ⟨x, hx, rfl⟩, rfl⟩
  exact (hausdorffESemidist_mono_left h_sub_img).trans h_bound

/-- If $A \subseteq H$ is strictly invariant under $S : \mathbb{R} \to H \to H$ on a pseudometric
space $H$ and $K \subseteq H$ is closed and uniformly attracts $A$, then $A \subseteq K$. -/
lemma subset_of_isStrictlyInvariant_of_uniformlyAttracts {S : ℝ → H → H} {A K : Set H}
    (hA_inv : IsStrictlyInvariant S A) (hK_closed : IsClosed K)
    (hK_attr : UniformlyAttracts S K A) :
    A ⊆ K := by
  have h_const : ∀ᶠ t in atTop, hausdorffESemidist (S t '' A) K = hausdorffESemidist A K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [isStrictlyInvariant_iff.mp hA_inv ht]
  have h_tendsto : Tendsto (fun _ : ℝ ↦ hausdorffESemidist A K) atTop (𝓝 0) :=
    (uniformlyAttracts_iff.mp hK_attr).congr' h_const
  have h_zero : hausdorffESemidist A K = 0 :=
    tendsto_nhds_unique tendsto_const_nhds h_tendsto
  exact hK_closed.hausdorffESemidist_eq_zero_iff.mp h_zero

/-- Uniqueness of global attractors: on a pseudometric space $H$, any two global attractors
$A_1, A_2 \subseteq H$ for $S : \mathbb{R} \to H \to H$ coincide. -/
theorem IsGlobalAttractor.eq_of_isGlobalAttractor {S : ℝ → H → H} {A₁ A₂ : Set H}
    (hA₁ : IsGlobalAttractor S A₁) (hA₂ : IsGlobalAttractor S A₂) :
    A₁ = A₂ :=
  Subset.antisymm
    (subset_of_isStrictlyInvariant_of_uniformlyAttracts
      hA₁.isStrictlyInvariant hA₂.isClosed (hA₂.uniformlyAttracts hA₁.isBounded))
    (subset_of_isStrictlyInvariant_of_uniformlyAttracts
      hA₂.isStrictlyInvariant hA₁.isClosed (hA₁.uniformlyAttracts hA₂.isBounded))

/-- On a nonempty pseudometric space $H$, the empty set $\emptyset$ is never a global attractor for
any family $S : \mathbb{R} \to H \to H$. -/
lemma not_isGlobalAttractor_empty [Nonempty H] (S : ℝ → H → H) :
    ¬ IsGlobalAttractor S (∅ : Set H) := by
  inhabit H
  intro hA
  exact not_nonempty_empty
    ((hA.uniformlyAttracts (D := {default}) isBounded_singleton).nonempty_of_nonempty
      (singleton_nonempty _))

/-- On a nonempty pseudometric space $H$, the empty set $\emptyset$ is never a compact global
attractor for any family $S : \mathbb{R} \to H \to H$. -/
lemma not_isCompactGlobalAttractor_empty [Nonempty H] (S : ℝ → H → H) :
    ¬ IsCompactGlobalAttractor S (∅ : Set H) := by
  inhabit H
  intro hA
  exact not_nonempty_empty
    ((hA.uniformlyAttracts (D := {default}) isBounded_singleton).nonempty_of_nonempty
      (singleton_nonempty _))

end PseudoMetricGlobalAttractor

/-! ### Strict invariance and three-way equivalence on metric spaces -/

section MetricGlobalAttractor

open Set Filter Topology Bornology

variable {H : Type*} [MetricSpace H]

/-- If $(S_t, H)$ is a continuous semigroup on a metric space $H$ and $K \subseteq H$ is compact and
uniformly attracts a bounded forward-invariant set $B \subseteq H$, then $\omega(B)$ is strictly
invariant under $S$ ($S_t(\omega(B)) = \omega(B)$ for all $t \ge 0$). -/
lemma isStrictlyInvariant_omegaLimit_of_uniformlyAttracts {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B K : Set H} (hB_bdd : IsBounded B)
    (hB_inv : IsForwardInvariant S B) (hK_compact : IsCompact K)
    (hK_attr : UniformlyAttracts S K B) :
    IsStrictlyInvariant S (omegaLimit atTop S B) := by
  rw [isStrictlyInvariant_iff]
  intro t ht
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    rw [omegaLimit_atTop_eq_biInter_tailOrbit, mem_iInter₂]
    intro T hT
    have haT : a ∈ closure (tailOrbit S B T) :=
      omegaLimit_subset_closure_tailOrbit S B hT ha
    have himg : S t a ∈ closure (S t '' tailOrbit S B T) :=
      image_closure_subset_closure_image (hS.continuous_map ht) ⟨a, haT, rfl⟩
    exact closure_mono
      (isForwardInvariant_iff_image_subset.mp (isForwardInvariant_tailOrbit hS B hT) ht) himg
  · intro a ha
    have hT_nonneg : ∀ n : ℕ, 0 ≤ t + (n : ℝ) := fun n ↦ add_nonneg ht (Nat.cast_nonneg n)
    have hT_top : Tendsto (fun n : ℕ ↦ t + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop t tendsto_natCast_atTop_atTop
    rcases exists_seq_tendsto_of_mem_omegaLimit ha hT_nonneg hT_top with
      ⟨τ, x, hτ, hx, _, ha_lim⟩
    let s : ℕ → ℝ := fun n ↦ τ n - t
    have hs_ge : ∀ n : ℕ, (n : ℝ) ≤ s n := fun n ↦ le_sub_iff_add_le'.mpr (hτ n)
    have hs_top : Tendsto s atTop atTop :=
      tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop
    rcases exists_subseq_tendsto_omegaLimit_of_uniformlyAttracts
        hB_bdd hB_inv hK_compact hK_attr hs_top hx with
      ⟨b, hb, φ, hφ_mono, hφ_tendsto⟩
    have hSt_tendsto : Tendsto (fun n ↦ S t (S (s (φ n)) (x (φ n)))) atTop (𝓝 (S t b)) :=
      ((hS.continuous_map ht).tendsto b).comp hφ_tendsto
    have h_eq : ∀ n : ℕ, S t (S (s (φ n)) (x (φ n))) = S (τ (φ n)) (x (φ n)) := by
      intro n
      have hsn : 0 ≤ s (φ n) := (Nat.cast_nonneg (φ n)).trans (hs_ge (φ n))
      rw [← hS.map_add ht hsn, add_sub_cancel]
    exact ⟨b, hb, tendsto_nhds_unique (hSt_tendsto.congr h_eq) (ha_lim.comp hφ_mono.tendsto_atTop)⟩

/-- If $(S_t, H)$ is a continuous semigroup on a metric space $H$ with a bounded absorbing set
$B_0 \subseteq H$ and is asymptotically smooth, then $\omega(B_0)$ is a compact global attractor for
$(S_t, H)$. -/
theorem isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B₀ : Set H} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSet S B₀) (h_smooth : IsAsymptoticallySmooth S) :
    IsCompactGlobalAttractor S (omegaLimit atTop S B₀) := by
  rw [← omegaLimit_absorbingTailOrbit hS hB₀_bdd hB₀_abs, isCompactGlobalAttractor_iff]
  have hB₁_bdd : IsBounded (absorbingTailOrbit S B₀) :=
    isBounded_absorbingTailOrbit hB₀_bdd hB₀_abs
  have hB₁_inv : IsForwardInvariant S (absorbingTailOrbit S B₀) :=
    isForwardInvariant_absorbingTailOrbit hS B₀
  have hB₁_abs : IsAbsorbingSet S (absorbingTailOrbit S B₀) :=
    isAbsorbingSet_absorbingTailOrbit hS hB₀_abs
  rcases isAsymptoticallySmooth_iff.mp h_smooth (absorbingTailOrbit S B₀) hB₁_bdd hB₁_inv with
    ⟨K, hK_compact, _, hK_attr⟩
  refine ⟨isCompact_omegaLimit_of_uniformlyAttracts hB₁_bdd hB₁_inv hK_compact hK_attr,
    isStrictlyInvariant_omegaLimit_of_uniformlyAttracts hS hB₁_bdd hB₁_inv hK_compact hK_attr,
    fun _ hD_bdd ↦ ?_⟩
  exact uniformlyAttracts_of_isAbsorbingSet hS hB₁_abs
    (uniformlyAttracts_omegaLimit_of_uniformlyAttracts hB₁_bdd hB₁_inv hK_compact hK_attr) hD_bdd

/-- Uniqueness of compact global attractors: on a metric space $H$, any two compact global
attractors $A_1, A_2 \subseteq H$ for $S : \mathbb{R} \to H \to H$ coincide. -/
theorem IsCompactGlobalAttractor.eq_of_isCompactGlobalAttractor {S : ℝ → H → H} {A₁ A₂ : Set H}
    (hA₁ : IsCompactGlobalAttractor S A₁) (hA₂ : IsCompactGlobalAttractor S A₂) :
    A₁ = A₂ :=
  IsGlobalAttractor.eq_of_isGlobalAttractor hA₁.isGlobalAttractor hA₂.isGlobalAttractor

/-- Characterization of the unique compact global attractor on a metric space $H$ as the
$\omega$-limit set of any bounded absorbing set $B_0 \subseteq H$: $A = \omega(B_0)$. -/
theorem IsCompactGlobalAttractor.eq_omegaLimit_of_isBounded_isAbsorbingSet {S : ℝ → H → H}
    {A B₀ : Set H} (hA : IsCompactGlobalAttractor S A) (hS : IsContinuousSemigroup S)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSet S B₀) :
    A = omegaLimit atTop S B₀ :=
  IsCompactGlobalAttractor.eq_of_isCompactGlobalAttractor hA
    (isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth hS hB₀_bdd hB₀_abs
      (isAsymptoticallySmooth_of_isCompactGlobalAttractor hA))

/-- An ultimately dissipative continuous semigroup $(S_t, H)$ on a metric space $H$ possesses a
compact global attractor $A \subseteq H$ if and only if $(S_t, H)$ is asymptotically smooth. -/
theorem exists_isCompactGlobalAttractor_iff_isAsymptoticallySmooth {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) (h_diss : IsUltimatelyDissipative S) :
    (∃ A : Set H, IsCompactGlobalAttractor S A) ↔ IsAsymptoticallySmooth S := by
  constructor
  · rintro ⟨A, hA⟩
    exact isAsymptoticallySmooth_of_isCompactGlobalAttractor hA
  · intro h_smooth
    rcases isUltimatelyDissipative_iff.mp h_diss with ⟨B₀, hB₀_bdd, hB₀_abs⟩
    exact ⟨omegaLimit atTop S B₀,
      isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth hS hB₀_bdd hB₀_abs h_smooth⟩

/-- Three-way equivalence for an ultimately dissipative continuous semigroup $(S_t, H)$ on a metric
space $H$: existence of a compact global attractor, having a compact attracting set, and
asymptotic smoothness are mutually equivalent. -/
theorem tfae_exists_isCompactGlobalAttractor {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) (h_diss : IsUltimatelyDissipative S) :
    [∃ A : Set H, IsCompactGlobalAttractor S A,
      HasCompactAttractingSet S,
      IsAsymptoticallySmooth S].TFAE := by
  tfae_have 1 → 2 := fun ⟨_, hA⟩ ↦ hA.hasCompactAttractingSet
  tfae_have 2 → 3 := isAsymptoticallySmooth_of_hasCompactAttractingSet
  tfae_have 3 → 1 := (exists_isCompactGlobalAttractor_iff_isAsymptoticallySmooth hS h_diss).mpr
  tfae_finish

end MetricGlobalAttractor

/-! ### Concrete global-attractor witnesses and counterexamples on real normed spaces -/

section ExpContractionWitnesses

open Set Filter Bornology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every $\gamma > 0$, the singleton $\{0\}$ is a compact global attractor for the linear
exponential contraction semigroup $S_\gamma(t)(x) = e^{-\gamma t} x$ on any real normed space
$E$. -/
theorem isCompactGlobalAttractor_singleton_zero_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsCompactGlobalAttractor (expContractionFlow γ) ({0} : Set E) := by
  rw [isCompactGlobalAttractor_iff]
  refine ⟨isCompact_singleton, isStrictlyInvariant_singleton_zero_expContractionFlow γ,
    fun D hD_bdd ↦ ?_⟩
  rcases hD_bdd.subset_closedBall 0 with ⟨R, hR⟩
  have h_bdd : ∀ᶠ t in atTop, IsBounded (expContractionFlow γ t '' D) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact isBounded_closedBall.subset ((image_mono hR).trans
      (isForwardInvariant_iff_image_subset.mp
        (isForwardInvariant_closedBall_expContractionFlow hγ.le R) ht))
  refine uniformlyAttracts_of_tendsto_hausdorffSemidist (fun _ ↦ singleton_nonempty 0) h_bdd ?_
  refine squeeze_zero (fun _ ↦ hausdorffSemidist_nonneg _ _) (fun t ↦ ?_)
    (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ (max R 0))
  refine hausdorffSemidist_le_of_forall_le (by positivity) ?_
  rintro _ ⟨x, hxD, rfl⟩
  rw [Metric.infDist_singleton, dist_zero_right, norm_expContractionFlow, mul_comm]
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hxD)).trans (le_max_left R 0)
  exact mul_le_mul_of_nonneg_right hxR (Real.exp_pos _).le

/-- For every $\gamma > 0$, the singleton $\{0\}$ is a global attractor for the linear exponential
contraction semigroup $S_\gamma(t)(x) = e^{-\gamma t} x$ on any real normed space $E$. -/
theorem isGlobalAttractor_singleton_zero_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsGlobalAttractor (expContractionFlow γ) ({0} : Set E) :=
  (isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ).isGlobalAttractor

/-- For every $\gamma > 0$, the linear exponential contraction semigroup
$S_\gamma(t)(x) = e^{-\gamma t} x$ has a compact attracting set on any real normed space $E$. -/
theorem hasCompactAttractingSet_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    HasCompactAttractingSet (expContractionFlow (E := E) γ) :=
  (isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ).hasCompactAttractingSet

/-- For every $\gamma > 0$, the linear exponential contraction semigroup
$S_\gamma(t)(x) = e^{-\gamma t} x$ is asymptotically smooth on any real normed space $E$. -/
theorem isAsymptoticallySmooth_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsAsymptoticallySmooth (expContractionFlow (E := E) γ) :=
  isAsymptoticallySmooth_of_isCompactGlobalAttractor
    (isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ)

/-- For every $\gamma > 0$ and $R > 0$, the closed ball $\overline{B}(0, R)$ is an absorbing set for
the linear exponential contraction semigroup $S_\gamma(t)(x) = e^{-\gamma t} x$ on any real normed
space $E$. -/
theorem isAbsorbingSet_closedBall_expContractionFlow {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    IsAbsorbingSet (expContractionFlow (E := E) γ) (Metric.closedBall 0 R) := by
  rw [isAbsorbingSet_iff]
  intro D hD_bdd
  rcases hD_bdd.subset_closedBall 0 with ⟨M, hM⟩
  have h_tendsto := tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ (max M 0)
  rcases eventually_atTop.mp ((tendsto_order.mp h_tendsto).2 R hR) with ⟨T, hT⟩
  refine ⟨max T 0, le_max_right T 0, fun t ht ↦ ?_⟩
  rintro _ ⟨x, hxD, rfl⟩
  rw [mem_closedBall_zero_iff, norm_expContractionFlow, mul_comm]
  have hxM : ‖x‖ ≤ max M 0 := (mem_closedBall_zero_iff.mp (hM hxD)).trans (le_max_left M 0)
  have htT : T ≤ t := (le_max_left T 0).trans ht
  exact (mul_le_mul_of_nonneg_right hxM (Real.exp_pos _).le).trans (hT t htT).le

/-- For every $\gamma > 0$, the linear exponential contraction semigroup
$S_\gamma(t)(x) = e^{-\gamma t} x$ is ultimately dissipative on any real normed space $E$. -/
theorem isUltimatelyDissipative_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsUltimatelyDissipative (expContractionFlow (E := E) γ) :=
  isUltimatelyDissipative_iff.mpr ⟨Metric.closedBall (0 : E) 1, isBounded_closedBall,
    isAbsorbingSet_closedBall_expContractionFlow hγ zero_lt_one⟩

/-- For $\gamma < 0$ (exponential expansion), the semigroup $S_\gamma(t)(x) = e^{-\gamma t} x$ is
not ultimately dissipative on any nontrivial real normed space $E$. -/
theorem not_isUltimatelyDissipative_expContractionFlow_neg [Nontrivial E] {γ : ℝ} (hγ : γ < 0) :
    ¬ IsUltimatelyDissipative (expContractionFlow (E := E) γ) := by
  intro h_diss
  rcases isUltimatelyDissipative_iff.mp h_diss with ⟨B, hB_bdd, hB_abs⟩
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  rcases hB_bdd.subset_closedBall 0 with ⟨R, hR⟩
  rcases isAbsorbingSet_iff.mp hB_abs {v} isBounded_singleton with ⟨t₀, _, h_abs⟩
  have h_tendsto : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * ‖v‖) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (neg_pos.mpr hγ))).atTop_mul_const (norm_pos_iff.mpr hv)
  rcases eventually_atTop.mp (tendsto_atTop.mp h_tendsto (R + 1)) with ⟨T, hT⟩
  let t := max t₀ T
  have ht_mem : expContractionFlow γ t v ∈ B := h_abs (le_max_left t₀ T) ⟨v, rfl, rfl⟩
  have ht_norm : ‖expContractionFlow γ t v‖ ≤ R := mem_closedBall_zero_iff.mp (hR ht_mem)
  rw [norm_expContractionFlow] at ht_norm
  have ht_ge : R + 1 ≤ Real.exp (-γ * t) * ‖v‖ := hT t (le_max_right t₀ T)
  linarith

/-- On any nontrivial real normed space $E$, the stationary semigroup $S_0(t)(x) = x$ ($\gamma = 0$)
does not have a compact attracting set. -/
theorem not_hasCompactAttractingSet_expContractionFlow_zero [Nontrivial E] :
    ¬ HasCompactAttractingSet (expContractionFlow (E := E) 0) := by
  intro h_ac
  rcases hasCompactAttractingSet_iff.mp h_ac with ⟨K, hK_compact, hK_attr⟩
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  rcases hK_compact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  let x : E := ((max R 0 + 1) / ‖v‖) • v
  have hx_in_K : x ∈ K := by
    have h_inv : IsStrictlyInvariant (expContractionFlow 0) ({x} : Set E) := by
      rw [isStrictlyInvariant_iff]
      intro _ _
      simp only [image_singleton, expContractionFlow_apply, neg_zero, zero_mul, Real.exp_zero,
        one_smul]
    have h_sub : ({x} : Set E) ⊆ K :=
      subset_of_isStrictlyInvariant_of_uniformlyAttracts h_inv hK_compact.isClosed
        (hK_attr {x} isBounded_singleton)
    exact h_sub (mem_singleton x)
  have hx_norm_le : ‖x‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hR hx_in_K)).trans (le_max_left R 0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hx_norm_eq : ‖x‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  linarith

/-- For every $\gamma > 0$, $R \in \mathbb{R}$, and subset $B \subseteq \overline{B}(0, R) \subseteq
E$, the singleton $\{0\}$ uniformly attracts $B$ under the linear exponential contraction semigroup
$S_\gamma(t)(x) = e^{-\gamma t} x$. -/
lemma uniformlyAttracts_subset_closedBall_expContractionFlow {γ R : ℝ} (hγ : 0 < γ)
    {B : Set E} (hB : B ⊆ Metric.closedBall 0 R) :
    UniformlyAttracts (expContractionFlow γ) ({0} : Set E) B :=
  ((isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ).uniformlyAttracts
    isBounded_closedBall).mono_right hB

/-- For every $\gamma > 0$ and $x \in E$, the singleton $\{0\}$ uniformly attracts $\{x\}$ under the
linear exponential contraction semigroup $S_\gamma(t)(x) = e^{-\gamma t} x$. -/
theorem uniformlyAttracts_singleton_expContractionFlow {γ : ℝ} (hγ : 0 < γ) (x : E) :
    UniformlyAttracts (expContractionFlow γ) ({0} : Set E) {x} :=
  (isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ).uniformlyAttracts
    isBounded_singleton

end ExpContractionWitnesses

end Dynamics.Semigroup
