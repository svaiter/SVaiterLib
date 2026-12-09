/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Geometry/Euclidean/MedialAxis.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Geometry/Euclidean/MedialAxis.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Medial Axis, Distance Infimum Symmetry, Convexity, and Nearest-Point Projection

This module develops the metric-space and Hilbert-space theory of nearest-point projections,
unique-nearest-point domains, medial axes, local feature size, and extended and real medial reach
in the `Metric` namespace:

- **Metric projection set, medial axis, and medial reach** (`Metric.metricProjSet`,
  `Metric.HasUniqueNearestPoint`, `Metric.unpSet`, `Metric.nearestPointProj`,
  `Metric.medialAxisCore`, `Metric.medialAxis`, `Metric.localFeatureSizeEdist`,
  `Metric.medialReachEdist`, `Metric.medialReach`), together with complete `@[simp, grind =]`,
  `infDist`, `infEDist`, norm, and real inner-product characterizations.
- **Five-way extended-distance infimum symmetry and tubular uniqueness**
  (`Metric.iInf_infEDist_comm`, `Metric.iInf_infEDist_eq_prod`,
  `Metric.iInf_infEDist_closure_left`, `Metric.iInf_infEDist_closure_right`,
  `Metric.iInf_infEDist_closure_both`, `Metric.localFeatureSizeEdist_eq_infEDist_medialAxis`,
  `Metric.medialReachEdist_eq_iInf_medialAxis`,
  `Metric.medialReachEdist_eq_iInf_medialAxisCore_infEDist`,
  `Metric.medialReachEdist_eq_iInf_medialAxis_infEDist`, `Metric.medialReachEdist_eq_iInf_prod`,
  `Metric.disjoint_medialAxisCore`, `Metric.unpSet_eq_compl_medialAxisCore`,
  `Metric.infEDist_lt_subset_unpSet_iff`, `Metric.infDist_lt_subset_unpSet_iff`).
- **Convex infinite reach, segment uniqueness, projection continuity, and concrete witnesses**
  (`Metric.unpSet_eq_univ_of_isClosed_convex`, `Metric.medialAxisCore_eq_empty_of_convex`,
  `Metric.medialAxis_eq_empty_of_convex`, `Metric.medialReachEdist_eq_top_of_convex`,
  `Metric.metricProjSet_combo_eq_singleton`, `Metric.combo_mem_unpSet_diff_medialAxisCore`,
  `Metric.nearestPointProj_combo_eq`, `Metric.continuousAt_nearestPointProj`,
  `Metric.medialAxisCore_pair_neg_one_one`, `Metric.medialReach_pair_neg_one_one`,
  `Metric.medialReachEdist_Icc_neg_one_one`).

## Main declarations

- `Metric.metricProjSet`: metric projection set $\Pi_S(x)$ of nearest points to $x$ in $S$.
- `Metric.HasUniqueNearestPoint`, `Metric.unpSet`: unique-nearest-point predicate and locus
  $\mathrm{Unp}(S)$.
- `Metric.nearestPointProj`: nearest-point projection $\pi_S \colon X \to X$ selecting from
  $\Pi_S(x)$ when nonempty and fixing $x$ otherwise.
- `Metric.medialAxisCore`, `Metric.medialAxis`: medial axis core $\Sigma_0(S)$ and closed medial
  axis $\Sigma(S) = \overline{\Sigma_0(S)}$.
- `Metric.localFeatureSizeEdist`, `Metric.medialReachEdist`, `Metric.medialReach`: extended local
  feature size $\mathrm{lfs}_{\mathrm{e}}(S, p)$, extended medial reach
  $\mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$, and real medial reach
  $\mathrm{reach}^{\mathrm{med}}(S)$.
- `Metric.iInf_infEDist_comm`, `Metric.iInf_infEDist_eq_prod`,
  `Metric.iInf_infEDist_closure_left`, `Metric.iInf_infEDist_closure_right`,
  `Metric.iInf_infEDist_closure_both`: five-way extended-distance infimum symmetry.
- `Metric.infEDist_lt_subset_unpSet_iff`: characterization of $r \le
  \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ via unique nearest points on open $r$-tubular
  neighborhoods in proper spaces.
- `Metric.unpSet_eq_univ_of_isClosed_convex`, `Metric.metricProjSet_combo_eq_singleton`,
  `Metric.continuousAt_nearestPointProj`: Hilbert-space convex infinite reach, interior-segment
  uniqueness, and continuity of $\pi_S$ on $\mathrm{Unp}(S)$.
-/

public section

open Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Metric

/-! ### Metric projection set, medial axis, and medial reach -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The metric projection set $\Pi_S(x) = \{p \in S \mid \forall q \in S,\; d(x, p) \le d(x, q)\}$
of nearest points to $x$ in $S$. -/
def metricProjSet (S : Set X) (x : X) : Set X :=
  {p ∈ S | ∀ q ∈ S, dist x p ≤ dist x q}

/-- Explicit set-builder formula for `Metric.metricProjSet`. -/
lemma metricProjSet_def (S : Set X) (x : X) :
    metricProjSet S x = {p ∈ S | ∀ q ∈ S, dist x p ≤ dist x q} := by rfl

/-- Membership characterization of `Metric.metricProjSet`. -/
@[simp, grind =]
lemma mem_metricProjSet_iff {S : Set X} {x p : X} :
    p ∈ metricProjSet S x ↔ p ∈ S ∧ ∀ q ∈ S, dist x p ≤ dist x q :=
  Iff.rfl

/-- Every point of $\Pi_S(x)$ belongs to $S$. -/
lemma metricProjSet_subset (S : Set X) (x : X) : metricProjSet S x ⊆ S :=
  fun _ hp ↦ hp.1

/-- The metric projection set onto the empty set is empty. -/
@[simp]
lemma metricProjSet_empty (x : X) : metricProjSet (∅ : Set X) x = ∅ := by
  ext p
  simp

/-- The metric projection set onto a singleton `{p}` is `{p}`. -/
@[simp]
lemma metricProjSet_singleton (p x : X) : metricProjSet ({p} : Set X) x = {p} := by
  ext q
  simp only [mem_metricProjSet_iff, mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun r hr ↦ by rw [h, hr]⟩⟩

/-- Any point $x \in S$ belongs to its own metric projection set $\Pi_S(x)$. -/
lemma self_mem_metricProjSet {S : Set X} {x : X} (hx : x ∈ S) : x ∈ metricProjSet S x :=
  ⟨hx, fun _ _ ↦ by simp⟩

/-- Characterization of $\Pi_S(x)$ by attainment of the metric infimum distance `infDist x S`. -/
lemma mem_metricProjSet_iff_dist_eq_infDist {S : Set X} {x p : X} :
    p ∈ metricProjSet S x ↔ p ∈ S ∧ dist x p = infDist x S := by
  refine ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, heq⟩ ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
  · exact le_antisymm ((le_infDist ⟨p, hp⟩).mpr fun _ hq ↦ hle _ hq) (infDist_le_dist_of_mem hp)
  · rw [heq]
    exact infDist_le_dist_of_mem hq

/-- Set equality identifying $\Pi_S(x)$ with $\{p \in S \mid d(x, p) = d(x, S)\}$. -/
lemma metricProjSet_eq_infDist (S : Set X) (x : X) :
    metricProjSet S x = {p ∈ S | dist x p = infDist x S} :=
  Set.ext fun _ ↦ mem_metricProjSet_iff_dist_eq_infDist

/-- Characterization of $\Pi_S(x)$ by attainment of the extended infimum distance `infEDist x S`. -/
lemma mem_metricProjSet_iff_edist_eq_infEDist {S : Set X} {x p : X} :
    p ∈ metricProjSet S x ↔ p ∈ S ∧ edist x p = infEDist x S := by
  refine ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, heq⟩ ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
  · refine le_antisymm (le_infEDist.mpr fun q hq ↦ ?_) (infEDist_le_edist_of_mem hp)
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hle q hq)
  · have hle : edist x p ≤ edist x q := heq ▸ infEDist_le_edist_of_mem hq
    rw [dist_edist, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top x q) hle

/-- Two nearest points in $\Pi_S(x)$ lie at equal distance from $x$. -/
lemma dist_eq_of_mem_metricProjSet {S : Set X} {x p q : X}
    (hp : p ∈ metricProjSet S x) (hq : q ∈ metricProjSet S x) : dist x p = dist x q :=
  (mem_metricProjSet_iff_dist_eq_infDist.mp hp).2.trans
    (mem_metricProjSet_iff_dist_eq_infDist.mp hq).2.symm

/-- If $S$ is closed, then $\Pi_S(x)$ is closed for every $x \in X$. -/
lemma isClosed_metricProjSet {S : Set X} (hS : IsClosed S) (x : X) :
    IsClosed (metricProjSet S x) := by
  rw [metricProjSet_eq_infDist]
  exact hS.inter (isClosed_eq (by fun_prop) continuous_const)

/-- Predicate asserting that $x$ admits a unique nearest point in $S$. -/
def HasUniqueNearestPoint (S : Set X) (x : X) : Prop :=
  ∃! p, p ∈ metricProjSet S x

/-- Explicit definition of `Metric.HasUniqueNearestPoint`. -/
lemma hasUniqueNearestPoint_def (S : Set X) (x : X) :
    HasUniqueNearestPoint S x = (∃! p, p ∈ metricProjSet S x) := by rfl

/-- Equivalence unfolding of `Metric.HasUniqueNearestPoint`. -/
@[simp, grind =]
lemma hasUniqueNearestPoint_iff {S : Set X} {x : X} :
    HasUniqueNearestPoint S x ↔ ∃! p, p ∈ metricProjSet S x :=
  Iff.rfl

/-- The unique-nearest-point locus
$\mathrm{Unp}(S) = \{x \in X \mid \exists! p,\; p \in \Pi_S(x)\}$ of $S$. -/
def unpSet (S : Set X) : Set X :=
  {x : X | HasUniqueNearestPoint S x}

/-- Explicit set-builder formula for `Metric.unpSet`. -/
lemma unpSet_def (S : Set X) : unpSet S = {x : X | HasUniqueNearestPoint S x} := by rfl

/-- Membership characterization of `Metric.unpSet`. -/
@[simp, grind =]
lemma mem_unpSet_iff {S : Set X} {x : X} : x ∈ unpSet S ↔ HasUniqueNearestPoint S x :=
  Iff.rfl

/-- The unique-nearest-point locus of the empty set is empty. -/
@[simp]
lemma unpSet_empty : unpSet (∅ : Set X) = ∅ := by
  ext x
  simp

/-- The nearest-point projection $\pi_S \colon X \to X$, selecting a point of $\Pi_S(x)$ whenever
$\Pi_S(x)$ is nonempty and returning $x$ otherwise. -/
noncomputable def nearestPointProj (S : Set X) (x : X) : X := by
  classical
  exact if h : (metricProjSet S x).Nonempty then h.some else x

/-- Explicit choice formula for `Metric.nearestPointProj`. -/
lemma nearestPointProj_def (S : Set X) (x : X) :
    nearestPointProj S x = by
      classical
      exact if h : (metricProjSet S x).Nonempty then h.some else x := by rfl

/-- Whenever $\Pi_S(x)$ is nonempty, $\pi_S(x)$ belongs to $\Pi_S(x)$. -/
lemma nearestPointProj_mem_metricProjSet {S : Set X} {x : X}
    (h : (metricProjSet S x).Nonempty) : nearestPointProj S x ∈ metricProjSet S x := by
  classical
  simp only [nearestPointProj_def, h, ↓reduceDIte]
  exact h.some_mem

/-- Whenever $\Pi_S(x)$ is nonempty, $\pi_S(x)$ belongs to $S$. -/
lemma nearestPointProj_mem {S : Set X} {x : X} (h : (metricProjSet S x).Nonempty) :
    nearestPointProj S x ∈ S :=
  metricProjSet_subset S x (nearestPointProj_mem_metricProjSet h)

/-- Whenever $\Pi_S(x)$ is nonempty, $\pi_S(x)$ attains the infimum distance $d(x, S)$. -/
lemma dist_nearestPointProj {S : Set X} {x : X} (h : (metricProjSet S x).Nonempty) :
    dist x (nearestPointProj S x) = infDist x S :=
  (mem_metricProjSet_iff_dist_eq_infDist.mp (nearestPointProj_mem_metricProjSet h)).2

/-- Whenever $\Pi_S(x)$ is nonempty, $\pi_S(x)$ minimizes $d(x, q)$ over all $q \in S$. -/
lemma dist_nearestPointProj_le {S : Set X} {x q : X} (h : (metricProjSet S x).Nonempty)
    (hq : q ∈ S) : dist x (nearestPointProj S x) ≤ dist x q :=
  (nearestPointProj_mem_metricProjSet h).2 q hq

/-- Outside the domain where $\Pi_S(x)$ is nonempty, $\pi_S(x) = x$. -/
lemma nearestPointProj_of_not_nonempty {S : Set X} {x : X}
    (h : ¬(metricProjSet S x).Nonempty) : nearestPointProj S x = x := by
  classical
  simp only [nearestPointProj_def, h, ↓reduceDIte]

/-- The nearest-point projection onto the empty set fixes every point `x`. -/
@[simp]
lemma nearestPointProj_empty (x : X) : nearestPointProj (∅ : Set X) x = x :=
  nearestPointProj_of_not_nonempty (by simp)

/-- The medial axis core $\Sigma_0(S)$ consisting of points with at least two distinct nearest
points in $S$. -/
def medialAxisCore (S : Set X) : Set X :=
  {x : X | ∃ p ∈ metricProjSet S x, ∃ q ∈ metricProjSet S x, p ≠ q}

/-- Explicit set-builder formula for `Metric.medialAxisCore`. -/
lemma medialAxisCore_def (S : Set X) :
    medialAxisCore S = {x : X | ∃ p ∈ metricProjSet S x, ∃ q ∈ metricProjSet S x, p ≠ q} := by rfl

/-- Membership characterization of `Metric.medialAxisCore`. -/
@[simp, grind =]
lemma mem_medialAxisCore_iff {S : Set X} {x : X} :
    x ∈ medialAxisCore S ↔ ∃ p ∈ metricProjSet S x, ∃ q ∈ metricProjSet S x, p ≠ q :=
  Iff.rfl

/-- The medial axis core of the empty set is empty. -/
@[simp]
lemma medialAxisCore_empty : medialAxisCore (∅ : Set X) = ∅ := by
  ext x
  simp

/-- The medial axis core of a singleton `{p}` is empty. -/
@[simp]
lemma medialAxisCore_singleton (p : X) : medialAxisCore ({p} : Set X) = ∅ := by
  ext x
  simp only [mem_medialAxisCore_iff, metricProjSet_singleton, mem_singleton_iff,
    mem_empty_iff_false, iff_false, not_exists, not_and]
  rintro a rfl b rfl hab
  exact hab rfl

/-- The closed medial axis $\Sigma(S) = \overline{\Sigma_0(S)}$ of $S$. -/
def medialAxis (S : Set X) : Set X :=
  closure (medialAxisCore S)

/-- Explicit closure formula for `Metric.medialAxis`. -/
lemma medialAxis_def (S : Set X) : medialAxis S = closure (medialAxisCore S) := by rfl

/-- The medial axis core $\Sigma_0(S)$ is contained in the closed medial axis $\Sigma(S)$. -/
lemma subset_medialAxis (S : Set X) : medialAxisCore S ⊆ medialAxis S :=
  subset_closure

/-- The closed medial axis $\Sigma(S)$ is closed in $X$. -/
lemma isClosed_medialAxis (S : Set X) : IsClosed (medialAxis S) :=
  isClosed_closure

/-- The closed medial axis `medialAxis S` equals its own closure. -/
@[simp]
lemma closure_medialAxis (S : Set X) : closure (medialAxis S) = medialAxis S :=
  closure_closure

/-- The closed medial axis of the empty set is empty. -/
@[simp]
lemma medialAxis_empty : medialAxis (∅ : Set X) = ∅ := by
  simp [medialAxis_def]

/-- The closed medial axis of a singleton `{p}` is empty. -/
@[simp]
lemma medialAxis_singleton (p : X) : medialAxis ({p} : Set X) = ∅ := by
  simp [medialAxis_def]

/-- The extended local feature size $\mathrm{lfs}_{\mathrm{e}}(S, p) =
d_{\mathrm{e}}(p, \Sigma_0(S))$ of $S$ at $p$, valued in $[0, \infty]$. -/
noncomputable def localFeatureSizeEdist (S : Set X) (p : X) : ℝ≥0∞ :=
  infEDist p (medialAxisCore S)

/-- Explicit `infEDist` formula for `Metric.localFeatureSizeEdist`. -/
lemma localFeatureSizeEdist_def (S : Set X) (p : X) :
    localFeatureSizeEdist S p = infEDist p (medialAxisCore S) := by rfl

/-- The extended local feature size of the empty set is `⊤` at every point `p`. -/
@[simp]
lemma localFeatureSizeEdist_empty (p : X) : localFeatureSizeEdist (∅ : Set X) p = ⊤ := by
  simp [localFeatureSizeEdist_def]

/-- The extended medial reach $\mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S) =
\inf_{p \in S} d_{\mathrm{e}}(p, \Sigma_0(S)) \in [0, \infty]$. -/
noncomputable def medialReachEdist (S : Set X) : ℝ≥0∞ :=
  ⨅ p ∈ S, infEDist p (medialAxisCore S)

/-- Explicit `iInf` formula for `Metric.medialReachEdist`. -/
lemma medialReachEdist_def (S : Set X) :
    medialReachEdist S = ⨅ p ∈ S, infEDist p (medialAxisCore S) := by rfl

/-- The extended medial reach is the infimum of the extended local feature size over $S$. -/
lemma medialReachEdist_eq_iInf_localFeatureSizeEdist (S : Set X) :
    medialReachEdist S = ⨅ p ∈ S, localFeatureSizeEdist S p := by rfl

/-- For every $p \in S$, the extended medial reach bounds $\mathrm{lfs}_{\mathrm{e}}(S, p)$
below. -/
lemma medialReachEdist_le_localFeatureSizeEdist {S : Set X} {p : X} (hp : p ∈ S) :
    medialReachEdist S ≤ localFeatureSizeEdist S p :=
  iInf₂_le p hp

/-- The extended medial reach of the empty set is `⊤`. -/
@[simp]
lemma medialReachEdist_empty : medialReachEdist (∅ : Set X) = ⊤ := by
  simp [medialReachEdist_def]

/-- Whenever $\Sigma_0(S) = \emptyset$, the extended medial reach of $S$ is $\infty$. -/
lemma medialReachEdist_eq_top_of_medialAxisCore_eq_empty {S : Set X}
    (h : medialAxisCore S = ∅) : medialReachEdist S = ⊤ := by
  simp [medialReachEdist_def, h]

/-- The extended medial reach of a singleton `{p}` is `⊤`. -/
@[simp]
lemma medialReachEdist_singleton (p : X) : medialReachEdist ({p} : Set X) = ⊤ :=
  medialReachEdist_eq_top_of_medialAxisCore_eq_empty (medialAxisCore_singleton p)

/-- The real medial reach $\mathrm{reach}^{\mathrm{med}}(S) \in [0, \infty)$, equal to the finite
real value of `medialReachEdist S` when finite and $0$ when `medialReachEdist S = ⊤`. -/
noncomputable def medialReach (S : Set X) : ℝ :=
  (medialReachEdist S).toReal

/-- Explicit `ENNReal.toReal` formula for `Metric.medialReach`. -/
lemma medialReach_def (S : Set X) : medialReach S = (medialReachEdist S).toReal := by rfl

/-- The real medial reach of any subset is nonnegative. -/
lemma medialReach_nonneg (S : Set X) : 0 ≤ medialReach S :=
  ENNReal.toReal_nonneg

/-- When `medialReachEdist S ≠ ⊤`, coercing `medialReach S` back to `ℝ≥0∞` recovers
`medialReachEdist S`. -/
lemma ofReal_medialReach {S : Set X} (h : medialReachEdist S ≠ ⊤) :
    ENNReal.ofReal (medialReach S) = medialReachEdist S :=
  ENNReal.ofReal_toReal h

/-- The real medial reach of the empty set is `0` (as `⊤.toReal = 0`). -/
@[simp]
lemma medialReach_empty : medialReach (∅ : Set X) = 0 := by
  simp [medialReach_def]

end PseudoMetricSpace

/-! ### Norm and real inner-product characterizations of `metricProjSet` -/

section SeminormedAddCommGroup

variable {V : Type*} [SeminormedAddCommGroup V]

/-- In a seminormed additive commutative group, $p \in \Pi_S(x)$ holds if and only if $p \in S$ and
$\|x - p\| \le \|x - q\|$ for all $q \in S$. -/
lemma mem_metricProjSet_iff_norm {S : Set V} {x p : V} :
    p ∈ metricProjSet S x ↔ p ∈ S ∧ ∀ q ∈ S, ‖x - p‖ ≤ ‖x - q‖ := by
  simp [dist_eq_norm]

/-- Norm set-builder representation of $\Pi_S(x)$ in a seminormed additive commutative group. -/
lemma metricProjSet_eq_norm (S : Set V) (x : V) :
    metricProjSet S x = {p ∈ S | ∀ q ∈ S, ‖x - p‖ ≤ ‖x - q‖} :=
  Set.ext fun _ ↦ mem_metricProjSet_iff_norm

end SeminormedAddCommGroup

section SeminormedInnerProductSpace

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a real inner product space, $p \in \Pi_S(x)$ holds if and only if $p \in S$ and
$2\langle x - p, q - p\rangle \le \|q - p\|^2$ for every $q \in S$. -/
lemma mem_metricProjSet_iff_inner_le_norm_sq {S : Set V} {x p : V} :
    p ∈ metricProjSet S x ↔ p ∈ S ∧ ∀ q ∈ S, 2 * ⟪x - p, q - p⟫ ≤ ‖q - p‖ ^ 2 := by
  rw [mem_metricProjSet_iff_norm]
  refine and_congr_right' (forall₂_congr fun q _ ↦ ?_)
  have hsq : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, q - p⟫ + ‖q - p‖ ^ 2 := by
    have hsub : x - q = (x - p) - (q - p) := by abel
    rw [hsub, norm_sub_sq_real]
  constructor
  · intro hle
    have hpow : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by gcongr
    linarith
  · intro hle
    have hpow : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - q)]

end SeminormedInnerProductSpace

/-! ### Five-way extended-distance infimum symmetry and medial reach identities -/

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X]

/-- Symmetry of the extended-distance infimum between arbitrary subsets $A, B \subseteq X$:
$\inf_{a \in A} d_{\mathrm{e}}(a, B) = \inf_{b \in B} d_{\mathrm{e}}(b, A)$. -/
theorem iInf_infEDist_comm (A B : Set X) :
    (⨅ a ∈ A, infEDist a B) = ⨅ b ∈ B, infEDist b A := by
  simp only [infEDist]
  rw [iInf₂_comm]
  simp_rw [edist_comm]

/-- Identification of $\inf_{a \in A} d_{\mathrm{e}}(a, B)$ with the joint product infimum
$\inf_{(a, b) \in A \times B} d_{\mathrm{e}}(a, b)$. -/
theorem iInf_infEDist_eq_prod (A B : Set X) :
    (⨅ a ∈ A, infEDist a B) = ⨅ z ∈ A ×ˢ B, edist z.1 z.2 := by
  simp only [infEDist, biInf_prod]

/-- Invariance of $\inf_{a \in A} d_{\mathrm{e}}(a, B)$ upon replacing $B$ by $\overline{B}$. -/
theorem iInf_infEDist_closure_right (A B : Set X) :
    (⨅ a ∈ A, infEDist a (closure B)) = ⨅ a ∈ A, infEDist a B := by
  simp_rw [infEDist_closure]

/-- Invariance of $\inf_{a \in A} d_{\mathrm{e}}(a, B)$ upon replacing $A$ by $\overline{A}$. -/
theorem iInf_infEDist_closure_left (A B : Set X) :
    (⨅ a ∈ closure A, infEDist a B) = ⨅ a ∈ A, infEDist a B := by
  rw [iInf_infEDist_comm, iInf_infEDist_closure_right, iInf_infEDist_comm]

/-- Simultaneous closure invariance
$\inf_{a \in \overline{A}} d_{\mathrm{e}}(a, \overline{B}) =
\inf_{a \in A} d_{\mathrm{e}}(a, B)$. -/
theorem iInf_infEDist_closure_both (A B : Set X) :
    (⨅ a ∈ closure A, infEDist a (closure B)) = ⨅ a ∈ A, infEDist a B := by
  rw [iInf_infEDist_closure_right, iInf_infEDist_closure_left]

end PseudoEMetricSpace

section MedialSymmetry

variable {X : Type*} [PseudoMetricSpace X]

/-- The extended distance from $p$ to the closed medial axis $\Sigma(S)$ coincides with the
extended distance to $\Sigma_0(S)$. -/
theorem infEDist_medialAxis (S : Set X) (p : X) :
    infEDist p (medialAxis S) = infEDist p (medialAxisCore S) :=
  infEDist_closure

/-- The extended local feature size $\mathrm{lfs}_{\mathrm{e}}(S, p)$ equals
$d_{\mathrm{e}}(p, \Sigma(S))$. -/
theorem localFeatureSizeEdist_eq_infEDist_medialAxis (S : Set X) (p : X) :
    localFeatureSizeEdist S p = infEDist p (medialAxis S) :=
  (infEDist_medialAxis S p).symm

/-- Representation of `medialReachEdist S` using the closed medial axis $\Sigma(S)$. -/
theorem medialReachEdist_eq_iInf_medialAxis (S : Set X) :
    medialReachEdist S = ⨅ p ∈ S, infEDist p (medialAxis S) :=
  (iInf_infEDist_closure_right S (medialAxisCore S)).symm

/-- Dual representation of `medialReachEdist S` as
$\inf_{x \in \Sigma_0(S)} d_{\mathrm{e}}(x, S)$. -/
theorem medialReachEdist_eq_iInf_medialAxisCore_infEDist (S : Set X) :
    medialReachEdist S = ⨅ x ∈ medialAxisCore S, infEDist x S :=
  iInf_infEDist_comm S (medialAxisCore S)

/-- Dual closed-medial-axis representation
$\mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S) = \inf_{x \in \Sigma(S)} d_{\mathrm{e}}(x, S)$. -/
theorem medialReachEdist_eq_iInf_medialAxis_infEDist (S : Set X) :
    medialReachEdist S = ⨅ x ∈ medialAxis S, infEDist x S := by
  rw [medialReachEdist_eq_iInf_medialAxisCore_infEDist, ← iInf_infEDist_closure_left,
    medialAxis_def]

/-- Joint product-infimum representation of `medialReachEdist S` over $S \times \Sigma_0(S)$. -/
theorem medialReachEdist_eq_iInf_prod (S : Set X) :
    medialReachEdist S = ⨅ z ∈ S ×ˢ medialAxisCore S, edist z.1 z.2 :=
  iInf_infEDist_eq_prod S (medialAxisCore S)

/-- Double-infimum representation of `medialReachEdist S` over $p \in S$ and $x \in \Sigma_0(S)$. -/
theorem medialReachEdist_eq_biInf_edist (S : Set X) :
    medialReachEdist S = ⨅ p ∈ S, ⨅ x ∈ medialAxisCore S, edist p x := by rfl

/-- Every point $x \in \mathrm{Unp}(S)$ has nonempty metric projection set $\Pi_S(x)$. -/
lemma metricProjSet_nonempty_of_mem_unpSet {S : Set X} {x : X} (hx : x ∈ unpSet S) :
    (metricProjSet S x).Nonempty :=
  let ⟨p, hp, _⟩ := hx
  ⟨p, hp⟩

/-- For $x \in \mathrm{Unp}(S)$, $\pi_S(x)$ belongs to $\Pi_S(x)$. -/
lemma nearestPointProj_mem_metricProjSet_of_mem_unpSet {S : Set X} {x : X} (hx : x ∈ unpSet S) :
    nearestPointProj S x ∈ metricProjSet S x :=
  nearestPointProj_mem_metricProjSet (metricProjSet_nonempty_of_mem_unpSet hx)

/-- For $x \in \mathrm{Unp}(S)$, every point of $\Pi_S(x)$ equals $\pi_S(x)$. -/
theorem eq_nearestPointProj_of_mem_unpSet {S : Set X} {x p : X} (hx : x ∈ unpSet S)
    (hp : p ∈ metricProjSet S x) : p = nearestPointProj S x :=
  hx.unique hp (nearestPointProj_mem_metricProjSet_of_mem_unpSet hx)

/-- On $\mathrm{Unp}(S)$, the metric projection set $\Pi_S(x)$ is the singleton $\{\pi_S(x)\}$. -/
theorem metricProjSet_eq_singleton_of_mem_unpSet {S : Set X} {x : X} (hx : x ∈ unpSet S) :
    metricProjSet S x = {nearestPointProj S x} := by
  ext p
  exact ⟨eq_nearestPointProj_of_mem_unpSet hx,
    fun hp ↦ hp.symm ▸ nearestPointProj_mem_metricProjSet_of_mem_unpSet hx⟩

/-- For $x \in \mathrm{Unp}(S)$, the nearest-point projection $\pi_S(x)$ lies in $S$. -/
theorem nearestPointProj_mem_of_mem_unpSet {S : Set X} {x : X} (hx : x ∈ unpSet S) :
    nearestPointProj S x ∈ S :=
  nearestPointProj_mem (metricProjSet_nonempty_of_mem_unpSet hx)

/-- For $x \in \mathrm{Unp}(S)$, $d(x, \pi_S(x)) = d(x, S)$. -/
theorem dist_nearestPointProj_of_mem_unpSet {S : Set X} {x : X} (hx : x ∈ unpSet S) :
    dist x (nearestPointProj S x) = infDist x S :=
  dist_nearestPointProj (metricProjSet_nonempty_of_mem_unpSet hx)

/-- For $x \in \mathrm{Unp}(S)$, $d_{\mathrm{e}}(x, \pi_S(x)) = d_{\mathrm{e}}(x, S)$. -/
theorem edist_nearestPointProj_of_mem_unpSet {S : Set X} {x : X} (hx : x ∈ unpSet S) :
    edist x (nearestPointProj S x) = infEDist x S := by
  have hmem := nearestPointProj_mem_metricProjSet_of_mem_unpSet hx
  exact (mem_metricProjSet_iff_edist_eq_infEDist.mp hmem).2

/-- No point with a unique nearest point in $S$ can belong to $\Sigma_0(S)$. -/
lemma notMem_medialAxisCore_of_mem_unpSet {S : Set X} {x : X} (hx : x ∈ unpSet S) :
    x ∉ medialAxisCore S := by
  rintro ⟨p, hp, q, hq, hpq⟩
  exact hpq (hx.unique hp hq)

/-- $\mathrm{Unp}(S)$ and $\Sigma_0(S)$ are always disjoint. -/
lemma disjoint_unpSet_medialAxisCore (S : Set X) : Disjoint (unpSet S) (medialAxisCore S) :=
  Set.disjoint_left.mpr fun _ hx ↦ notMem_medialAxisCore_of_mem_unpSet hx

end MedialSymmetry

/-! ### Metric-space disjointness and on-set projection behavior -/

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space, $\Pi_S(x) = \{x\}$ whenever $x \in S$. -/
lemma metricProjSet_eq_singleton_of_mem {S : Set X} {x : X} (hx : x ∈ S) :
    metricProjSet S x = {x} := by
  ext p
  simp only [mem_metricProjSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, ?_⟩
  · exact dist_le_zero.mp ((hle x hx).trans_eq (dist_self x)) |>.symm
  · rintro rfl
    exact self_mem_metricProjSet hx

/-- Every point $x \in S$ in a metric space has a unique nearest point in $S$. -/
lemma hasUniqueNearestPoint_of_mem {S : Set X} {x : X} (hx : x ∈ S) :
    HasUniqueNearestPoint S x := by
  rw [hasUniqueNearestPoint_iff, metricProjSet_eq_singleton_of_mem hx]
  exact ⟨x, rfl, fun _ h ↦ h⟩

/-- Every subset $S$ of a metric space is contained in $\mathrm{Unp}(S)$. -/
theorem subset_unpSet (S : Set X) : S ⊆ unpSet S :=
  fun _ hx ↦ hasUniqueNearestPoint_of_mem hx

/-- On $S$ itself, the nearest-point projection $\pi_S$ is the identity: $\pi_S(x) = x$. -/
theorem nearestPointProj_of_mem {S : Set X} {x : X} (hx : x ∈ S) :
    nearestPointProj S x = x :=
  (eq_nearestPointProj_of_mem_unpSet (subset_unpSet S hx) (self_mem_metricProjSet hx)).symm

/-- In a metric space, $S$ and its medial axis core $\Sigma_0(S)$ are disjoint. -/
theorem disjoint_medialAxisCore (S : Set X) : Disjoint S (medialAxisCore S) :=
  (disjoint_unpSet_medialAxisCore S).mono_left (subset_unpSet S)

/-- Set-intersection form of disjointness: $S \cap \Sigma_0(S) = \emptyset$. -/
theorem inter_medialAxisCore_eq_empty (S : Set X) : S ∩ medialAxisCore S = ∅ :=
  (disjoint_medialAxisCore S).inter_eq

end MetricSpace

/-! ### Proper spaces and tubular uniqueness characterization of medial reach -/

section ProperSpace

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- In a proper space, every nonempty closed subset $S$ has nonempty metric projection set
$\Pi_S(x)$ at every $x \in X$. -/
theorem metricProjSet_nonempty {S : Set X} (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (x : X) :
    (metricProjSet S x).Nonempty := by
  obtain ⟨p, hp, hdist⟩ := hS_closed.exists_infDist_eq_dist hS_ne x
  exact ⟨p, mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hp, hdist.symm⟩⟩

/-- In a proper space, for any nonempty closed subset $S$, the unique-nearest-point locus is the
exact complement of the medial axis core: $\mathrm{Unp}(S) = X \setminus \Sigma_0(S)$. -/
theorem unpSet_eq_compl_medialAxisCore {S : Set X} (hS_ne : S.Nonempty) (hS_closed : IsClosed S) :
    unpSet S = (medialAxisCore S)ᶜ := by
  ext x
  simp only [mem_compl_iff]
  refine ⟨notMem_medialAxisCore_of_mem_unpSet, fun hx ↦ ?_⟩
  obtain ⟨p, hp⟩ := metricProjSet_nonempty hS_ne hS_closed x
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hqp
  exact hx ⟨p, hp, q, hq, Ne.symm hqp⟩

/-- Pointwise complement equivalence $x \in \mathrm{Unp}(S) \iff x \notin \Sigma_0(S)$ for a
nonempty closed subset $S$ of a proper space. -/
lemma mem_unpSet_iff_notMem_medialAxisCore {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {x : X} : x ∈ unpSet S ↔ x ∉ medialAxisCore S := by
  rw [unpSet_eq_compl_medialAxisCore hS_ne hS_closed, mem_compl_iff]

/-- Tubular uniqueness characterization of extended medial reach in a proper space: for a nonempty
closed set $S$ and any $r \in [0, \infty]$, the open $r$-tubular neighborhood
$\{x \mid d_{\mathrm{e}}(x, S) < r\}$ lies in $\mathrm{Unp}(S)$ if and only if
$r \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$. -/
theorem infEDist_lt_subset_unpSet_iff {S : Set X} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (r : ℝ≥0∞) : {x : X | infEDist x S < r} ⊆ unpSet S ↔ r ≤ medialReachEdist S := by
  rw [unpSet_eq_compl_medialAxisCore hS_ne hS_closed,
    medialReachEdist_eq_iInf_medialAxisCore_infEDist]
  constructor
  · intro hsub
    refine le_iInf₂ fun x hx ↦ ?_
    by_contra! hlt
    exact hsub hlt hx
  · rintro hr x (hx : infEDist x S < r) hx_med
    have hle : (⨅ z ∈ medialAxisCore S, infEDist z S) ≤ infEDist x S := iInf₂_le x hx_med
    exact not_lt_of_ge (hr.trans hle) hx

/-- Real-distance tubular uniqueness characterization for nonempty closed subsets of a proper
space: $\{x \mid d(x, S) < R\} \subseteq \mathrm{Unp}(S) \iff
\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$. -/
theorem infDist_lt_subset_unpSet_iff {S : Set X} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (R : ℝ) : {x : X | infDist x S < R} ⊆ unpSet S ↔ ENNReal.ofReal R ≤ medialReachEdist S := by
  rw [← infEDist_lt_subset_unpSet_iff hS_ne hS_closed (ENNReal.ofReal R)]
  suffices hset : {x : X | infDist x S < R} = {x : X | infEDist x S < ENNReal.ofReal R} by
    rw [hset]
  ext x
  change infDist x S < R ↔ infEDist x S < ENNReal.ofReal R
  rcases le_or_gt R 0 with hR | hR
  · simp only [ENNReal.ofReal_of_nonpos hR, not_lt_zero, iff_false, not_lt]
    exact hR.trans infDist_nonneg
  · rw [infDist, ← ENNReal.lt_ofReal_iff_toReal_lt (infEDist_ne_top hS_ne)]

end ProperSpace

/-! ### Convexity, segment uniqueness, projection continuity, and witnesses -/

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Variational inequality characterization of nearest points on a convex subset $C$ of a real
inner product space: $p \in \Pi_C(x) \iff p \in C \wedge \forall q \in C,\;
\langle x - p, q - p\rangle \le 0$. -/
lemma mem_metricProjSet_iff_inner_le_zero {C : Set V} (hC : Convex ℝ C) {x p : V} :
    p ∈ metricProjSet C x ↔ p ∈ C ∧ ∀ q ∈ C, ⟪x - p, q - p⟫ ≤ 0 := by
  rw [mem_metricProjSet_iff_norm]
  refine ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hinn⟩ ↦ ⟨hp, ?_⟩⟩
  · have : Nonempty C := ⟨⟨p, hp⟩⟩
    have hiInf : ‖x - p‖ = ⨅ w : C, ‖x - w‖ :=
      le_antisymm (le_ciInf fun w ↦ hle w.1 w.2)
        (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨p, hp⟩ : C))
    exact (norm_eq_iInf_iff_real_inner_le_zero hC hp).mp hiInf
  · have hiInf : ‖x - p‖ = ⨅ w : C, ‖x - w‖ :=
      (norm_eq_iInf_iff_real_inner_le_zero hC hp).mpr hinn
    intro q hq
    rw [hiInf]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨q, hq⟩ : C)

/-- For any convex subset $C$ of a real inner product space and every $x \in V$, $\Pi_C(x)$ has at
most one element. -/
theorem subsingleton_metricProjSet_of_convex {C : Set V} (hC : Convex ℝ C) (x : V) :
    (metricProjSet C x).Subsingleton := by
  intro p hp q hq
  obtain ⟨hpC, hp_in⟩ := (mem_metricProjSet_iff_inner_le_zero hC).mp hp
  obtain ⟨hqC, hq_in⟩ := (mem_metricProjSet_iff_inner_le_zero hC).mp hq
  have h1 : ⟪x - p, q - p⟫ ≤ 0 := hp_in q hqC
  have h2 : ⟪x - q, p - q⟫ ≤ 0 := hq_in p hpC
  have hself : ⟪q - p, q - p⟫ ≤ 0 := by
    have hdecomp : ⟪q - p, q - p⟫ = ⟪x - p, q - p⟫ + ⟪x - q, p - q⟫ := by
      have hqp : q - p = (x - p) - (x - q) := by abel
      have hpq : p - q = -(q - p) := by abel
      rw [hpq, inner_neg_right]
      nth_rw 1 [hqp]
      rw [inner_sub_left]
      ring
    linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself) |>.symm

/-- Every convex subset $C$ of a real inner product space has empty medial axis core:
$\Sigma_0(C) = \emptyset$. -/
theorem medialAxisCore_eq_empty_of_convex {C : Set V} (hC : Convex ℝ C) :
    medialAxisCore C = ∅ := by
  ext x
  simp only [mem_medialAxisCore_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro p hp q hq hpq
  exact hpq ((subsingleton_metricProjSet_of_convex hC x) hp hq)

/-- Every convex subset $C$ of a real inner product space has empty closed medial axis:
$\Sigma(C) = \emptyset$. -/
theorem medialAxis_eq_empty_of_convex {C : Set V} (hC : Convex ℝ C) :
    medialAxis C = ∅ := by
  rw [medialAxis_def, medialAxisCore_eq_empty_of_convex hC, closure_empty]

/-- Every convex subset $C$ of a real inner product space has infinite extended medial reach:
$\mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(C) = \infty$. -/
theorem medialReachEdist_eq_top_of_convex {C : Set V} (hC : Convex ℝ C) :
    medialReachEdist C = ⊤ :=
  medialReachEdist_eq_top_of_medialAxisCore_eq_empty (medialAxisCore_eq_empty_of_convex hC)

/-- Hilbert's projection theorem in unique-nearest-point form: every nonempty complete convex
subset $C$ of a real inner product space $V$ satisfies $\mathrm{Unp}(C) = V$. -/
theorem unpSet_eq_univ_of_isComplete_convex {C : Set V} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) : unpSet C = Set.univ := by
  ext x
  simp only [mem_unpSet_iff, hasUniqueNearestPoint_iff, mem_univ, iff_true]
  obtain ⟨p, hpC, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv x
  have hp : p ∈ metricProjSet C x := by
    rw [mem_metricProjSet_iff_norm]
    refine ⟨hpC, fun q hq ↦ ?_⟩
    rw [hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨q, hq⟩ : C)
  exact ⟨p, hp, fun q hq ↦ (subsingleton_metricProjSet_of_convex hC_conv x) hq hp⟩

/-- In a complete real inner product space $V$, every nonempty closed convex subset $C$ satisfies
$\mathrm{Unp}(C) = V$. -/
theorem unpSet_eq_univ_of_isClosed_convex [CompleteSpace V] {C : Set V} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) : unpSet C = Set.univ :=
  unpSet_eq_univ_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv

/-- Interior-segment uniqueness of nearest points in a real inner product space: if $p \in \Pi_S(x)$
and $t \in [0, 1)$, then the interpolated point $y_t = (1 - t)p + t x$ has $\Pi_S(y_t) = \{p\}$. -/
theorem metricProjSet_combo_eq_singleton {S : Set V} {x p : V} (hp : p ∈ metricProjSet S x)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    metricProjSet S ((1 - t) • p + t • x) = {p} := by
  obtain ⟨hpS, hinner⟩ := mem_metricProjSet_iff_inner_le_norm_sq.mp hp
  set y : V := (1 - t) • p + t • x
  have hyp : y - p = t • (x - p) := by
    simp only [y, sub_smul, one_smul, smul_sub]
    abel
  have hdiff (q : V) (hq : q ∈ S) : (1 - t) * ‖q - p‖ ^ 2 ≤ ‖y - q‖ ^ 2 - ‖y - p‖ ^ 2 := by
    have hyq : y - q = (y - p) - (q - p) := by abel
    have hsq : ‖y - q‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * t * ⟪x - p, q - p⟫ + ‖q - p‖ ^ 2 := by
      rw [hyq, norm_sub_sq_real, hyp, real_inner_smul_left]
      ring
    have hmul : t * (2 * ⟪x - p, q - p⟫) ≤ t * ‖q - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hinner q hq) ht.1
    linarith
  have hp_mem : p ∈ metricProjSet S y := by
    rw [mem_metricProjSet_iff_norm]
    refine ⟨hpS, fun q hq ↦ ?_⟩
    have h1 : 0 ≤ (1 - t) * ‖q - p‖ ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
    have h2 : ‖y - p‖ ^ 2 ≤ ‖y - q‖ ^ 2 := by linarith [hdiff q hq]
    nlinarith [norm_nonneg (y - p), norm_nonneg (y - q)]
  ext q
  simp only [mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp_mem⟩
  obtain ⟨hqS, hle⟩ := mem_metricProjSet_iff_norm.mp hq
  have hpow : ‖y - q‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
    have hqp := hle p hpS
    gcongr
  have hzero : ‖q - p‖ ^ 2 ≤ 0 := by
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    nlinarith [hdiff q hqS]
  have hnorm : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p), sq_nonneg ‖q - p‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- For $p \in \Pi_S(x)$ and $t \in [0, 1)$ in a real inner product space,
$(1 - t)p + t x \in \mathrm{Unp}(S) \setminus \Sigma_0(S)$. -/
theorem combo_mem_unpSet_diff_medialAxisCore {S : Set V} {x p : V} (hp : p ∈ metricProjSet S x)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 - t) • p + t • x ∈ unpSet S \ medialAxisCore S := by
  have hproj := metricProjSet_combo_eq_singleton hp ht
  have hunp : (1 - t) • p + t • x ∈ unpSet S := by
    rw [mem_unpSet_iff, hasUniqueNearestPoint_iff, hproj]
    exact ⟨p, rfl, fun _ h ↦ h⟩
  exact ⟨hunp, notMem_medialAxisCore_of_mem_unpSet hunp⟩

/-- For $p \in \Pi_S(x)$ and $t \in [0, 1)$ in a real inner product space,
$\pi_S((1 - t)p + t x) = p$. -/
theorem nearestPointProj_combo_eq {S : Set V} {x p : V} (hp : p ∈ metricProjSet S x)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    nearestPointProj S ((1 - t) • p + t • x) = p := by
  have hunp := (combo_mem_unpSet_diff_medialAxisCore hp ht).1
  have hp_mem : p ∈ metricProjSet S ((1 - t) • p + t • x) := by
    rw [metricProjSet_combo_eq_singleton hp ht]
    exact mem_singleton p
  exact (eq_nearestPointProj_of_mem_unpSet hunp hp_mem).symm

end InnerProductSpace

/-! ### Continuity of nearest-point projection on `unpSet` in proper metric spaces -/

section ProjectionContinuity

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space, for any nonempty closed subset $S$, the nearest-point projection
$\pi_S$ is continuous at every point $x \in \mathrm{Unp}(S)$. -/
theorem continuousAt_nearestPointProj {S : Set X} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    {x : X} (hx : x ∈ unpSet S) : ContinuousAt (nearestPointProj S) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set p := nearestPointProj S x
  set R := infDist x S + 2
  set K : Set X := (S ∩ closedBall x R) ∩ {q : X | ε ≤ dist q p}
  have hK_compact : IsCompact K :=
    ((isCompact_closedBall x R).inter_left hS_closed).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hball_mem : ∀ y : X, dist y x < 1 →
      nearestPointProj S y ∈ S ∩ closedBall x R ∧
        dist x (nearestPointProj S y) ≤ infDist x S + 2 * dist y x := by
    intro y hy
    have hne_y := metricProjSet_nonempty hS_ne hS_closed y
    have hmem_y : nearestPointProj S y ∈ S := nearestPointProj_mem hne_y
    have hdist_y : dist y (nearestPointProj S y) = infDist y S := dist_nearestPointProj hne_y
    have hinf_le : infDist y S ≤ infDist x S + dist y x := infDist_le_infDist_add_dist
    have hbound : dist x (nearestPointProj S y) ≤ infDist x S + 2 * dist y x := by
      calc dist x (nearestPointProj S y)
        _ ≤ dist x y + dist y (nearestPointProj S y) := dist_triangle _ _ _
        _ = dist y x + infDist y S := by rw [dist_comm x y, hdist_y]
        _ ≤ dist y x + (infDist x S + dist y x) := by linarith
        _ = infDist x S + 2 * dist y x := by ring
    refine ⟨⟨hmem_y, ?_⟩, hbound⟩
    rw [mem_closedBall, dist_comm]
    linarith
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun {y} hy ↦ ?_⟩
    have hyS := (hball_mem y hy).1
    by_contra! hge
    have hmemK : nearestPointProj S y ∈ K := ⟨hyS, hge⟩
    rw [hK_empty] at hmemK
    exact hmemK
  · obtain ⟨q₀, hq₀K, hq₀_min⟩ :=
      hK_compact.exists_isMinOn hK_ne (by fun_prop : Continuous fun q ↦ dist x q).continuousOn
    set δ := dist x q₀ - infDist x S
    have hδ_pos : 0 < δ := by
      have hle : infDist x S ≤ dist x q₀ := infDist_le_dist_of_mem hq₀K.1.1
      rcases hle.eq_or_lt with heq | hlt
      · exfalso
        have hq₀_proj : q₀ ∈ metricProjSet S x :=
          mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hq₀K.1.1, heq.symm⟩
        have hq₀_eq : q₀ = p := eq_nearestPointProj_of_mem_unpSet hx hq₀_proj
        have hge : ε ≤ dist q₀ p := hq₀K.2
        rw [hq₀_eq, dist_self] at hge
        linarith
      · exact sub_pos.mpr hlt
    refine ⟨min 1 (δ / 3), lt_min zero_lt_one (by positivity), fun {y} hy ↦ ?_⟩
    have hy1 : dist y x < 1 := hy.trans_le (min_le_left _ _)
    have hyδ : dist y x < δ / 3 := hy.trans_le (min_le_right _ _)
    obtain ⟨hyS, hbound⟩ := hball_mem y hy1
    by_contra! hge
    have hmemK : nearestPointProj S y ∈ K := ⟨hyS, hge⟩
    have hmin_le : dist x q₀ ≤ dist x (nearestPointProj S y) := hq₀_min hmemK
    linarith

end ProjectionContinuity

/-! ### Explicit separation and reach witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- At $0 \in \mathbb{R}$, the metric projection set onto $\{-1, 1\}$ is $\{-1, 1\}$. -/
theorem metricProjSet_pair_neg_one_one_zero :
    metricProjSet ({-1, 1} : Set ℝ) 0 = {-1, 1} := by
  ext p
  simp only [mem_metricProjSet_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num [Real.dist_eq]

/-- The medial axis core of $S_{\pm} = \{-1, 1\} \subseteq \mathbb{R}$ is $\{0\}$. -/
theorem medialAxisCore_pair_neg_one_one :
    medialAxisCore ({-1, 1} : Set ℝ) = {0} := by
  ext x
  simp only [mem_medialAxisCore_iff, mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, q, hq, hpq⟩
    have heq : dist x p = dist x q := dist_eq_of_mem_metricProjSet hp hq
    have hpS : p = -1 ∨ p = 1 := hp.1
    have hqS : q = -1 ∨ q = 1 := hq.1
    have hpm : dist x (-1) = dist x 1 := by
      rcases hpS with rfl | rfl <;> rcases hqS with rfl | rfl
      · exact (hpq rfl).elim
      · exact heq
      · exact heq.symm
      · exact (hpq rfl).elim
    rw [Real.dist_eq, Real.dist_eq] at hpm
    have hsq : (x - (-1)) ^ 2 = (x - 1) ^ 2 := by
      rw [← sq_abs (x - (-1)), ← sq_abs (x - 1), hpm]
    linarith
  · rintro rfl
    refine ⟨-1, ?_, 1, ?_, by norm_num⟩
    · rw [metricProjSet_pair_neg_one_one_zero]
      simp
    · rw [metricProjSet_pair_neg_one_one_zero]
      simp

/-- The closed medial axis of $S_{\pm} = \{-1, 1\} \subseteq \mathbb{R}$ is $\{0\}$. -/
theorem medialAxis_pair_neg_one_one :
    medialAxis ({-1, 1} : Set ℝ) = {0} := by
  rw [medialAxis_def, medialAxisCore_pair_neg_one_one, closure_singleton]

/-- On $\mathbb{R}$, the unique-nearest-point locus of $\{-1, 1\}$ equals
$\mathbb{R} \setminus \{0\}$. -/
theorem unpSet_pair_neg_one_one :
    unpSet ({-1, 1} : Set ℝ) = ({0} : Set ℝ)ᶜ := by
  have hclosed : IsClosed ({-1, 1} : Set ℝ) :=
    ((finite_singleton (1 : ℝ)).insert (-1)).isClosed
  rw [unpSet_eq_compl_medialAxisCore ⟨-1, by simp⟩ hclosed, medialAxisCore_pair_neg_one_one]

/-- Negative witness on $\mathbb{R}$: $0 \notin \mathrm{Unp}(\{-1, 1\})$. -/
theorem zero_notMem_unpSet_pair_neg_one_one :
    (0 : ℝ) ∉ unpSet ({-1, 1} : Set ℝ) := by
  rw [unpSet_pair_neg_one_one]
  simp

/-- Negative witness for `HasUniqueNearestPoint` on $\mathbb{R}$: $0$ does not admit a unique
nearest point in $\{-1, 1\}$. -/
theorem not_hasUniqueNearestPoint_pair_neg_one_one_zero :
    ¬HasUniqueNearestPoint ({-1, 1} : Set ℝ) 0 :=
  zero_notMem_unpSet_pair_neg_one_one

/-- Positive witness on $\mathbb{R}$: $1 \in \mathrm{Unp}(\{-1, 1\})$. -/
theorem one_mem_unpSet_pair_neg_one_one :
    (1 : ℝ) ∈ unpSet ({-1, 1} : Set ℝ) :=
  subset_unpSet ({-1, 1} : Set ℝ) (by simp)

/-- Positive witness for `HasUniqueNearestPoint` on $\mathbb{R}$: $1$ admits a unique nearest
point in $\{-1, 1\}$. -/
theorem hasUniqueNearestPoint_pair_neg_one_one_one :
    HasUniqueNearestPoint ({-1, 1} : Set ℝ) 1 :=
  one_mem_unpSet_pair_neg_one_one

/-- The extended medial reach of $\{-1, 1\} \subseteq \mathbb{R}$ equals $1$. -/
theorem medialReachEdist_pair_neg_one_one :
    medialReachEdist ({-1, 1} : Set ℝ) = 1 := by
  rw [medialReachEdist_def, medialAxisCore_pair_neg_one_one, iInf_insert, iInf_singleton,
    infEDist_singleton, infEDist_singleton, edist_dist, edist_dist]
  norm_num [Real.dist_eq]

/-- The real medial reach of $\{-1, 1\} \subseteq \mathbb{R}$ equals $1$. -/
theorem medialReach_pair_neg_one_one :
    medialReach ({-1, 1} : Set ℝ) = 1 := by
  rw [medialReach_def, medialReachEdist_pair_neg_one_one]
  simp

/-- The closed interval $[-1, 1] \subseteq \mathbb{R}$ has $\mathrm{Unp}([-1, 1]) = \mathbb{R}$. -/
theorem unpSet_Icc_neg_one_one :
    unpSet (Icc (-1 : ℝ) 1) = Set.univ :=
  unpSet_eq_univ_of_isClosed_convex ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc (-1) 1)

/-- The closed interval $[-1, 1] \subseteq \mathbb{R}$ has empty medial axis core. -/
theorem medialAxisCore_Icc_neg_one_one :
    medialAxisCore (Icc (-1 : ℝ) 1) = ∅ :=
  medialAxisCore_eq_empty_of_convex (convex_Icc (-1) 1)

/-- The closed interval $[-1, 1] \subseteq \mathbb{R}$ has empty closed medial axis. -/
theorem medialAxis_Icc_neg_one_one :
    medialAxis (Icc (-1 : ℝ) 1) = ∅ :=
  medialAxis_eq_empty_of_convex (convex_Icc (-1) 1)

/-- The closed interval $[-1, 1] \subseteq \mathbb{R}$ has infinite extended medial reach. -/
theorem medialReachEdist_Icc_neg_one_one :
    medialReachEdist (Icc (-1 : ℝ) 1) = ⊤ :=
  medialReachEdist_eq_top_of_convex (convex_Icc (-1) 1)

end RealWitnesses

end Metric
