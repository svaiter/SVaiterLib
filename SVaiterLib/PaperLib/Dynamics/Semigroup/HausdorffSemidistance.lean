/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Dynamics/Semigroup/HausdorffSemidistance.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Dynamics/Semigroup/HausdorffSemidistance.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Topology.MetricSpace.Holder

import TauCeti.Topology.MetricSpace.Holder

/-!
# Asymmetric Hausdorff Semidistance and Local-Hölder Attraction Transitivity

In dissipative dynamical systems and attractor theory, convergence of an evolving set $S_t(D)$ to a
target set $K$ is asymmetric: points of $S_t(D)$ approach $K$, whereas $K$ may be strictly larger
than any single trajectory image $S_t(D)$. This module develops the asymmetric extended Hausdorff
semidistance (directed excess)
$d_H^{\mathrm{ext}}(s, t) = \sup_{x \in s} \inf_{y \in t} d^{\mathrm{ext}}(x, y) \in [0, \infty]$
on pseudo-extended-metric spaces (`Metric.hausdorffESemidist`) and its real projection
`Metric.hausdorffSemidist` on pseudometric spaces, together with explicit boundedness and
nonemptiness guards against the totalized truncation `(⊤ : ℝ≥0∞).toReal = 0`.

We further establish Hölder image distortion of `Metric.hausdorffESemidist`, forward-image
subadditivity under additive semigroup laws, the balanced exponential transitivity estimate under
exponentially growing spatial Hölder bounds, and concrete asymmetry witnesses on nontrivial metric
spaces and on $\mathbb{R}$.

## Main declarations

- `Metric.hausdorffESemidist`: directed extended Hausdorff semidistance
  `⨆ x ∈ s, Metric.infEDist x t` valued in `ℝ≥0∞`.
- `Metric.hausdorffEDist_eq_max_hausdorffESemidist`, `Metric.hausdorffESemidist_triangle`,
  `Metric.hausdorffESemidist_eq_zero_iff_subset_closure`, `Metric.hausdorffESemidist_image`:
  relation to symmetric `Metric.hausdorffEDist`, directed triangle inequality, closure-inclusion
  zero criterion, and isometry invariance.
- `Metric.hausdorffSemidist`: real-valued Hausdorff semidistance `(hausdorffESemidist s t).toReal`.
- `Metric.hausdorffESemidist_ne_top`, `Metric.ofReal_hausdorffSemidist`,
  `Metric.infDist_le_hausdorffSemidist`, `Metric.hausdorffSemidist_le_of_forall_le`,
  `Metric.hausdorffSemidist_eq_zero_iff_subset_closure`: finiteness and real-valued bridges.
- `Metric.semigroup_image_add_eq`, `Metric.semigroup_image_add_subset`,
  `Metric.holderOnWith_of_dist_le_mul_rpow`, `Metric.continuousOn_of_dist_le_mul_rpow`,
  `Metric.hausdorffESemidist_image_le_of_dist_le_mul_rpow`, `Metric.holder_transitivity_rate_pos`,
  `Metric.hausdorffESemidist_exp_attraction_trans_of_holderOn`: semigroup image identities, Hölder
  distortion, and balanced exponential attraction transitivity.
- `Metric.exists_hausdorffSemidist_ne_comm`,
  `Metric.hausdorffSemidist_Icc_zero_one_singleton_zero`,
  `Metric.hausdorffSemidist_singleton_zero_Icc_zero_one`: asymmetry witnesses on nontrivial metric
  spaces and on `[0, 1] ⊆ ℝ` versus `{0}`.
-/

public section

open Set Bornology
open scoped NNReal ENNReal

namespace Metric

/-! ### Extended Hausdorff semidistance in `ℝ≥0∞` -/

section PseudoEMetricSpace

variable {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]

/-- The asymmetric extended Hausdorff semidistance (directed excess) from `s` to `t`, defined as
$\sup_{x \in s} \inf_{y \in t} d^{\mathrm{ext}}(x, y)$ in `ℝ≥0∞`. -/
noncomputable def hausdorffESemidist (s t : Set α) : ℝ≥0∞ :=
  ⨆ x ∈ s, infEDist x t

/-- Function-level definitional equality for `Metric.hausdorffESemidist`. -/
lemma hausdorffESemidist_def :
    hausdorffESemidist (α := α) = fun s t ↦ ⨆ x ∈ s, infEDist x t := by
  rfl

/-- Pointwise indexed-supremum representation of `Metric.hausdorffESemidist`. -/
lemma hausdorffESemidist_eq_biSup (s t : Set α) :
    hausdorffESemidist s t = ⨆ x ∈ s, infEDist x t := by
  rfl

/-- Set-supremum representation of `Metric.hausdorffESemidist` over the image `(infEDist · t) '' s`.
-/
lemma hausdorffESemidist_eq_sSup (s t : Set α) :
    hausdorffESemidist s t = sSup ((infEDist · t) '' s) := by
  rw [hausdorffESemidist_eq_biSup, sSup_image]

/-- The extended Hausdorff semidistance from the empty set to any set vanishes. -/
@[simp, grind =]
lemma hausdorffESemidist_empty_left (t : Set α) : hausdorffESemidist ∅ t = 0 := by
  simp [hausdorffESemidist]

/-- Every member of `s` has extended infimum distance to `t` bounded by `hausdorffESemidist s t`. -/
lemma infEDist_le_hausdorffESemidist {s t : Set α} {x : α} (hx : x ∈ s) :
    infEDist x t ≤ hausdorffESemidist s t := by
  rw [hausdorffESemidist_eq_biSup]
  exact le_iSup₂ (f := fun y (_ : y ∈ s) ↦ infEDist y t) x hx

/-- The extended Hausdorff semidistance from a nonempty set to the empty set is `⊤`. -/
lemma hausdorffESemidist_empty_right {s : Set α} (hs : s.Nonempty) :
    hausdorffESemidist s ∅ = ⊤ := by
  rcases hs with ⟨x, hx⟩
  exact top_unique (by simpa using infEDist_le_hausdorffESemidist (t := ∅) hx)

/-- The extended Hausdorff semidistance from any set to itself vanishes. -/
@[simp, grind =]
lemma hausdorffESemidist_self (s : Set α) : hausdorffESemidist s s = 0 := by
  simp only [hausdorffESemidist, ENNReal.iSup_eq_zero]
  exact fun _ hx ↦ infEDist_zero_of_mem hx

/-- Upper bound characterization of `Metric.hausdorffESemidist`. -/
lemma hausdorffESemidist_le_iff {s t : Set α} {r : ℝ≥0∞} :
    hausdorffESemidist s t ≤ r ↔ ∀ x ∈ s, infEDist x t ≤ r := by
  rw [hausdorffESemidist_eq_biSup]
  exact iSup₂_le_iff

/-- Strict lower bound characterization of `Metric.hausdorffESemidist`. -/
lemma lt_hausdorffESemidist_iff {s t : Set α} {r : ℝ≥0∞} :
    r < hausdorffESemidist s t ↔ ∃ x ∈ s, r < infEDist x t := by
  rw [hausdorffESemidist_eq_biSup]
  exact lt_biSup_iff

/-- If `hausdorffESemidist s t < r`, every point of `s` lies within extended distance `< r` of some
point of `t`. -/
lemma exists_edist_lt_of_hausdorffESemidist_lt {s t : Set α} {x : α} {r : ℝ≥0∞} (hx : x ∈ s)
    (hr : hausdorffESemidist s t < r) : ∃ y ∈ t, edist x y < r :=
  infEDist_lt_iff.mp ((infEDist_le_hausdorffESemidist hx).trans_lt hr)

/-- The directed Hausdorff semidistance is bounded above by the symmetric Hausdorff edistance. -/
lemma hausdorffESemidist_le_hausdorffEDist (s t : Set α) :
    hausdorffESemidist s t ≤ hausdorffEDist s t := by
  rw [hausdorffEDist_def, hausdorffESemidist_eq_biSup]
  exact le_sup_left

/-- The symmetric Hausdorff edistance is the maximum of the two directed Hausdorff semidistances. -/
lemma hausdorffEDist_eq_max_hausdorffESemidist (s t : Set α) :
    hausdorffEDist s t = max (hausdorffESemidist s t) (hausdorffESemidist t s) := by
  rw [hausdorffEDist_def]
  rfl

/-- `Metric.hausdorffESemidist` is covariant (monotone) in its first argument. -/
lemma hausdorffESemidist_mono_left {s₁ s₂ t : Set α} (h : s₁ ⊆ s₂) :
    hausdorffESemidist s₁ t ≤ hausdorffESemidist s₂ t :=
  hausdorffESemidist_le_iff.mpr fun _ hx ↦ infEDist_le_hausdorffESemidist (h hx)

/-- `Metric.hausdorffESemidist` is contravariant (antitone) in its second argument. -/
lemma hausdorffESemidist_anti_right {s t₁ t₂ : Set α} (h : t₁ ⊆ t₂) :
    hausdorffESemidist s t₂ ≤ hausdorffESemidist s t₁ :=
  hausdorffESemidist_le_iff.mpr fun _ hx ↦
    (infEDist_anti h).trans (infEDist_le_hausdorffESemidist hx)

/-- Pointwise triangle inequality bounding `infEDist x t` by
`infEDist x s + hausdorffESemidist s t`. -/
lemma infEDist_le_infEDist_add_hausdorffESemidist (x : α) (s t : Set α) :
    infEDist x t ≤ infEDist x s + hausdorffESemidist s t :=
  ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ by
    have hε2 : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa [pos_iff_ne_zero] using hε
    have hxs : infEDist x s < infEDist x s + ε / 2 :=
      ENNReal.lt_add_right (ENNReal.add_lt_top.mp hfin).1.ne hε2
    obtain ⟨y, hys, hdxy⟩ := infEDist_lt_iff.mp hxs
    have hst : hausdorffESemidist s t < hausdorffESemidist s t + ε / 2 :=
      ENNReal.lt_add_right (ENNReal.add_lt_top.mp hfin).2.ne hε2
    obtain ⟨z, hzt, hdyz⟩ := exists_edist_lt_of_hausdorffESemidist_lt hys hst
    calc
      infEDist x t ≤ edist x z := infEDist_le_edist_of_mem hzt
      _ ≤ edist x y + edist y z := edist_triangle x y z
      _ ≤ infEDist x s + ε / 2 + (hausdorffESemidist s t + ε / 2) := add_le_add hdxy.le hdyz.le
      _ = infEDist x s + hausdorffESemidist s t + ε := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- Directed triangle inequality for `Metric.hausdorffESemidist`. -/
lemma hausdorffESemidist_triangle (s t u : Set α) :
    hausdorffESemidist s u ≤ hausdorffESemidist s t + hausdorffESemidist t u :=
  hausdorffESemidist_le_iff.mpr fun x hx ↦
    (infEDist_le_infEDist_add_hausdorffESemidist x t u).trans
      (add_le_add (infEDist_le_hausdorffESemidist hx) le_rfl)

/-- `Metric.hausdorffESemidist` vanishes if and only if `s` is contained in the closure of `t`. -/
lemma hausdorffESemidist_eq_zero_iff_subset_closure {s t : Set α} :
    hausdorffESemidist s t = 0 ↔ s ⊆ closure t := by
  simp [hausdorffESemidist, ← subset_def, ← mem_closure_iff_infEDist_zero]

/-- When `t` is closed, `hausdorffESemidist s t = 0` if and only if `s ⊆ t`. -/
lemma _root_.IsClosed.hausdorffESemidist_eq_zero_iff {s t : Set α} (ht : IsClosed t) :
    hausdorffESemidist s t = 0 ↔ s ⊆ t := by
  rw [hausdorffESemidist_eq_zero_iff_subset_closure, ht.closure_eq]

/-- Replacing the second argument by its closure preserves `Metric.hausdorffESemidist`. -/
@[simp, grind =]
lemma hausdorffESemidist_closure_right (s t : Set α) :
    hausdorffESemidist s (closure t) = hausdorffESemidist s t := by
  simp only [hausdorffESemidist, infEDist_closure]

/-- Replacing the first argument by its closure preserves `Metric.hausdorffESemidist`. -/
@[simp, grind =]
lemma hausdorffESemidist_closure_left (s t : Set α) :
    hausdorffESemidist (closure s) t = hausdorffESemidist s t := by
  refine le_antisymm ?_ (hausdorffESemidist_mono_left subset_closure)
  have hcl : hausdorffESemidist (closure s) s = 0 :=
    hausdorffESemidist_eq_zero_iff_subset_closure.mpr Subset.rfl
  simpa [hcl] using hausdorffESemidist_triangle (closure s) s t

/-- Taking closures in both arguments preserves `Metric.hausdorffESemidist`. -/
lemma hausdorffESemidist_closure (s t : Set α) :
    hausdorffESemidist (closure s) (closure t) = hausdorffESemidist s t := by
  simp

/-- The extended Hausdorff semidistance from a singleton `{x}` to `t` is `infEDist x t`. -/
@[simp, grind =]
lemma hausdorffESemidist_singleton_left (x : α) (t : Set α) :
    hausdorffESemidist {x} t = infEDist x t := by
  simp [hausdorffESemidist]

/-- The extended Hausdorff semidistance between singletons `{x}` and `{y}` is `edist x y`. -/
lemma hausdorffESemidist_singleton (x y : α) :
    hausdorffESemidist {x} {y} = edist x y := by
  simp

/-- Binary union in the first argument turns into `max` under `Metric.hausdorffESemidist`. -/
@[simp, grind =]
lemma hausdorffESemidist_union_left (s₁ s₂ t : Set α) :
    hausdorffESemidist (s₁ ∪ s₂) t = max (hausdorffESemidist s₁ t) (hausdorffESemidist s₂ t) := by
  simp only [hausdorffESemidist, iSup_union]

/-- Indexed union in the first argument turns into `iSup` under `Metric.hausdorffESemidist`. -/
lemma hausdorffESemidist_iUnion_left {ι : Sort*} (s : ι → Set α) (t : Set α) :
    hausdorffESemidist (⋃ i, s i) t = ⨆ i, hausdorffESemidist (s i) t := by
  simp only [hausdorffESemidist, iSup_iUnion]

/-- Subadditivity of `Metric.hausdorffESemidist` over indexed unions in both arguments. -/
lemma hausdorffESemidist_iUnion_le {ι : Sort*} (s t : ι → Set α) :
    hausdorffESemidist (⋃ i, s i) (⋃ i, t i) ≤ ⨆ i, hausdorffESemidist (s i) (t i) := by
  rw [hausdorffESemidist_iUnion_left]
  exact iSup_mono fun i ↦ hausdorffESemidist_anti_right (subset_iUnion t i)

/-- Subadditivity of `Metric.hausdorffESemidist` over binary unions in both arguments. -/
lemma hausdorffESemidist_union_le (s₁ s₂ t₁ t₂ : Set α) :
    hausdorffESemidist (s₁ ∪ s₂) (t₁ ∪ t₂) ≤
      max (hausdorffESemidist s₁ t₁) (hausdorffESemidist s₂ t₂) := by
  rw [hausdorffESemidist_union_left]
  exact max_le_max (hausdorffESemidist_anti_right subset_union_left)
    (hausdorffESemidist_anti_right subset_union_right)

/-- When `t` is nonempty, `hausdorffESemidist s t` is bounded by the extended diameter of `s ∪ t`.
-/
lemma hausdorffESemidist_le_ediam {s t : Set α} (ht : t.Nonempty) :
    hausdorffESemidist s t ≤ ediam (s ∪ t) := by
  rcases ht with ⟨y, hy⟩
  refine hausdorffESemidist_le_iff.mpr fun x hx ↦ (infEDist_le_edist_of_mem hy).trans ?_
  exact edist_le_ediam_of_mem (subset_union_left hx) (subset_union_right hy)

/-- `Metric.hausdorffESemidist` is invariant under isometries. -/
lemma hausdorffESemidist_image {Φ : α → β} (hΦ : Isometry Φ) (s t : Set α) :
    hausdorffESemidist (Φ '' s) (Φ '' t) = hausdorffESemidist s t := by
  simp only [hausdorffESemidist, iSup_image, infEDist_image hΦ]

/-- Extended Hölder distortion of `Metric.hausdorffESemidist` under a map satisfying an `edist`
`θ`-Hölder estimate between `s` and a nonempty target `t` for `θ > 0`. -/
theorem hausdorffESemidist_image_le_of_edist_le_mul_rpow {f : α → β} {s t : Set α}
    (ht : t.Nonempty) {C : ℝ≥0} {θ : ℝ} (hθ : 0 < θ)
    (hf : ∀ x ∈ s, ∀ y ∈ t, edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y ^ θ) :
    hausdorffESemidist (f '' s) (f '' t) ≤ (C : ℝ≥0∞) * hausdorffESemidist s t ^ θ := by
  have : Nonempty t := ht.to_subtype
  refine hausdorffESemidist_le_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  calc
    infEDist (f x) (f '' t) ≤ ⨅ y : t, edist (f x) (f y) :=
      le_iInf fun y ↦ infEDist_le_edist_of_mem ⟨y.1, y.2, rfl⟩
    _ ≤ ⨅ y : t, (C : ℝ≥0∞) * edist x y ^ θ :=
      iInf_mono fun y ↦ hf x hx y.1 y.2
    _ = (C : ℝ≥0∞) * ⨅ y : t, edist x y ^ θ :=
      (ENNReal.mul_iInf fun h _ ↦ absurd h ENNReal.coe_ne_top).symm
    _ = (C : ℝ≥0∞) * (⨅ y : t, edist x y) ^ θ := by
      rw [ENNReal.iInf_rpow_of_pos hθ]
    _ = (C : ℝ≥0∞) * infEDist x t ^ θ := by
      rw [infEDist, iInf_subtype']
    _ ≤ (C : ℝ≥0∞) * hausdorffESemidist s t ^ θ :=
      mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow (infEDist_le_hausdorffESemidist hx) hθ.le) zero_le

end PseudoEMetricSpace

/-! ### Real-valued Hausdorff semidistance in `ℝ` -/

section PseudoMetricSpace

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- The real-valued asymmetric Hausdorff semidistance (directed excess) from `s` to `t`, defined as
`(hausdorffESemidist s t).toReal`. When `hausdorffESemidist s t = ⊤` (for instance if `s` is
nonempty and `t = ∅`, or if `infDist · t` is unbounded on `s`), this takes the totalized value `0`;
use `IsBounded s` and `t.Nonempty` (or `hausdorffESemidist s t ≠ ⊤`) to guard round-trips. -/
noncomputable def hausdorffSemidist (s t : Set α) : ℝ :=
  (hausdorffESemidist s t).toReal

/-- Function-level definitional equality for `Metric.hausdorffSemidist`. -/
lemma hausdorffSemidist_def :
    hausdorffSemidist (α := α) = fun s t ↦ (hausdorffESemidist s t).toReal := by
  rfl

/-- Real projection of `Metric.hausdorffESemidist` as `Metric.hausdorffSemidist`. -/
lemma toReal_hausdorffESemidist (s t : Set α) :
    (hausdorffESemidist s t).toReal = hausdorffSemidist s t := by
  rfl

/-- `Metric.hausdorffSemidist` is always nonnegative. -/
lemma hausdorffSemidist_nonneg (s t : Set α) : 0 ≤ hausdorffSemidist s t :=
  ENNReal.toReal_nonneg

/-- The real Hausdorff semidistance from the empty set to any set vanishes. -/
@[simp, grind =]
lemma hausdorffSemidist_empty_left (t : Set α) : hausdorffSemidist ∅ t = 0 := by
  simp [hausdorffSemidist]

/-- The real Hausdorff semidistance to the empty set vanishes by totalization (`⊤.toReal = 0`). -/
@[simp, grind =]
lemma hausdorffSemidist_empty_right (s : Set α) : hausdorffSemidist s ∅ = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · simp [hausdorffSemidist, hausdorffESemidist_empty_right hs]

/-- The real Hausdorff semidistance from any set to itself vanishes. -/
@[simp, grind =]
lemma hausdorffSemidist_self (s : Set α) : hausdorffSemidist s s = 0 := by
  simp [hausdorffSemidist]

/-- Replacing the first argument by its closure preserves `Metric.hausdorffSemidist`. -/
@[simp, grind =]
lemma hausdorffSemidist_closure_left (s t : Set α) :
    hausdorffSemidist (closure s) t = hausdorffSemidist s t := by
  simp [hausdorffSemidist]

/-- Replacing the second argument by its closure preserves `Metric.hausdorffSemidist`. -/
@[simp, grind =]
lemma hausdorffSemidist_closure_right (s t : Set α) :
    hausdorffSemidist s (closure t) = hausdorffSemidist s t := by
  simp [hausdorffSemidist]

/-- Taking closures in both arguments preserves `Metric.hausdorffSemidist`. -/
lemma hausdorffSemidist_closure (s t : Set α) :
    hausdorffSemidist (closure s) (closure t) = hausdorffSemidist s t := by
  simp

/-- The real Hausdorff semidistance between singletons `{x}` and `{y}` is `dist x y`. -/
@[simp, grind =]
lemma hausdorffSemidist_singleton (x y : α) :
    hausdorffSemidist {x} {y} = dist x y := by
  rw [hausdorffSemidist, hausdorffESemidist_singleton, dist_edist]

/-- In a pseudometric space, `hausdorffESemidist s t` is finite whenever `s` is bounded and `t` is
nonempty. -/
lemma hausdorffESemidist_ne_top {s t : Set α} (hs : IsBounded s) (ht : t.Nonempty) :
    hausdorffESemidist s t ≠ ⊤ := by
  rcases ht with ⟨y, hy⟩
  rcases hs.subset_closedBall y with ⟨r, hr⟩
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := r))
    (hausdorffESemidist_le_iff.mpr fun x hx ↦ ?_)
  exact (infEDist_le_edist_of_mem hy).trans
    ((edist_dist x y).trans_le (ENNReal.ofReal_le_ofReal (hr hx)))

/-- Coercing `hausdorffSemidist s t` back to `ℝ≥0∞` recovers `hausdorffESemidist s t` whenever
`hausdorffESemidist s t ≠ ⊤`. -/
lemma ofReal_hausdorffSemidist_of_ne_top {s t : Set α} (h : hausdorffESemidist s t ≠ ⊤) :
    ENNReal.ofReal (hausdorffSemidist s t) = hausdorffESemidist s t :=
  ENNReal.ofReal_toReal h

/-- Coercing `hausdorffSemidist s t` back to `ℝ≥0∞` recovers `hausdorffESemidist s t` when `s` is
bounded and `t` is nonempty. -/
lemma ofReal_hausdorffSemidist {s t : Set α} (hs : IsBounded s) (ht : t.Nonempty) :
    ENNReal.ofReal (hausdorffSemidist s t) = hausdorffESemidist s t :=
  ofReal_hausdorffSemidist_of_ne_top (hausdorffESemidist_ne_top hs ht)

/-- When `hausdorffEDist s t ≠ ⊤`, the directed Hausdorff semidistance is at most the symmetric
Hausdorff distance. -/
lemma hausdorffSemidist_le_hausdorffDist {s t : Set α} (h : hausdorffEDist s t ≠ ⊤) :
    hausdorffSemidist s t ≤ hausdorffDist s t :=
  ENNReal.toReal_mono h (hausdorffESemidist_le_hausdorffEDist s t)

/-- When `hausdorffEDist s t ≠ ⊤`, `hausdorffDist s t` is the maximum of the two directed real
Hausdorff semidistances. -/
lemma hausdorffDist_eq_max_hausdorffSemidist {s t : Set α} (h : hausdorffEDist s t ≠ ⊤) :
    hausdorffDist s t = max (hausdorffSemidist s t) (hausdorffSemidist t s) := by
  have h₁ : hausdorffESemidist s t ≠ ⊤ :=
    ne_top_of_le_ne_top h (hausdorffESemidist_le_hausdorffEDist s t)
  have h₂ : hausdorffESemidist t s ≠ ⊤ := by
    rw [hausdorffEDist_comm] at h
    exact ne_top_of_le_ne_top h (hausdorffESemidist_le_hausdorffEDist t s)
  rw [hausdorffDist, hausdorffEDist_eq_max_hausdorffESemidist, ENNReal.toReal_max h₁ h₂]
  rfl

/-- For any bounded set `s` and `x ∈ s`, `infDist x t ≤ hausdorffSemidist s t` (including when
`t = ∅`, where both sides vanish). -/
lemma infDist_le_hausdorffSemidist {s t : Set α} (hs : IsBounded s) {x : α} (hx : x ∈ s) :
    infDist x t ≤ hausdorffSemidist s t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  · exact ENNReal.toReal_mono (hausdorffESemidist_ne_top hs ht)
      (infEDist_le_hausdorffESemidist hx)

/-- If `hausdorffESemidist s t < ENNReal.ofReal ε`, every point of `s` lies within real distance
`< ε` of some point of `t`. -/
lemma exists_dist_lt_of_hausdorffESemidist_lt {s t : Set α} {ε : ℝ}
    (h : hausdorffESemidist s t < ENNReal.ofReal ε) {x : α} (hx : x ∈ s) :
    ∃ y ∈ t, dist x y < ε := by
  have hε : 0 < ε := by
    by_contra! hle
    exact not_lt_of_ge zero_le (h.trans_le (ENNReal.ofReal_eq_zero.mpr hle).le)
  obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffESemidist_lt hx h
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hxy
  exact ⟨y, hy, hxy⟩

/-- If `s` is bounded, `t` is nonempty, and `hausdorffSemidist s t < r`, every point of `s` lies
within real distance `< r` of some point of `t`. -/
lemma exists_dist_lt_of_hausdorffSemidist_lt {s t : Set α} {r : ℝ} (hs : IsBounded s)
    (ht : t.Nonempty) {x : α} (hx : x ∈ s) (hr : hausdorffSemidist s t < r) :
    ∃ y ∈ t, dist x y < r := by
  have hr0 : 0 < r := (hausdorffSemidist_nonneg s t).trans_lt hr
  have hlt : hausdorffESemidist s t < ENNReal.ofReal r := by
    rw [← ofReal_hausdorffSemidist hs ht]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr
  exact exists_dist_lt_of_hausdorffESemidist_lt hlt hx

/-- Bounding `hausdorffSemidist s t` above by `r ≥ 0` from pointwise `infDist x t ≤ r` bounds (valid
without nonemptiness or boundedness assumptions). -/
lemma hausdorffSemidist_le_of_forall_le {s t : Set α} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ s, infDist x t ≤ r) : hausdorffSemidist s t ≤ r := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa using hr
  · refine ENNReal.toReal_le_of_le_ofReal hr (hausdorffESemidist_le_iff.mpr fun x hx ↦ ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top ht) hr).mpr (h x hx)

/-- Bounding `hausdorffSemidist s t` above by `r ≥ 0` by exhibiting a point of `t` within distance
`r` of every point of `s`. -/
lemma hausdorffSemidist_le_of_mem_dist {s t : Set α} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r) : hausdorffSemidist s t ≤ r :=
  hausdorffSemidist_le_of_forall_le hr fun x hx ↦ by
    rcases h x hx with ⟨y, hy, hxy⟩
    exact (infDist_le_dist_of_mem hy).trans hxy

/-- Real set-supremum representation `hausdorffSemidist s t = sSup ((infDist · t) '' s)` across all
sets `s, t` in a pseudometric space. -/
lemma hausdorffSemidist_eq_sSup_infDist (s t : Set α) :
    hausdorffSemidist s t = sSup ((infDist · t) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rcases t.eq_empty_or_nonempty with rfl | ht
  · have himg : (infDist · (∅ : Set α)) '' s = {0} := by
      ext r
      simp [hs]
    rw [hausdorffSemidist_empty_right, himg, csSup_singleton]
  by_cases hbdd : BddAbove ((infDist · t) '' s)
  · have hfin : hausdorffESemidist s t ≠ ⊤ := by
      rcases hbdd with ⟨M, hM⟩
      have hM0 : 0 ≤ M := infDist_nonneg.trans (hM ⟨hs.some, hs.some_mem, rfl⟩)
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
        (hausdorffESemidist_le_iff.mpr fun x hx ↦ ?_)
      exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top ht) hM0).mpr (hM ⟨x, hx, rfl⟩)
    refine le_antisymm ?_ ?_
    · exact hausdorffSemidist_le_of_forall_le
        (infDist_nonneg.trans (le_csSup hbdd ⟨hs.some, hs.some_mem, rfl⟩))
        fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
    · refine csSup_le (hs.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ENNReal.toReal_mono hfin (infEDist_le_hausdorffESemidist hx)
  · rw [Real.sSup_of_not_bddAbove hbdd]
    have htop : hausdorffESemidist s t = ⊤ := by
      by_contra hfin
      exact hbdd ⟨(hausdorffESemidist s t).toReal, by
        rintro _ ⟨x, hx, rfl⟩
        exact ENNReal.toReal_mono hfin (infEDist_le_hausdorffESemidist hx)⟩
    simp [hausdorffSemidist, htop]

/-- When `s` and `t` are bounded and `t` is nonempty, `hausdorffSemidist s t ≤ diam (s ∪ t)`. -/
lemma hausdorffSemidist_le_diam {s t : Set α} (hs : IsBounded s) (ht_ne : t.Nonempty)
    (ht_bdd : IsBounded t) : hausdorffSemidist s t ≤ diam (s ∪ t) := by
  rcases ht_ne with ⟨y, hy⟩
  exact hausdorffSemidist_le_of_mem_dist diam_nonneg fun x hx ↦
    ⟨y, hy, dist_le_diam_of_mem (hs.union ht_bdd) (subset_union_left hx) (subset_union_right hy)⟩

/-- Monotonicity of `Metric.hausdorffSemidist` in the first argument under a boundedness guard on
the larger set. -/
lemma hausdorffSemidist_mono_left {s₁ s₂ t : Set α} (h : s₁ ⊆ s₂) (hs₂ : IsBounded s₂) :
    hausdorffSemidist s₁ t ≤ hausdorffSemidist s₂ t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  · exact ENNReal.toReal_mono (hausdorffESemidist_ne_top hs₂ ht) (hausdorffESemidist_mono_left h)

/-- Antitonicity of `Metric.hausdorffSemidist` in the second argument when `s` is bounded and `t₁`
is nonempty. -/
lemma hausdorffSemidist_anti_right {s t₁ t₂ : Set α} (h : t₁ ⊆ t₂) (hs : IsBounded s)
    (ht₁ : t₁.Nonempty) : hausdorffSemidist s t₂ ≤ hausdorffSemidist s t₁ :=
  ENNReal.toReal_mono (hausdorffESemidist_ne_top hs ht₁) (hausdorffESemidist_anti_right h)

/-- Directed triangle inequality for `Metric.hausdorffSemidist` under boundedness of `s, t` and
nonemptiness of `t, u`. -/
lemma hausdorffSemidist_triangle {s t u : Set α} (hs : IsBounded s) (ht_bdd : IsBounded t)
    (ht_ne : t.Nonempty) (hu_ne : u.Nonempty) :
    hausdorffSemidist s u ≤ hausdorffSemidist s t + hausdorffSemidist t u :=
  ENNReal.toReal_le_add (hausdorffESemidist_triangle s t u)
    (hausdorffESemidist_ne_top hs ht_ne) (hausdorffESemidist_ne_top ht_bdd hu_ne)

/-- `Metric.hausdorffSemidist` is invariant under isometries. -/
lemma hausdorffSemidist_image {Φ : α → β} (hΦ : Isometry Φ) (s t : Set α) :
    hausdorffSemidist (Φ '' s) (Φ '' t) = hausdorffSemidist s t := by
  simp [hausdorffSemidist, hausdorffESemidist_image hΦ]

/-- When `s` is bounded and `t` is nonempty, `hausdorffSemidist s t = 0` if and only if
`s ⊆ closure t`. -/
lemma hausdorffSemidist_eq_zero_iff_subset_closure {s t : Set α} (hs : IsBounded s)
    (ht : t.Nonempty) : hausdorffSemidist s t = 0 ↔ s ⊆ closure t := by
  rw [← hausdorffESemidist_eq_zero_iff_subset_closure, ← ofReal_hausdorffSemidist hs ht,
    ENNReal.ofReal_eq_zero]
  exact (hausdorffSemidist_nonneg s t).ge_iff_eq'.symm

/-- If `s` is bounded, `t` is nonempty, and `hausdorffSemidist s t = 0`, then `s ⊆ closure t`. -/
lemma subset_closure_of_hausdorffSemidist_eq_zero {s t : Set α} (hs : IsBounded s)
    (ht : t.Nonempty) (h : hausdorffSemidist s t = 0) : s ⊆ closure t :=
  (hausdorffSemidist_eq_zero_iff_subset_closure hs ht).mp h

end PseudoMetricSpace

/-! ### Semigroup image subadditivity, Hölder distortion, and exponential transitivity -/

section HolderAndTransitivity

/-- Exact forward-image composition law `S (t + s) '' B = S t '' (S s '' B)` for a family of maps
satisfying the additive semigroup law for `t, s ≥ 0`. -/
lemma semigroup_image_add_eq {T α : Type*} [Add T] [Zero T] [LE T] {S : T → α → α}
    (hS : ∀ ⦃t s : T⦄, 0 ≤ t → 0 ≤ s → ∀ x : α, S (t + s) x = S t (S s x))
    (B : Set α) ⦃t s : T⦄ (ht : 0 ≤ t) (hs : 0 ≤ s) :
    S (t + s) '' B = S t '' (S s '' B) := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨S s x, ⟨x, hx, rfl⟩, (hS ht hs x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hS ht hs x⟩

/-- Forward-image subadditivity `S (t + s) '' B ⊆ S t '' (S s '' B)` for a family of maps
satisfying the additive semigroup law for `t, s ≥ 0`. -/
lemma semigroup_image_add_subset {T α : Type*} [Add T] [Zero T] [LE T] {S : T → α → α}
    (hS : ∀ ⦃t s : T⦄, 0 ≤ t → 0 ≤ s → ∀ x : α, S (t + s) x = S t (S s x))
    (B : Set α) ⦃t s : T⦄ (ht : 0 ≤ t) (hs : 0 ≤ s) :
    S (t + s) '' B ⊆ S t '' (S s '' B) :=
  (semigroup_image_add_eq hS B ht hs).subset

/-- Real-parameter bridge packaging a pairwise `dist` Hölder estimate with nonnegative constant `L`
and exponent `θ` into `HolderOnWith ⟨L, hL⟩ ⟨θ, hθ⟩ f s`. -/
theorem holderOnWith_of_dist_le_mul_rpow {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {s : Set α} {L θ : ℝ} (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y ^ θ) :
    HolderOnWith ⟨L, hL⟩ ⟨θ, hθ⟩ f s :=
  HolderOnWith.of_dist_le hf

/-- Continuity on `s` from a pairwise `dist` Hölder estimate with `L ≥ 0` and strictly positive
exponent `θ > 0`. -/
theorem continuousOn_of_dist_le_mul_rpow {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {s : Set α} {L θ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y ^ θ) :
    ContinuousOn f s :=
  (holderOnWith_of_dist_le_mul_rpow hL hθ.le hf).continuousOn hθ

/-- Distortion of `Metric.hausdorffESemidist` under a map satisfying
`dist (f x) (f y) ≤ L * dist x y ^ θ` for `x ∈ s` and `y ∈ t`, when `t` is nonempty, `L ≥ 0`, and
`θ > 0`. -/
theorem hausdorffESemidist_image_le_of_dist_le_mul_rpow {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β} {s t : Set α}
    (ht : t.Nonempty) {L θ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ)
    (hf : ∀ x ∈ s, ∀ y ∈ t, dist (f x) (f y) ≤ L * dist x y ^ θ) :
    hausdorffESemidist (f '' s) (f '' t) ≤ ENNReal.ofReal L * hausdorffESemidist s t ^ θ := by
  let L_nn : ℝ≥0 := ⟨L, hL⟩
  have hC : ENNReal.ofReal L = (L_nn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hL
  rw [hC]
  refine hausdorffESemidist_image_le_of_edist_le_mul_rpow ht hθ fun x hx y hy ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hθ.le, ← hC,
    ← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal (hf x hx y hy)

/-- Strict positivity of the balanced exponential transitivity rate `κ * α * ω₂ / (K + κ * α + ω₂)`
for `K ≥ 0` and `κ, α, ω₂ > 0`. -/
lemma holder_transitivity_rate_pos {K κ α ω₂ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hα : 0 < α)
    (hω₂ : 0 < ω₂) : 0 < κ * α * ω₂ / (K + κ * α + ω₂) :=
  div_pos (mul_pos (mul_pos hκ hα) hω₂)
    (add_pos_of_nonneg_of_pos (add_nonneg hK (mul_pos hκ hα).le) hω₂)

/-- **Balanced exponential attraction transitivity under local Hölder growth**: if `S` satisfies
forward-image subadditivity on `B`, `S_s(B) ⊆ U` for `s ≥ t₀` (`t₀ ≥ 0`), `M₁ ⊆ V`, `S` satisfies
an exponentially growing `κ`-Hölder estimate on `U × V` with growth rate `K ≥ 0`, `B` is
exponentially attracted to `M₁` at rate `α > 0`, and `M₁` is exponentially attracted to `M₂` at
rate `ω₂ > 0`, then for all `t ≥ ((K + κ * α + ω₂) / (K + ω₂)) * t₀`, `S_t(B)` is within
`(L₀ * C₁ ^ κ + C₂) * exp(-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)` of `M₂` in
`Metric.hausdorffESemidist`. -/
theorem hausdorffESemidist_exp_attraction_trans_of_holderOn {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {B M₁ M₂ U V : Set H} {L₀ K κ C₁ C₂ α ω₂ t₀ t : ℝ}
    (hS_sub : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → S (t + s) '' B ⊆ S t '' (S s '' B))
    (hL₀ : 0 ≤ L₀) (hK : 0 ≤ K) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : 0 < α) (hω₂ : 0 < ω₂) (ht₀ : 0 ≤ t₀)
    (h_hold : ∀ ⦃u : ℝ⦄, 0 ≤ u → ∀ x ∈ U, ∀ y ∈ V,
      dist (S u x) (S u y) ≤ L₀ * Real.exp (K * u) * dist x y ^ κ)
    (hB_U : ∀ s : ℝ, t₀ ≤ s → S s '' B ⊆ U) (hM₁_V : M₁ ⊆ V)
    (h_le₁ : ∀ ⦃u : ℝ⦄, 0 ≤ u →
      hausdorffESemidist (S u '' B) M₁ ≤ ENNReal.ofReal (C₁ * Real.exp (-α * u)))
    (h_le₂ : ∀ ⦃u : ℝ⦄, 0 ≤ u →
      hausdorffESemidist (S u '' M₁) M₂ ≤ ENNReal.ofReal (C₂ * Real.exp (-ω₂ * u)))
    (ht : (K + κ * α + ω₂) / (K + ω₂) * t₀ ≤ t) :
    hausdorffESemidist (S t '' B) M₂ ≤
      ENNReal.ofReal ((L₀ * C₁ ^ κ + C₂) * Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)) := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp
  have hM₁_ne : M₁.Nonempty := by
    by_contra hM₁
    rw [not_nonempty_iff_eq_empty] at hM₁
    subst hM₁
    have htop := h_le₁ (le_rfl : (0 : ℝ) ≤ 0)
    rw [hausdorffESemidist_empty_right (hB_ne.image (S 0))] at htop
    exact ENNReal.ofReal_ne_top (top_unique htop)
  have hKω : 0 < K + ω₂ := add_pos_of_nonneg_of_pos hK hω₂
  have hκα : 0 < κ * α := mul_pos hκ hα
  have hden : 0 < K + κ * α + ω₂ := by linarith
  have ht_nn : 0 ≤ t :=
    (mul_nonneg (div_nonneg hden.le hKω.le) ht₀).trans ht
  let a : ℝ := κ * α / (K + κ * α + ω₂) * t
  let b : ℝ := (K + ω₂) / (K + κ * α + ω₂) * t
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hκα.le hden.le) ht_nn
  have hb : 0 ≤ b := mul_nonneg (div_nonneg hKω.le hden.le) ht_nn
  have hab : a + b = t := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hb_t₀ : t₀ ≤ b := by
    have hmul := mul_le_mul_of_nonneg_left ht (div_nonneg hKω.le hden.le)
    have hcancel : (K + ω₂) / (K + κ * α + ω₂) * ((K + κ * α + ω₂) / (K + ω₂) * t₀) = t₀ := by
      field_simp [hden.ne', hKω.ne']
    rwa [hcancel] at hmul
  have hLa : 0 ≤ L₀ * Real.exp (K * a) := mul_nonneg hL₀ (Real.exp_pos _).le
  have hterm₁ :
      hausdorffESemidist (S a '' (S b '' B)) (S a '' M₁) ≤
        ENNReal.ofReal (L₀ * C₁ ^ κ * Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)) := by
    have himg := hausdorffESemidist_image_le_of_dist_le_mul_rpow hM₁_ne hLa hκ
      fun x hx y hy ↦ h_hold ha x (hB_U b hb_t₀ hx) y (hM₁_V hy)
    refine himg.trans ?_
    have hrpow : hausdorffESemidist (S b '' B) M₁ ^ κ ≤
        ENNReal.ofReal ((C₁ * Real.exp (-α * b)) ^ κ) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) hκ.le]
      exact ENNReal.rpow_le_rpow (h_le₁ hb) hκ.le
    refine (mul_le_mul_of_nonneg_left hrpow zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hLa]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow hC₁ (Real.exp_pos _).le, ← Real.exp_mul]
    have hexp₁ : K * a + -α * b * κ = -(κ * α * ω₂ / (K + κ * α + ω₂)) * t := by
      dsimp [a, b]
      field_simp [hden.ne']
      ring
    calc
      L₀ * Real.exp (K * a) * (C₁ ^ κ * Real.exp (-α * b * κ)) =
          L₀ * C₁ ^ κ * (Real.exp (K * a) * Real.exp (-α * b * κ)) := by ring
      _ = L₀ * C₁ ^ κ * Real.exp (K * a + -α * b * κ) := by rw [← Real.exp_add]
      _ = L₀ * C₁ ^ κ * Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t) := by rw [hexp₁]
  have hterm₂ :
      hausdorffESemidist (S a '' M₁) M₂ ≤
        ENNReal.ofReal (C₂ * Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)) := by
    have hexp₂ : -ω₂ * a = -(κ * α * ω₂ / (K + κ * α + ω₂)) * t := by
      dsimp [a]
      ring
    simpa [hexp₂] using h_le₂ ha
  calc
    hausdorffESemidist (S t '' B) M₂ = hausdorffESemidist (S (a + b) '' B) M₂ := by rw [hab]
    _ ≤ hausdorffESemidist (S a '' (S b '' B)) M₂ :=
      hausdorffESemidist_mono_left (hS_sub ha hb)
    _ ≤ hausdorffESemidist (S a '' (S b '' B)) (S a '' M₁) +
          hausdorffESemidist (S a '' M₁) M₂ :=
      hausdorffESemidist_triangle _ _ _
    _ ≤ ENNReal.ofReal (L₀ * C₁ ^ κ * Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)) +
          ENNReal.ofReal (C₂ * Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)) :=
      add_le_add hterm₁ hterm₂
    _ = ENNReal.ofReal ((L₀ * C₁ ^ κ + C₂) *
          Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)) := by
      rw [← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg hL₀ (Real.rpow_nonneg hC₁ κ)) (Real.exp_pos _).le)
        (mul_nonneg hC₂ (Real.exp_pos _).le), add_mul]

/-- Immediate-entry (`t₀ = 0`) specialization of
`Metric.hausdorffESemidist_exp_attraction_trans_of_holderOn` valid for all `t ≥ 0`. -/
theorem hausdorffESemidist_exp_attraction_trans_of_holderOn_zero {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {B M₁ M₂ U V : Set H} {L₀ K κ C₁ C₂ α ω₂ t : ℝ}
    (hS_sub : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → S (t + s) '' B ⊆ S t '' (S s '' B))
    (hL₀ : 0 ≤ L₀) (hK : 0 ≤ K) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : 0 < α) (hω₂ : 0 < ω₂)
    (h_hold : ∀ ⦃u : ℝ⦄, 0 ≤ u → ∀ x ∈ U, ∀ y ∈ V,
      dist (S u x) (S u y) ≤ L₀ * Real.exp (K * u) * dist x y ^ κ)
    (hB_U : ∀ s : ℝ, 0 ≤ s → S s '' B ⊆ U) (hM₁_V : M₁ ⊆ V)
    (h_le₁ : ∀ ⦃u : ℝ⦄, 0 ≤ u →
      hausdorffESemidist (S u '' B) M₁ ≤ ENNReal.ofReal (C₁ * Real.exp (-α * u)))
    (h_le₂ : ∀ ⦃u : ℝ⦄, 0 ≤ u →
      hausdorffESemidist (S u '' M₁) M₂ ≤ ENNReal.ofReal (C₂ * Real.exp (-ω₂ * u)))
    (ht : 0 ≤ t) :
    hausdorffESemidist (S t '' B) M₂ ≤
      ENNReal.ofReal ((L₀ * C₁ ^ κ + C₂) * Real.exp (-(κ * α * ω₂ / (K + κ * α + ω₂)) * t)) :=
  hausdorffESemidist_exp_attraction_trans_of_holderOn hS_sub hL₀ hK hκ hC₁ hC₂ hα hω₂ le_rfl
    h_hold hB_U hM₁_V h_le₁ h_le₂ (by simpa using ht)

end HolderAndTransitivity

/-! ### Asymmetry and non-tautology witnesses -/

section AsymmetryWitnesses

/-- On every nontrivial metric space `α`, `Metric.hausdorffSemidist` is genuinely asymmetric:
there exist nonempty bounded sets `s, t ⊆ α` with `hausdorffSemidist t s = 0` and
`0 < hausdorffSemidist s t` (in particular `hausdorffSemidist s t ≠ hausdorffSemidist t s`). -/
theorem exists_hausdorffSemidist_ne_comm (α : Type*) [MetricSpace α] [Nontrivial α] :
    ∃ s t : Set α, s.Nonempty ∧ t.Nonempty ∧ IsBounded s ∧ IsBounded t ∧
      hausdorffSemidist t s = 0 ∧ 0 < hausdorffSemidist s t ∧
      hausdorffSemidist s t ≠ hausdorffSemidist t s := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hs_ne : ({x, y} : Set α).Nonempty := insert_nonempty x {y}
  have hs_bdd : IsBounded ({x, y} : Set α) := (isBounded_singleton (x := y)).insert x
  have h0 : hausdorffSemidist ({x} : Set α) {x, y} = 0 :=
    (hausdorffSemidist_eq_zero_iff_subset_closure isBounded_singleton hs_ne).mpr
      ((singleton_subset_iff.mpr (mem_insert x {y})).trans subset_closure)
  have hpos : 0 < hausdorffSemidist ({x, y} : Set α) {x} := by
    have hle : dist y x ≤ hausdorffSemidist ({x, y} : Set α) {x} := by
      simpa using infDist_le_hausdorffSemidist hs_bdd
        (t := {x}) (mem_insert_of_mem x (mem_singleton y))
    exact (dist_pos.mpr hxy.symm).trans_le hle
  exact ⟨{x, y}, {x}, hs_ne, singleton_nonempty x, hs_bdd, isBounded_singleton, h0, hpos,
    fun heq ↦ hpos.ne' (heq.trans h0)⟩

/-- On `ℝ`, the extended Hausdorff semidistance from `[0, 1]` to `{0}` equals `1`. -/
theorem hausdorffESemidist_Icc_zero_one_singleton_zero :
    hausdorffESemidist (Set.Icc (0 : ℝ) 1) {0} = 1 := by
  refine le_antisymm (hausdorffESemidist_le_iff.mpr fun x hx ↦ ?_) ?_
  · rw [infEDist_singleton, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx.1,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx.2
  · have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    simpa [edist_dist] using infEDist_le_hausdorffESemidist (t := ({0} : Set ℝ)) hmem

/-- On `ℝ`, the real Hausdorff semidistance from `[0, 1]` to `{0}` equals `1`. -/
theorem hausdorffSemidist_Icc_zero_one_singleton_zero :
    hausdorffSemidist (Set.Icc (0 : ℝ) 1) {0} = 1 := by
  simp [hausdorffSemidist, hausdorffESemidist_Icc_zero_one_singleton_zero]

/-- On `ℝ`, the extended Hausdorff semidistance from `{0}` to `[0, 1]` vanishes. -/
theorem hausdorffESemidist_singleton_zero_Icc_zero_one :
    hausdorffESemidist ({0} : Set ℝ) (Set.Icc 0 1) = 0 :=
  hausdorffESemidist_eq_zero_iff_subset_closure.mpr
    ((singleton_subset_iff.mpr (left_mem_Icc.mpr zero_le_one)).trans subset_closure)

/-- On `ℝ`, the real Hausdorff semidistance from `{0}` to `[0, 1]` vanishes. -/
theorem hausdorffSemidist_singleton_zero_Icc_zero_one :
    hausdorffSemidist ({0} : Set ℝ) (Set.Icc 0 1) = 0 := by
  rw [hausdorffSemidist, hausdorffESemidist_singleton_zero_Icc_zero_one, ENNReal.toReal_zero]

/-- Concrete asymmetry witness on `ℝ`:
`hausdorffSemidist [0, 1] {0} = 1 ≠ 0 = hausdorffSemidist {0} [0, 1]`. -/
theorem hausdorffSemidist_Icc_zero_one_ne_comm :
    hausdorffSemidist (Set.Icc (0 : ℝ) 1) {0} ≠ hausdorffSemidist ({0} : Set ℝ) (Set.Icc 0 1) := by
  rw [hausdorffSemidist_Icc_zero_one_singleton_zero, hausdorffSemidist_singleton_zero_Icc_zero_one]
  exact one_ne_zero

end AsymmetryWitnesses

end Metric
