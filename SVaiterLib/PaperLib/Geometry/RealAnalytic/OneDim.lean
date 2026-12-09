/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Geometry/RealAnalytic/OneDim.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Geometry/RealAnalytic/OneDim.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import TauCeti.Geometry.RealAnalytic.Semianalytic.Real

import Mathlib.Topology.Instances.Irrational

/-!
# One-Dimensional Semianalytic Geometry on the Real Line

Near any point $x \in \mathbb{R}$, a subset $s \subseteq \mathbb{R}$ is semianalytic at $x$ if and
only if its germ at $x$ agrees with $\{y \in \mathbb{R} \mid \mathrm{sgn}(y - x) \in C\}$ for some
subset $C \subseteq \{-1, 0, 1\}$ (`TauCeti.semianalyticAt_real_iff`). This module exploits that
three-cell local sign decomposition to establish topological closure, interior, frontier,
discrete-set, and connected-component structure theorems for semianalytic subsets of $\mathbb{R}$:

- **Sign-set closure and interior operators** (`TauCeti.closureSignSet`,
  `TauCeti.interiorSignSet`): combinatorial closure $C^{\mathrm{cl}}$ and interior
  $C^{\mathrm{int}} = ((C^c)^{\mathrm{cl}})^c$ on `Set SignType`, with De Morgan duality,
  idempotence, binary union/intersection distribution, and sign-membership characterizations.
- **Closure, interior, and frontier stability on $\mathbb{R}$**
  (`TauCeti.closure_setOf_sign_sub_mem`, `TauCeti.interior_setOf_sign_sub_mem`,
  `TauCeti.eventuallyEq_closure_setOf_sign`, `TauCeti.eventuallyEq_interior_setOf_sign`,
  `TauCeti.SemianalyticAt.closure_real`, `TauCeti.SemianalyticAt.interior_real`,
  `TauCeti.SemianalyticAt.frontier_real`, `TauCeti.IsSemianalytic.closure_real`,
  `TauCeti.IsSemianalytic.interior_real`, `TauCeti.IsSemianalytic.frontier_real`): local sign
  evolution of $\overline{s}$ and $\mathrm{int}(s)$ and preservation of local and global
  semianalyticity on $\mathbb{R}$ under closure, interior, and frontier.
- **Empty-interior, discrete-closed, nowhere-dense, and bounded-finite characterizations**
  (`IsClosed.isSemianalytic_of_isDiscrete_real`,
  `TauCeti.IsSemianalytic.isClosed_of_interior_eq_empty_real`,
  `TauCeti.IsSemianalytic.isDiscrete_of_interior_eq_empty_real`,
  `TauCeti.isSemianalytic_and_interior_eq_empty_iff`,
  `TauCeti.IsSemianalytic.isNowhereDense_real_iff`,
  `Bornology.IsBounded.finite_iff_interior_eq_empty_of_isSemianalytic`,
  `TauCeti.not_semianalyticAt_ratCast_range`, `TauCeti.not_isSemianalytic_ratCast_range`).
- **Order-connected sets and local finiteness of connected components on $\mathbb{R}$**
  (`Set.OrdConnected.isSemianalytic`, `IsPreconnected.isSemianalytic_real`,
  `TauCeti.isSemianalytic_connectedComponentIn_real`,
  `TauCeti.SemianalyticAt.exists_Ioo_ncard_connectedComponentIn_le_three`,
  `TauCeti.IsSemianalytic.locallyFinite_connectedComponentIn_real`,
  `TauCeti.IsSemianalytic.finite_image_connectedComponentIn_inter`,
  `Bornology.IsBounded.finite_image_connectedComponentIn_of_isSemianalytic`), together with the
  unbounded integer-lattice sharpness witness (`TauCeti.isSemianalytic_intCast_range`,
  `TauCeti.infinite_connectedComponentIn_intCast_range`).

## Main declarations

- `TauCeti.closureSignSet`, `TauCeti.interiorSignSet`: closure and interior operators on subsets of
  `SignType`.
- `TauCeti.eventuallyEq_closure_setOf_sign`, `TauCeti.eventuallyEq_interior_setOf_sign`: local germ
  formulas for `closure s` and `interior s` from a sign-cell presentation at $x \in \mathbb{R}$.
- `TauCeti.SemianalyticAt.closure_real`, `TauCeti.SemianalyticAt.interior_real`,
  `TauCeti.SemianalyticAt.frontier_real`, `TauCeti.IsSemianalytic.closure_real`,
  `TauCeti.IsSemianalytic.interior_real`, `TauCeti.IsSemianalytic.frontier_real`: stability of
  semianalyticity on $\mathbb{R}$ under closure, interior, and frontier.
- `TauCeti.isSemianalytic_and_interior_eq_empty_iff`: $s \subseteq \mathbb{R}$ is semianalytic with
  empty interior if and only if $s$ is closed and discrete.
- `TauCeti.IsSemianalytic.isNowhereDense_real_iff`,
  `Bornology.IsBounded.finite_iff_interior_eq_empty_of_isSemianalytic`,
  `TauCeti.not_isSemianalytic_ratCast_range`: nowhere-density, bounded finiteness, and failure of
  semianalyticity for $\mathbb{Q} \subseteq \mathbb{R}$.
- `Set.OrdConnected.isSemianalytic`, `IsPreconnected.isSemianalytic_real`,
  `TauCeti.isSemianalytic_connectedComponentIn_real`: global semianalyticity of order-connected
  sets, preconnected sets, and connected components on $\mathbb{R}$.
- `TauCeti.SemianalyticAt.exists_Ioo_ncard_connectedComponentIn_le_three`,
  `TauCeti.IsSemianalytic.locallyFinite_connectedComponentIn_real`,
  `TauCeti.IsSemianalytic.finite_image_connectedComponentIn_inter`,
  `Bornology.IsBounded.finite_image_connectedComponentIn_of_isSemianalytic`: local three-component
  bound, local finiteness, compact-intersection finiteness, and bounded finiteness of connected
  components on $\mathbb{R}$.
-/

public section

open Filter Set Topology

namespace TauCeti

/-! ### Closure and Interior Operators on Sign Sets -/

/-- The sign-closure operator $C^{\mathrm{cl}}$ on subsets of `SignType`:
adjoins `0` whenever `C` is nonempty, and maps `∅` to `∅`. -/
def closureSignSet (C : Set SignType) : Set SignType :=
  {ε | ε ∈ C ∨ (C.Nonempty ∧ ε = 0)}

/-- Definitional equality for `TauCeti.closureSignSet`. -/
lemma closureSignSet_def (C : Set SignType) :
    closureSignSet C = {ε | ε ∈ C ∨ (C.Nonempty ∧ ε = 0)} := by rfl

/-- Unfolding membership characterization for `TauCeti.closureSignSet`. -/
@[grind =]
lemma mem_closureSignSet {C : Set SignType} {ε : SignType} :
    ε ∈ closureSignSet C ↔ ε ∈ C ∨ (C.Nonempty ∧ ε = 0) := by rfl

/-- The sign closure of the empty sign set is empty. -/
@[simp]
lemma closureSignSet_empty : closureSignSet ∅ = ∅ := by ext ε; simp [mem_closureSignSet]

/-- The sign closure of a nonempty sign set $C$ is $C \cup \{0\}$. -/
lemma closureSignSet_of_nonempty {C : Set SignType} (hC : C.Nonempty) :
    closureSignSet C = C ∪ {0} := by ext ε; simp [mem_closureSignSet, hC, or_comm]

/-- Insert-zero form of `TauCeti.closureSignSet_of_nonempty`. -/
lemma closureSignSet_eq_insert_zero_of_nonempty {C : Set SignType} (hC : C.Nonempty) :
    closureSignSet C = insert 0 C := by
  rw [closureSignSet_of_nonempty hC, union_singleton]

/-- Piecewise `ite` presentation of `TauCeti.closureSignSet`. -/
lemma closureSignSet_eq_ite (C : Set SignType) [Decidable C.Nonempty] :
    closureSignSet C = if C.Nonempty then C ∪ {0} else ∅ := by
  split_ifs with hC
  · exact closureSignSet_of_nonempty hC
  · rw [not_nonempty_iff_eq_empty.1 hC, closureSignSet_empty]

/-- The sign closure of the full sign set is the full sign set. -/
@[simp]
lemma closureSignSet_univ : closureSignSet univ = univ := by ext ε; simp [mem_closureSignSet]

/-- The sign closure of `{0}` is `{0}`. -/
@[simp]
lemma closureSignSet_singleton_zero : closureSignSet {0} = {0} := by
  ext ε; simp [mem_closureSignSet]

/-- Every sign set is contained in its sign closure. -/
lemma subset_closureSignSet (C : Set SignType) : C ⊆ closureSignSet C :=
  fun _ h ↦ Or.inl h

/-- Monotonicity of `TauCeti.closureSignSet` with respect to inclusion. -/
@[gcongr]
lemma closureSignSet_mono {C₁ C₂ : Set SignType} (h : C₁ ⊆ C₂) :
    closureSignSet C₁ ⊆ closureSignSet C₂ := by
  intro ε hε
  rcases mem_closureSignSet.1 hε with hεC | ⟨hne, rfl⟩
  · exact Or.inl (h hεC)
  · exact Or.inr ⟨hne.mono h, rfl⟩

/-- Membership of `-1` in `closureSignSet C` agrees with membership in `C`. -/
@[simp, grind =]
lemma neg_one_mem_closureSignSet {C : Set SignType} :
    (-1 : SignType) ∈ closureSignSet C ↔ (-1 : SignType) ∈ C := by simp [mem_closureSignSet]

/-- Membership of `1` in `closureSignSet C` agrees with membership in `C`. -/
@[simp, grind =]
lemma one_mem_closureSignSet {C : Set SignType} :
    (1 : SignType) ∈ closureSignSet C ↔ (1 : SignType) ∈ C := by simp [mem_closureSignSet]

/-- Zero lies in `closureSignSet C` if and only if `C` is nonempty. -/
@[simp, grind =]
lemma zero_mem_closureSignSet {C : Set SignType} :
    (0 : SignType) ∈ closureSignSet C ↔ C.Nonempty := by
  simp only [mem_closureSignSet, and_true, or_iff_right_iff_imp]
  exact fun h ↦ ⟨0, h⟩

/-- `closureSignSet C` is nonempty if and only if `C` is nonempty. -/
@[simp]
lemma closureSignSet_nonempty_iff {C : Set SignType} :
    (closureSignSet C).Nonempty ↔ C.Nonempty := by
  refine ⟨?_, fun h ↦ h.mono (subset_closureSignSet C)⟩
  rintro ⟨ε, hε⟩
  rcases mem_closureSignSet.1 hε with hεC | ⟨hne, _⟩
  · exact ⟨ε, hεC⟩
  · exact hne

/-- `closureSignSet C` is empty if and only if `C` is empty. -/
@[simp]
lemma closureSignSet_eq_empty_iff {C : Set SignType} :
    closureSignSet C = ∅ ↔ C = ∅ := by
  rw [← not_nonempty_iff_eq_empty, closureSignSet_nonempty_iff, not_nonempty_iff_eq_empty]

/-- Idempotence of `TauCeti.closureSignSet`. -/
@[simp]
lemma closureSignSet_idem (C : Set SignType) :
    closureSignSet (closureSignSet C) = closureSignSet C := by
  ext ε
  rcases ε with _ | _ | _
  · rw [SignType.zero_eq_zero, zero_mem_closureSignSet, closureSignSet_nonempty_iff,
      zero_mem_closureSignSet]
  · simp [SignType.neg_eq_neg_one]
  · simp [SignType.pos_eq_one]

/-- `TauCeti.closureSignSet` distributes over binary unions. -/
lemma closureSignSet_union (C₁ C₂ : Set SignType) :
    closureSignSet (C₁ ∪ C₂) = closureSignSet C₁ ∪ closureSignSet C₂ := by
  ext ε
  rcases ε with _ | _ | _
  · rw [SignType.zero_eq_zero, zero_mem_closureSignSet, mem_union, zero_mem_closureSignSet,
      zero_mem_closureSignSet, union_nonempty]
  · simp [SignType.neg_eq_neg_one]
  · simp [SignType.pos_eq_one]

/-- The sign-interior operator $C^{\mathrm{int}} = ((C^c)^{\mathrm{cl}})^c$ on subsets of
`SignType`. -/
def interiorSignSet (C : Set SignType) : Set SignType :=
  (closureSignSet Cᶜ)ᶜ

/-- Definitional equality for `TauCeti.interiorSignSet`. -/
lemma interiorSignSet_def (C : Set SignType) :
    interiorSignSet C = (closureSignSet Cᶜ)ᶜ := by rfl

/-- De Morgan complement duality between `closureSignSet` and `interiorSignSet`. -/
@[simp]
lemma compl_closureSignSet (C : Set SignType) : (closureSignSet C)ᶜ = interiorSignSet Cᶜ := by
  rw [interiorSignSet_def, compl_compl]

/-- De Morgan complement duality between `interiorSignSet` and `closureSignSet`. -/
@[simp]
lemma compl_interiorSignSet (C : Set SignType) : (interiorSignSet C)ᶜ = closureSignSet Cᶜ := by
  rw [interiorSignSet_def, compl_compl]

/-- The sign interior of the empty sign set is empty. -/
@[simp]
lemma interiorSignSet_empty : interiorSignSet ∅ = ∅ := by
  rw [interiorSignSet_def, compl_empty, closureSignSet_univ, compl_univ]

/-- The sign interior of the full sign set is the full sign set. -/
@[simp]
lemma interiorSignSet_univ : interiorSignSet univ = univ := by
  rw [interiorSignSet_def, compl_univ, closureSignSet_empty, compl_empty]

/-- The sign interior of a sign set is contained in the sign set. -/
lemma interiorSignSet_subset (C : Set SignType) : interiorSignSet C ⊆ C := by
  rw [interiorSignSet_def, compl_subset_comm]
  exact subset_closureSignSet Cᶜ

/-- Monotonicity of `TauCeti.interiorSignSet` with respect to inclusion. -/
@[gcongr]
lemma interiorSignSet_mono {C₁ C₂ : Set SignType} (h : C₁ ⊆ C₂) :
    interiorSignSet C₁ ⊆ interiorSignSet C₂ := by
  rw [interiorSignSet_def, interiorSignSet_def, compl_subset_compl]
  exact closureSignSet_mono (compl_subset_compl.2 h)

/-- Idempotence of `TauCeti.interiorSignSet`. -/
@[simp]
lemma interiorSignSet_idem (C : Set SignType) :
    interiorSignSet (interiorSignSet C) = interiorSignSet C := by
  rw [interiorSignSet_def, compl_interiorSignSet, closureSignSet_idem, ← interiorSignSet_def]

/-- `TauCeti.interiorSignSet` distributes over binary intersections. -/
lemma interiorSignSet_inter (C₁ C₂ : Set SignType) :
    interiorSignSet (C₁ ∩ C₂) = interiorSignSet C₁ ∩ interiorSignSet C₂ := by
  rw [interiorSignSet_def, compl_inter, closureSignSet_union, compl_union,
    ← interiorSignSet_def, ← interiorSignSet_def]

/-- Membership of `-1` in `interiorSignSet C` agrees with membership in `C`. -/
@[simp, grind =]
lemma neg_one_mem_interiorSignSet {C : Set SignType} :
    (-1 : SignType) ∈ interiorSignSet C ↔ (-1 : SignType) ∈ C := by
  rw [interiorSignSet_def, mem_compl_iff, neg_one_mem_closureSignSet, mem_compl_iff, not_not]

/-- Membership of `1` in `interiorSignSet C` agrees with membership in `C`. -/
@[simp, grind =]
lemma one_mem_interiorSignSet {C : Set SignType} :
    (1 : SignType) ∈ interiorSignSet C ↔ (1 : SignType) ∈ C := by
  rw [interiorSignSet_def, mem_compl_iff, one_mem_closureSignSet, mem_compl_iff, not_not]

/-- Zero lies in `interiorSignSet C` if and only if `C = univ`. -/
@[simp, grind =]
lemma zero_mem_interiorSignSet {C : Set SignType} :
    (0 : SignType) ∈ interiorSignSet C ↔ C = univ := by
  rw [interiorSignSet_def, mem_compl_iff, zero_mem_closureSignSet, nonempty_compl, not_ne_iff]

/-- General membership characterization for `TauCeti.interiorSignSet`. -/
@[grind =]
lemma mem_interiorSignSet {C : Set SignType} {ε : SignType} :
    ε ∈ interiorSignSet C ↔ ε ∈ C ∧ (ε = 0 → C = univ) := by
  rcases ε with _ | _ | _
  · simp only [SignType.zero_eq_zero, zero_mem_interiorSignSet, forall_const]
    exact ⟨fun h ↦ ⟨h ▸ mem_univ 0, h⟩, fun h ↦ h.2⟩
  · simp [SignType.neg_eq_neg_one]
  · simp [SignType.pos_eq_one]

/-- For a proper sign subset $C \ne \Sigma$, `interiorSignSet C` removes `0` from `C`. -/
lemma interiorSignSet_of_ne_univ {C : Set SignType} (hC : C ≠ univ) :
    interiorSignSet C = C \ {0} := by
  ext ε
  rcases ε with _ | _ | _
  · simp [SignType.zero_eq_zero, hC]
  · simp [SignType.neg_eq_neg_one]
  · simp [SignType.pos_eq_one]

/-- Piecewise `ite` presentation of `TauCeti.interiorSignSet`. -/
lemma interiorSignSet_eq_ite (C : Set SignType) [Decidable (C = univ)] :
    interiorSignSet C = if C = univ then univ else C \ {0} := by
  split_ifs with hC
  · rw [hC, interiorSignSet_univ]
  · exact interiorSignSet_of_ne_univ hC

/-- `interiorSignSet C` equals `univ` if and only if `C = univ`. -/
@[simp]
lemma interiorSignSet_eq_univ_iff {C : Set SignType} :
    interiorSignSet C = univ ↔ C = univ := by
  refine ⟨fun h ↦ eq_univ_of_univ_subset (h ▸ interiorSignSet_subset C), fun h ↦ ?_⟩
  rw [h, interiorSignSet_univ]

/-- Concrete witness: `closureSignSet {-1} = {-1, 0}` strictly enlarges `{-1}`. -/
lemma closureSignSet_singleton_neg_one : closureSignSet ({-1} : Set SignType) = {-1, 0} := by
  rw [closureSignSet_of_nonempty (singleton_nonempty (-1)), pair_comm, union_singleton]

/-- Concrete witness: `interiorSignSet {-1, 0} = {-1}` strictly shrinks `{-1, 0}`. -/
lemma interiorSignSet_pair_neg_one_zero :
    interiorSignSet ({-1, 0} : Set SignType) = {-1} := by
  have hne : ({-1, 0} : Set SignType) ≠ univ := by
    intro h
    have hmem : (1 : SignType) ∈ ({-1, 0} : Set SignType) := h ▸ mem_univ 1
    simp at hmem
  rw [interiorSignSet_of_ne_univ hne]
  ext ε
  rcases ε with _ | _ | _ <;> simp [SignType.zero_eq_zero, SignType.neg_eq_neg_one,
    SignType.pos_eq_one]

/-! ### Closure, Interior, and Frontier of Semianalytic Subsets of `ℝ` -/

private lemma eventuallyEq_closure_of_eventuallyEq {X : Type*} [TopologicalSpace X]
    {s t : Set X} {x : X} (h : s =ᶠ[𝓝 x] t) :
    closure s =ᶠ[𝓝 x] closure t := by
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (eventuallyEqSet_iff.1 h)
  have hsU : s ∩ U = t ∩ U := by
    ext y
    exact ⟨fun hy ↦ ⟨(hU hy.2).mp hy.1, hy.2⟩, fun hy ↦ ⟨(hU hy.2).mpr hy.1, hy.2⟩⟩
  refine eventuallyEqSet_iff.2 (Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hyU ↦ ?_)
  have hmem (A : Set X) : y ∈ closure A ↔ y ∈ closure (A ∩ U) :=
    ⟨fun hy ↦ hUo.closure_inter ⟨hy, hyU⟩, fun hy ↦ closure_mono inter_subset_left hy⟩
  change y ∈ closure s ↔ y ∈ closure t
  rw [hmem s, hsU, ← hmem t]

/-- Global closure formula for the sign-cell union
$\{y \in \mathbb{R} \mid \mathrm{sgn}(y - x) \in C\}$ centered at $x \in \mathbb{R}$. -/
theorem closure_setOf_sign_sub_mem (x : ℝ) (C : Set SignType) :
    closure {y : ℝ | SignType.sign (y - x) ∈ C} =
      {y : ℝ | SignType.sign (y - x) ∈ closureSignSet C} := by
  set T : Set ℝ := {y : ℝ | SignType.sign (y - x) ∈ C}
  ext y
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hsign : SignType.sign (y - x) = -1 := sign_neg (sub_neg.2 hyx)
    simp only [mem_ofPred_eq, hsign, neg_one_mem_closureSignSet]
    refine ⟨fun hy ↦ ?_, fun hC ↦ subset_closure (by simpa [T, hsign] using hC)⟩
    obtain ⟨z, hzI, hzT⟩ := mem_closure_iff.1 hy (Iio x) isOpen_Iio hyx
    have hzsign : SignType.sign (z - x) = -1 := sign_neg (sub_neg.2 (mem_Iio.1 hzI))
    simpa [T, hzsign] using hzT
  · simp only [sub_self, sign_zero, mem_ofPred_eq, zero_mem_closureSignSet]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨z, -, hzT⟩ := mem_closure_iff.1 hx univ isOpen_univ (mem_univ y)
      exact ⟨_, hzT⟩
    · rintro ⟨ε, hε⟩
      rcases ε with _ | _ | _
      · exact subset_closure (by simpa [T] using hε)
      · have hsub : Iio y ⊆ T := fun z hz ↦ by
          have hzsign : SignType.sign (z - y) = -1 := sign_neg (sub_neg.2 (mem_Iio.1 hz))
          simpa [T, hzsign, SignType.neg_eq_neg_one] using hε
        exact closure_mono hsub (by simp [closure_Iio])
      · have hsub : Ioi y ⊆ T := fun z hz ↦ by
          have hzsign : SignType.sign (z - y) = 1 := sign_pos (sub_pos.2 (mem_Ioi.1 hz))
          simpa [T, hzsign, SignType.pos_eq_one] using hε
        exact closure_mono hsub (by simp [closure_Ioi])
  · have hsign : SignType.sign (y - x) = 1 := sign_pos (sub_pos.2 hxy)
    simp only [mem_ofPred_eq, hsign, one_mem_closureSignSet]
    refine ⟨fun hy ↦ ?_, fun hC ↦ subset_closure (by simpa [T, hsign] using hC)⟩
    obtain ⟨z, hzI, hzT⟩ := mem_closure_iff.1 hy (Ioi x) isOpen_Ioi hxy
    have hzsign : SignType.sign (z - x) = 1 := sign_pos (sub_pos.2 (mem_Ioi.1 hzI))
    simpa [T, hzsign] using hzT

/-- Global interior formula for the sign-cell union
$\{y \in \mathbb{R} \mid \mathrm{sgn}(y - x) \in C\}$ centered at $x \in \mathbb{R}$. -/
theorem interior_setOf_sign_sub_mem (x : ℝ) (C : Set SignType) :
    interior {y : ℝ | SignType.sign (y - x) ∈ C} =
      {y : ℝ | SignType.sign (y - x) ∈ interiorSignSet C} := by
  have hcompl : ({y : ℝ | SignType.sign (y - x) ∈ C})ᶜ =
      {y : ℝ | SignType.sign (y - x) ∈ Cᶜ} := rfl
  rw [interior_eq_compl_closure_compl, hcompl, closure_setOf_sign_sub_mem, interiorSignSet_def]
  rfl

/-- Global frontier formula for the sign-cell union
$\{y \in \mathbb{R} \mid \mathrm{sgn}(y - x) \in C\}$ centered at $x \in \mathbb{R}$. -/
theorem frontier_setOf_sign_sub_mem (x : ℝ) (C : Set SignType) :
    frontier {y : ℝ | SignType.sign (y - x) ∈ C} =
      {y : ℝ | SignType.sign (y - x) ∈ closureSignSet C \ interiorSignSet C} := by
  rw [frontier, closure_setOf_sign_sub_mem, interior_setOf_sign_sub_mem]
  rfl

/-- If $s \subseteq \mathbb{R}$ agrees near $x$ with $\{y \mid \mathrm{sgn}(y - x) \in C\}$, then
$\overline{s}$ agrees near $x$ with $\{y \mid \mathrm{sgn}(y - x) \in C^{\mathrm{cl}}\}$. -/
theorem eventuallyEq_closure_setOf_sign {s : Set ℝ} {x : ℝ} {C : Set SignType}
    (h : s =ᶠ[𝓝 x] {y : ℝ | SignType.sign (y - x) ∈ C}) :
    closure s =ᶠ[𝓝 x] {y : ℝ | SignType.sign (y - x) ∈ closureSignSet C} :=
  closure_setOf_sign_sub_mem x C ▸ eventuallyEq_closure_of_eventuallyEq h

/-- If $s \subseteq \mathbb{R}$ agrees near $x$ with $\{y \mid \mathrm{sgn}(y - x) \in C\}$, then
$\mathrm{int}(s)$ agrees near $x$ with $\{y \mid \mathrm{sgn}(y - x) \in C^{\mathrm{int}}\}$. -/
theorem eventuallyEq_interior_setOf_sign {s : Set ℝ} {x : ℝ} {C : Set SignType}
    (h : s =ᶠ[𝓝 x] {y : ℝ | SignType.sign (y - x) ∈ C}) :
    interior s =ᶠ[𝓝 x] {y : ℝ | SignType.sign (y - x) ∈ interiorSignSet C} := by
  have hc : sᶜ =ᶠ[𝓝 x] {y : ℝ | SignType.sign (y - x) ∈ Cᶜ} := h.compl
  have heq : {y : ℝ | SignType.sign (y - x) ∈ closureSignSet Cᶜ}ᶜ =
      {y : ℝ | SignType.sign (y - x) ∈ interiorSignSet C} := rfl
  rw [interior_eq_compl_closure_compl, ← heq]
  exact (eventuallyEq_closure_setOf_sign hc).compl

/-- If $s \subseteq \mathbb{R}$ agrees near $x$ with $\{y \mid \mathrm{sgn}(y - x) \in C\}$, then
$\partial s$ agrees near $x$ with
$\{y \mid \mathrm{sgn}(y - x) \in C^{\mathrm{cl}} \setminus C^{\mathrm{int}}\}$. -/
theorem eventuallyEq_frontier_setOf_sign {s : Set ℝ} {x : ℝ} {C : Set SignType}
    (h : s =ᶠ[𝓝 x] {y : ℝ | SignType.sign (y - x) ∈ C}) :
    frontier s =ᶠ[𝓝 x] {y : ℝ | SignType.sign (y - x) ∈ closureSignSet C \ interiorSignSet C} := by
  have heq : {y : ℝ | SignType.sign (y - x) ∈ closureSignSet C} \
      {y : ℝ | SignType.sign (y - x) ∈ interiorSignSet C} =
      {y : ℝ | SignType.sign (y - x) ∈ closureSignSet C \ interiorSignSet C} := rfl
  rw [frontier, ← heq]
  exact (eventuallyEq_closure_setOf_sign h).diff (eventuallyEq_interior_setOf_sign h)

/-- If $s \subseteq \mathbb{R}$ is semianalytic at $x$, then $\overline{s}$ is semianalytic at
$x$. -/
theorem SemianalyticAt.closure_real {s : Set ℝ} {x : ℝ} (hs : SemianalyticAt s x) :
    SemianalyticAt (closure s) x := by
  obtain ⟨C, hC⟩ := semianalyticAt_real_iff.1 hs
  exact semianalyticAt_real_iff.2 ⟨closureSignSet C, eventuallyEq_closure_setOf_sign hC⟩

/-- If $s \subseteq \mathbb{R}$ is semianalytic at $x$, then $\mathrm{int}(s)$ is semianalytic at
$x$. -/
theorem SemianalyticAt.interior_real {s : Set ℝ} {x : ℝ} (hs : SemianalyticAt s x) :
    SemianalyticAt (interior s) x := by
  obtain ⟨C, hC⟩ := semianalyticAt_real_iff.1 hs
  exact semianalyticAt_real_iff.2 ⟨interiorSignSet C, eventuallyEq_interior_setOf_sign hC⟩

/-- If $s \subseteq \mathbb{R}$ is semianalytic at $x$, then $\partial s$ is semianalytic at
$x$. -/
theorem SemianalyticAt.frontier_real {s : Set ℝ} {x : ℝ} (hs : SemianalyticAt s x) :
    SemianalyticAt (frontier s) x := by
  rw [frontier_eq_closure_inter_closure]
  exact hs.closure_real.inter hs.compl.closure_real

/-- If $s \subseteq \mathbb{R}$ is globally semianalytic, then $\overline{s}$ is globally
semianalytic. -/
theorem IsSemianalytic.closure_real {s : Set ℝ} (hs : IsSemianalytic s) :
    IsSemianalytic (closure s) :=
  isSemianalytic_iff.2 fun x ↦ (hs.semianalyticAt x).closure_real

/-- If $s \subseteq \mathbb{R}$ is globally semianalytic, then $\mathrm{int}(s)$ is globally
semianalytic. -/
theorem IsSemianalytic.interior_real {s : Set ℝ} (hs : IsSemianalytic s) :
    IsSemianalytic (interior s) :=
  isSemianalytic_iff.2 fun x ↦ (hs.semianalyticAt x).interior_real

/-- If $s \subseteq \mathbb{R}$ is globally semianalytic, then $\partial s$ is globally
semianalytic. -/
theorem IsSemianalytic.frontier_real {s : Set ℝ} (hs : IsSemianalytic s) :
    IsSemianalytic (frontier s) :=
  isSemianalytic_iff.2 fun x ↦ (hs.semianalyticAt x).frontier_real

/-! ### Empty-Interior, Discrete-Closed, Nowhere-Dense, and Finiteness Characterizations -/

/-- Every closed discrete subset of $\mathbb{R}$ is globally semianalytic. -/
theorem _root_.IsClosed.isSemianalytic_of_isDiscrete_real {s : Set ℝ}
    (hsc : IsClosed s) (hsd : IsDiscrete s) : IsSemianalytic s := by
  refine isSemianalytic_iff.2 fun x ↦ semianalyticAt_real_iff.2 ?_
  by_cases hx : x ∈ s
  · obtain ⟨U, hUo, hUs⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hsd x hx
    have hxU : x ∈ U := (hUs.symm ▸ mem_singleton x : x ∈ U ∩ s).1
    refine ⟨{0}, eventuallyEqSet_iff.2 ?_⟩
    filter_upwards [hUo.mem_nhds hxU] with y hyU
    have hmem : y ∈ s ↔ y = x := by
      have hyiff : y ∈ U ∩ s ↔ y = x := by rw [hUs, mem_singleton_iff]
      exact ⟨fun hys ↦ hyiff.1 ⟨hyU, hys⟩, fun hyx ↦ (hyiff.2 hyx).2⟩
    simp [hmem, sign_eq_zero_iff, sub_eq_zero]
  · refine ⟨∅, eventuallyEqSet_iff.2 ?_⟩
    filter_upwards [hsc.isOpen_compl.mem_nhds hx] with y hy
    simp [show y ∉ s from hy]

/-- Every finite subset of $\mathbb{R}$ is globally semianalytic. -/
theorem _root_.Set.Finite.isSemianalytic_real {s : Set ℝ} (hs : s.Finite) : IsSemianalytic s :=
  hs.isClosed.isSemianalytic_of_isDiscrete_real hs.isDiscrete

private lemma isDiscrete_closure_of_interior_eq_empty_real {s : Set ℝ}
    (hs : IsSemianalytic s) (hi : interior s = ∅) : IsDiscrete (closure s) := by
  have hfr : frontier s = closure s := by
    rw [frontier, hi, sdiff_empty]
  exact hfr ▸ hs.isDiscrete_frontier

/-- A semianalytic subset of $\mathbb{R}$ with empty interior is closed in $\mathbb{R}$. -/
theorem IsSemianalytic.isClosed_of_interior_eq_empty_real {s : Set ℝ}
    (hs : IsSemianalytic s) (hi : interior s = ∅) : IsClosed s :=
  isClosed_of_subset_discrete_closed subset_closure
    (isDiscrete_closure_of_interior_eq_empty_real hs hi) isClosed_closure

/-- A semianalytic subset of $\mathbb{R}$ with empty interior is discrete in the subspace
topology. -/
theorem IsSemianalytic.isDiscrete_of_interior_eq_empty_real {s : Set ℝ}
    (hs : IsSemianalytic s) (hi : interior s = ∅) : IsDiscrete s :=
  (isDiscrete_closure_of_interior_eq_empty_real hs hi).mono subset_closure

private lemma interior_eq_empty_of_isDiscrete_real {s : Set ℝ} (hsd : IsDiscrete s) :
    interior s = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  obtain ⟨U, hUo, hUs⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hsd x (interior_subset hx)
  have hxU : x ∈ U ∩ interior s := ⟨(hUs.symm ▸ mem_singleton x : x ∈ U ∩ s).1, hx⟩
  obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((hUo.inter isOpen_interior).mem_nhds hxU)
  have hy : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hxab.1, hxab.2], by linarith [hxab.2]⟩
  have hyUs : (x + b) / 2 ∈ U ∩ s := ⟨(hab hy).1, interior_subset (hab hy).2⟩
  have hyx : (x + b) / 2 = x := mem_singleton_iff.1 (hUs ▸ hyUs)
  linarith [hxab.2]

/-- A subset of $\mathbb{R}$ is semianalytic with empty interior if and only if it is closed in
$\mathbb{R}$ and discrete in the subspace topology. -/
theorem isSemianalytic_and_interior_eq_empty_iff {s : Set ℝ} :
    IsSemianalytic s ∧ interior s = ∅ ↔ IsClosed s ∧ IsDiscrete s :=
  ⟨fun ⟨hs, hi⟩ ↦
    ⟨hs.isClosed_of_interior_eq_empty_real hi, hs.isDiscrete_of_interior_eq_empty_real hi⟩,
   fun ⟨hsc, hsd⟩ ↦
    ⟨hsc.isSemianalytic_of_isDiscrete_real hsd, interior_eq_empty_of_isDiscrete_real hsd⟩⟩

/-- If $s \subseteq \mathbb{R}$ is semianalytic, then $s$ is nowhere dense in $\mathbb{R}$ if and
only if $\mathrm{int}(s) = \emptyset$. -/
theorem IsSemianalytic.isNowhereDense_real_iff {s : Set ℝ} (hs : IsSemianalytic s) :
    IsNowhereDense s ↔ interior s = ∅ := by
  refine ⟨fun hnd ↦ subset_empty_iff.1 (hnd ▸ interior_mono subset_closure), fun hi ↦ ?_⟩
  exact (hs.isClosed_of_interior_eq_empty_real hi).isNowhereDense_iff.2 hi

/-- If $s \subseteq \mathbb{R}$ is bounded and semianalytic, then $s$ is finite if and only if
$\mathrm{int}(s) = \emptyset$. -/
theorem _root_.Bornology.IsBounded.finite_iff_interior_eq_empty_of_isSemianalytic {s : Set ℝ}
    (hb : Bornology.IsBounded s) (hs : IsSemianalytic s) :
    s.Finite ↔ interior s = ∅ := by
  refine ⟨fun hf ↦ interior_eq_empty_of_isDiscrete_real hf.isDiscrete, fun hi ↦ ?_⟩
  have hK : IsCompact s :=
    Metric.isCompact_of_isClosed_isBounded (hs.isClosed_of_interior_eq_empty_real hi) hb
  exact hK.finite (hs.isDiscrete_of_interior_eq_empty_real hi)

/-- The set $\mathbb{Q} \subseteq \mathbb{R}$ of rational numbers is not semianalytic at any point
$x \in \mathbb{R}$. -/
theorem not_semianalyticAt_ratCast_range (x : ℝ) :
    ¬ SemianalyticAt (Set.range ((↑) : ℚ → ℝ)) x := by
  intro hs
  obtain ⟨a, b, hx, -, C, hmem⟩ := hs.exists_Ioo_mem_iff_sign_mem (U := univ) univ_mem
  obtain ⟨q, hqI, hqQ⟩ := Rat.denseRange_cast.inter_open_nonempty (Ioo x b) isOpen_Ioo
    ⟨(x + b) / 2, by linarith [hx.2], by linarith [hx.2]⟩
  obtain ⟨r, hrI, hrIrr⟩ := dense_irrational.inter_open_nonempty (Ioo x b) isOpen_Ioo
    ⟨(x + b) / 2, by linarith [hx.2], by linarith [hx.2]⟩
  have h1C : (1 : SignType) ∈ C := by
    have hq' := (hmem q ⟨hx.1.trans hqI.1, hqI.2⟩).1 hqQ
    simpa [sign_pos (sub_pos.2 hqI.1)] using hq'
  have hrQ : r ∈ Set.range ((↑) : ℚ → ℝ) := (hmem r ⟨hx.1.trans hrI.1, hrI.2⟩).2 <| by
    simpa [sign_pos (sub_pos.2 hrI.1)] using h1C
  exact hrIrr hrQ

/-- The set $\mathbb{Q} \subseteq \mathbb{R}$ of rational numbers is not semianalytic in
$\mathbb{R}$. -/
theorem not_isSemianalytic_ratCast_range : ¬ IsSemianalytic (Set.range ((↑) : ℚ → ℝ)) :=
  fun hs ↦ not_semianalyticAt_ratCast_range 0 (hs.semianalyticAt 0)

/-! ### Order-Connected Sets and Connected Components on `ℝ` -/

/-- Every order-connected subset of $\mathbb{R}$ is globally semianalytic. -/
theorem _root_.Set.OrdConnected.isSemianalytic {s : Set ℝ} (hs : s.OrdConnected) :
    IsSemianalytic s := by
  refine isSemianalytic_iff.2 fun x ↦ semianalyticAt_real_iff.2 ?_
  have hleft : ∃ a < x, (∀ y ∈ Ioo a x, y ∈ s) ∨ (∀ y ∈ Ioo a x, y ∉ s) := by
    by_cases hL : ∀ a < x, (Ioo a x ∩ s).Nonempty
    · obtain ⟨a, ⟨-, hax⟩, has⟩ := hL (x - 1) (by linarith)
      refine ⟨a, hax, Or.inl fun y hy ↦ ?_⟩
      obtain ⟨z, ⟨hyz, -⟩, hzs⟩ := hL y hy.2
      exact hs.out has hzs ⟨hy.1.le, hyz.le⟩
    · push Not at hL
      obtain ⟨a, hax, hempty⟩ := hL
      exact ⟨a, hax, Or.inr fun y hy hys ↦ (eq_empty_iff_forall_notMem.1 hempty) y ⟨hy, hys⟩⟩
  have hright : ∃ b > x, (∀ y ∈ Ioo x b, y ∈ s) ∨ (∀ y ∈ Ioo x b, y ∉ s) := by
    by_cases hR : ∀ b > x, (Ioo x b ∩ s).Nonempty
    · obtain ⟨b, ⟨hxb, -⟩, hbs⟩ := hR (x + 1) (by linarith)
      refine ⟨b, hxb, Or.inl fun y hy ↦ ?_⟩
      obtain ⟨z, ⟨-, hzy⟩, hzs⟩ := hR y hy.1
      exact hs.out hzs hbs ⟨hzy.le, hy.2.le⟩
    · push Not at hR
      obtain ⟨b, hxb, hempty⟩ := hR
      exact ⟨b, hxb, Or.inr fun y hy hys ↦ (eq_empty_iff_forall_notMem.1 hempty) y ⟨hy, hys⟩⟩
  obtain ⟨a, hax, ha⟩ := hleft
  obtain ⟨b, hxb, hb⟩ := hright
  refine ⟨(fun y ↦ SignType.sign (y - x)) '' (s ∩ Ioo a b), eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [Ioo_mem_nhds hax hxb] with y hy
  refine ⟨fun hys ↦ ⟨y, ⟨hys, hy⟩, rfl⟩, ?_⟩
  rintro ⟨z, ⟨hzs, hz⟩, hzy⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hzx : z < x := sub_neg.1 <| sign_eq_neg_one_iff.1 <|
      hzy.trans (sign_neg (sub_neg.2 hyx))
    exact (ha.resolve_right fun h ↦ h z ⟨hz.1, hzx⟩ hzs) y ⟨hy.1, hyx⟩
  · have hzy' : z = y := sub_eq_zero.1 <| sign_eq_zero_iff.1 <| by simpa using hzy
    exact hzy' ▸ hzs
  · have hxz : x < z := sub_pos.1 <| sign_eq_one_iff.1 <|
      hzy.trans (sign_pos (sub_pos.2 hxy))
    exact (hb.resolve_right fun h ↦ h z ⟨hxz, hz.2⟩ hzs) y ⟨hxy, hy.2⟩

/-- Every open interval $(a, b) \subseteq \mathbb{R}$ is globally semianalytic. -/
@[simp]
theorem isSemianalytic_Ioo {a b : ℝ} : IsSemianalytic (Ioo a b) := ordConnected_Ioo.isSemianalytic

/-- Every closed interval $[a, b] \subseteq \mathbb{R}$ is globally semianalytic. -/
@[simp]
theorem isSemianalytic_Icc {a b : ℝ} : IsSemianalytic (Icc a b) := ordConnected_Icc.isSemianalytic

/-- Every open ray $(-\infty, a) \subseteq \mathbb{R}$ is globally semianalytic. -/
@[simp]
theorem isSemianalytic_Iio {a : ℝ} : IsSemianalytic (Iio a) := ordConnected_Iio.isSemianalytic

/-- Every open ray $(a, \infty) \subseteq \mathbb{R}$ is globally semianalytic. -/
@[simp]
theorem isSemianalytic_Ioi {a : ℝ} : IsSemianalytic (Ioi a) := ordConnected_Ioi.isSemianalytic

/-- Every singleton $\{x\} \subseteq \mathbb{R}$ is globally semianalytic. -/
@[simp]
theorem isSemianalytic_singleton_real {x : ℝ} :
    IsSemianalytic ({x} : Set ℝ) := ordConnected_singleton.isSemianalytic

/-- Every preconnected subset of $\mathbb{R}$ is globally semianalytic. -/
theorem _root_.IsPreconnected.isSemianalytic_real {s : Set ℝ} (hs : IsPreconnected s) :
    IsSemianalytic s := hs.ordConnected.isSemianalytic

/-- For any subset $s \subseteq \mathbb{R}$ and any $x \in \mathbb{R}$, the connected component
`connectedComponentIn s x` is globally semianalytic. -/
@[simp]
theorem isSemianalytic_connectedComponentIn_real {s : Set ℝ} {x : ℝ} :
    IsSemianalytic (connectedComponentIn s x) :=
  isPreconnected_connectedComponentIn.isSemianalytic_real

/-- If $s \subseteq \mathbb{R}$ is semianalytic at $x \in \mathbb{R}$, then there exists an open
interval $(a, b)$ containing $x$ that meets at most three global connected components of $s$. -/
theorem SemianalyticAt.exists_Ioo_ncard_connectedComponentIn_le_three {s : Set ℝ} {x : ℝ}
    (hs : SemianalyticAt s x) :
    ∃ a b, x ∈ Ioo a b ∧ (connectedComponentIn s '' (s ∩ Ioo a b)).Finite ∧
      (connectedComponentIn s '' (s ∩ Ioo a b)).ncard ≤ 3 := by
  obtain ⟨a, b, hx, -, C, hmem⟩ := hs.exists_Ioo_mem_iff_sign_mem (U := univ) univ_mem
  let p : SignType → ℝ := fun ε ↦ match ε with
    | .neg => (a + x) / 2
    | .zero => x
    | .pos => (x + b) / 2
  have hsub : connectedComponentIn s '' (s ∩ Ioo a b) ⊆
      (fun ε : SignType ↦ connectedComponentIn s (p ε)) '' univ := by
    rintro _ ⟨y, ⟨hys, hy⟩, rfl⟩
    have hyC : SignType.sign (y - x) ∈ C := (hmem y hy).1 hys
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · refine ⟨-1, mem_univ _, ?_⟩
      have hC : (-1 : SignType) ∈ C := by simpa [sign_neg (sub_neg.2 hyx)] using hyC
      have hJ : Ioo a x ⊆ s := fun z hz ↦ (hmem z ⟨hz.1, hz.2.trans hx.2⟩).2 <| by
        simpa [sign_neg (sub_neg.2 hz.2)] using hC
      have hp : p (-1) ∈ Ioo a x :=
        ⟨by dsimp [p]; linarith [hx.1], by dsimp [p]; linarith [hx.1]⟩
      exact connectedComponentIn_eq
        (isPreconnected_Ioo.subset_connectedComponentIn hp hJ ⟨hy.1, hyx⟩)
    · exact ⟨0, mem_univ _, rfl⟩
    · refine ⟨1, mem_univ _, ?_⟩
      have hC : (1 : SignType) ∈ C := by simpa [sign_pos (sub_pos.2 hxy)] using hyC
      have hJ : Ioo x b ⊆ s := fun z hz ↦ (hmem z ⟨hx.1.trans hz.1, hz.2⟩).2 <| by
        simpa [sign_pos (sub_pos.2 hz.1)] using hC
      have hp : p 1 ∈ Ioo x b :=
        ⟨by dsimp [p]; linarith [hx.2], by dsimp [p]; linarith [hx.2]⟩
      exact connectedComponentIn_eq
        (isPreconnected_Ioo.subset_connectedComponentIn hp hJ ⟨hxy, hy.2⟩)
  have hfin_univ : ((fun ε : SignType ↦ connectedComponentIn s (p ε)) '' univ).Finite :=
    finite_univ.image _
  refine ⟨a, b, hx, hfin_univ.subset hsub, (ncard_le_ncard hsub hfin_univ).trans ?_⟩
  exact (ncard_image_le finite_univ).trans (by rw [ncard_univ, Nat.card_eq_fintype_card]; decide)

/-- The family of distinct nonempty connected components of a semianalytic subset of $\mathbb{R}$
is locally finite in $\mathbb{R}$. -/
theorem IsSemianalytic.locallyFinite_connectedComponentIn_real {s : Set ℝ}
    (hs : IsSemianalytic s) :
    LocallyFinite (fun C : (connectedComponentIn s '' s) ↦ (C : Set ℝ)) := by
  intro x
  obtain ⟨a, b, hx, hfin, -⟩ := (hs.semianalyticAt x).exists_Ioo_ncard_connectedComponentIn_le_three
  refine ⟨Ioo a b, Ioo_mem_nhds hx.1 hx.2, (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro C ⟨y, hyC, hyI⟩
  obtain ⟨z, -, hzC⟩ := C.property
  have hy : y ∈ connectedComponentIn s z := hzC ▸ hyC
  exact ⟨y, ⟨connectedComponentIn_subset s z hy, hyI⟩,
    (connectedComponentIn_eq hy).symm.trans hzC⟩

/-- Only finitely many connected components of a semianalytic subset of $\mathbb{R}$ meet any
compact set $K \subseteq \mathbb{R}$. -/
theorem IsSemianalytic.finite_image_connectedComponentIn_inter {s K : Set ℝ}
    (hs : IsSemianalytic s) (hK : IsCompact K) :
    (connectedComponentIn s '' (s ∩ K)).Finite := by
  have hfin := hs.locallyFinite_connectedComponentIn_real.finite_nonempty_inter_compact hK
  refine (hfin.image Subtype.val).subset ?_
  rintro _ ⟨y, ⟨hys, hyK⟩, rfl⟩
  exact ⟨⟨connectedComponentIn s y, ⟨y, hys, rfl⟩⟩, ⟨y, mem_connectedComponentIn hys, hyK⟩, rfl⟩

/-- Every bounded semianalytic subset of $\mathbb{R}$ has only finitely many connected
components. -/
theorem _root_.Bornology.IsBounded.finite_image_connectedComponentIn_of_isSemianalytic
    {s : Set ℝ} (hb : Bornology.IsBounded s) (hs : IsSemianalytic s) :
    (connectedComponentIn s '' s).Finite := by
  have hK : IsCompact (closure s) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  simpa only [inter_eq_left.2 subset_closure] using hs.finite_image_connectedComponentIn_inter hK

/-- The integer lattice $\mathbb{Z} \subseteq \mathbb{R}$ is globally semianalytic. -/
theorem isSemianalytic_intCast_range : IsSemianalytic (Set.range ((↑) : ℤ → ℝ)) :=
  Int.isClosedEmbedding_coe_real.isClosed_range.isSemianalytic_of_isDiscrete_real
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range

/-- Sharpness witness: the unbounded semianalytic set $\mathbb{Z} \subseteq \mathbb{R}$ has
infinitely many connected components. -/
theorem infinite_connectedComponentIn_intCast_range :
    (connectedComponentIn (Set.range ((↑) : ℤ → ℝ)) '' Set.range ((↑) : ℤ → ℝ)).Infinite := by
  have hcomp (n : ℤ) : connectedComponentIn (Set.range ((↑) : ℤ → ℝ)) (n : ℝ) = {(n : ℝ)} :=
    (Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.2 inferInstance _
      (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn).eq_singleton_of_mem
      (mem_connectedComponentIn ⟨n, rfl⟩)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℤ ↦ connectedComponentIn (Set.range ((↑) : ℤ → ℝ)) (n : ℝ)) ?_
    fun n ↦ ⟨(n : ℝ), ⟨n, rfl⟩, rfl⟩
  intro m n hmn
  dsimp only at hmn
  rw [hcomp, hcomp, singleton_eq_singleton_iff] at hmn
  exact Int.cast_injective hmn

end TauCeti
