/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/Geometric/OMinimal/IntervalAlgebra.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/Geometric/OMinimal/IntervalAlgebra.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.MeasureTheory.SetAlgebra

import Mathlib.Basic.Finite.Prod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.OrderIso

/-!
# Open-Interval Boolean Algebra and Ray Dichotomy

This module develops the order-theoretic foundation of o-minimality on linear orders:

- Open intervals and rays (`Set.IsOpenIntervalOrRay`) and finite unions of points and open
  intervals (`Set.IsFiniteUnionOfPointsAndIntervals`).
- Closure of finite unions of points and open intervals under all order intervals, finite unions,
  intersections, complements, and set differences
  (`Set.isSetAlgebra_isFiniteUnionOfPointsAndIntervals`), plus invariance under order isomorphisms
  (`OrderIso.isFiniteUnionOfPointsAndIntervals_image_iff`,
  `OrderIso.isFiniteUnionOfPointsAndIntervals_preimage_iff`) and order duality
  (`Set.isFiniteUnionOfPointsAndIntervals_preimage_ofDual_iff`).
- Upward- and downward-closed ray characterizations and the infinite-interior dichotomy in dense
  linear orders (`Set.IsFiniteUnionOfPointsAndIntervals.exists_Ici_or_Ioi_of_isUpperSet`,
  `Set.IsFiniteUnionOfPointsAndIntervals.exists_Iic_or_Iio_of_isLowerSet`,
  `Set.IsFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset`).

## Main declarations

- `Set.IsOpenIntervalOrRay`, `Set.IsFiniteUnionOfPointsAndIntervals`,
  `Set.isSetAlgebra_isFiniteUnionOfPointsAndIntervals`.
- `OrderIso.isFiniteUnionOfPointsAndIntervals_image_iff`,
  `OrderIso.isFiniteUnionOfPointsAndIntervals_preimage_iff`.
- `Set.IsFiniteUnionOfPointsAndIntervals.exists_Ici_or_Ioi_of_isUpperSet`,
  `Set.IsFiniteUnionOfPointsAndIntervals.exists_Iic_or_Iio_of_isLowerSet`,
  `Set.IsFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset`.
-/

@[expose] public section

namespace Set

section IntervalAlgebra

variable {M N : Type*} [LinearOrder M] [LinearOrder N]

/-- A subset $I \subseteq M$ of a linearly ordered type is an open interval or ray if
$I = \emptyset$, $I = M$, $I = (-\infty, b)$, $I = (a, +\infty)$, or $I = (a, b)$ for some
$a, b \in M$. -/
def IsOpenIntervalOrRay (I : Set M) : Prop :=
  I = ∅ ∨ I = Set.univ ∨ (∃ b : M, I = Set.Iio b) ∨ (∃ a : M, I = Set.Ioi a) ∨
    ∃ a b : M, I = Set.Ioo a b

/-- Definitional equality for `Set.IsOpenIntervalOrRay`. -/
lemma isOpenIntervalOrRay_def (I : Set M) :
    I.IsOpenIntervalOrRay =
      (I = ∅ ∨ I = Set.univ ∨ (∃ b : M, I = Set.Iio b) ∨ (∃ a : M, I = Set.Ioi a) ∨
        ∃ a b : M, I = Set.Ioo a b) := rfl

/-- Unfolding characterization of `Set.IsOpenIntervalOrRay`. -/
@[simp, grind =]
lemma isOpenIntervalOrRay_iff {I : Set M} :
    I.IsOpenIntervalOrRay ↔
      I = ∅ ∨ I = Set.univ ∨ (∃ b : M, I = Set.Iio b) ∨ (∃ a : M, I = Set.Ioi a) ∨
        ∃ a b : M, I = Set.Ioo a b := Iff.rfl

/-- The empty set is an open interval or ray. -/
theorem IsOpenIntervalOrRay.empty : (∅ : Set M).IsOpenIntervalOrRay := Or.inl rfl

/-- The whole carrier `Set.univ` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.univ : (Set.univ : Set M).IsOpenIntervalOrRay := Or.inr (Or.inl rfl)

/-- Every lower open ray `Set.Iio b` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.Iio (b : M) : (Set.Iio b).IsOpenIntervalOrRay :=
  Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))

/-- Every upper open ray `Set.Ioi a` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.Ioi (a : M) : (Set.Ioi a).IsOpenIntervalOrRay :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))

/-- Every open interval `Set.Ioo a b` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.Ioo (a b : M) : (Set.Ioo a b).IsOpenIntervalOrRay :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))

private lemma isOpenIntervalOrRay_iff_factor {I : Set M} :
    I.IsOpenIntervalOrRay ↔
      I = ∅ ∨ ∃ U L : Set M, (U = Set.univ ∨ ∃ a : M, U = Set.Ioi a) ∧
        (L = Set.univ ∨ ∃ b : M, L = Set.Iio b) ∧ I = U ∩ L := by
  constructor
  · rintro (rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Set.univ, Set.univ, Or.inl rfl, Or.inl rfl, (univ_inter _).symm⟩
    · exact Or.inr ⟨Set.univ, Set.Iio b, Or.inl rfl, Or.inr ⟨b, rfl⟩, (univ_inter _).symm⟩
    · exact Or.inr ⟨Set.Ioi a, Set.univ, Or.inr ⟨a, rfl⟩, Or.inl rfl, (inter_univ _).symm⟩
    · exact Or.inr ⟨Set.Ioi a, Set.Iio b, Or.inr ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩, Ioi_inter_Iio.symm⟩
  · rintro (rfl | ⟨U, L, hU, hL, rfl⟩)
    · exact .empty
    · rcases hU with rfl | ⟨a, rfl⟩ <;> rcases hL with rfl | ⟨b, rfl⟩
      · simpa only [univ_inter] using IsOpenIntervalOrRay.univ
      · simpa only [univ_inter] using IsOpenIntervalOrRay.Iio b
      · simpa only [inter_univ] using IsOpenIntervalOrRay.Ioi a
      · simpa only [Ioi_inter_Iio] using IsOpenIntervalOrRay.Ioo a b

/-- The intersection of two open intervals or rays in a linear order is an open interval or ray. -/
theorem IsOpenIntervalOrRay.inter {I J : Set M} (hI : I.IsOpenIntervalOrRay)
    (hJ : J.IsOpenIntervalOrRay) : (I ∩ J).IsOpenIntervalOrRay := by
  rcases isOpenIntervalOrRay_iff_factor.mp hI with rfl | ⟨U₁, L₁, hU₁, hL₁, rfl⟩
  · simpa only [empty_inter] using IsOpenIntervalOrRay.empty
  · rcases isOpenIntervalOrRay_iff_factor.mp hJ with rfl | ⟨U₂, L₂, hU₂, hL₂, rfl⟩
    · simpa only [inter_empty] using IsOpenIntervalOrRay.empty
    · refine isOpenIntervalOrRay_iff_factor.mpr (Or.inr ⟨U₁ ∩ U₂, L₁ ∩ L₂, ?_, ?_, ?_⟩)
      · rcases hU₁ with rfl | ⟨a₁, rfl⟩ <;> rcases hU₂ with rfl | ⟨a₂, rfl⟩
        · exact Or.inl (univ_inter _)
        · exact Or.inr ⟨a₂, univ_inter _⟩
        · exact Or.inr ⟨a₁, inter_univ _⟩
        · exact Or.inr ⟨max a₁ a₂, Ioi_inter_Ioi⟩
      · rcases hL₁ with rfl | ⟨b₁, rfl⟩ <;> rcases hL₂ with rfl | ⟨b₂, rfl⟩
        · exact Or.inl (univ_inter _)
        · exact Or.inr ⟨b₂, univ_inter _⟩
        · exact Or.inr ⟨b₁, inter_univ _⟩
        · exact Or.inr ⟨min b₁ b₂, Iio_inter_Iio⟩
      · ext x; simp only [mem_inter_iff]; tauto

/-- Forward image of an open interval or ray along an order isomorphism. -/
theorem _root_.OrderIso.isOpenIntervalOrRay_image (e : M ≃o N) {I : Set M}
    (hI : I.IsOpenIntervalOrRay) : (e '' I).IsOpenIntervalOrRay := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · simpa only [image_empty] using IsOpenIntervalOrRay.empty
  · rw [image_univ, e.surjective.range_eq]; exact .univ
  · rw [e.image_Iio]; exact .Iio (e b)
  · rw [e.image_Ioi]; exact .Ioi (e a)
  · rw [e.image_Ioo]; exact .Ioo (e a) (e b)

/-- Order isomorphisms preserve `Set.IsOpenIntervalOrRay` under direct images. -/
theorem _root_.OrderIso.isOpenIntervalOrRay_image_iff (e : M ≃o N) {I : Set M} :
    (e '' I).IsOpenIntervalOrRay ↔ I.IsOpenIntervalOrRay := by
  refine ⟨fun h ↦ ?_, e.isOpenIntervalOrRay_image⟩
  have h' := e.symm.isOpenIntervalOrRay_image h
  have himg : e.symm '' (e '' I) = I := image_image e.symm e I |>.trans (by simp)
  rwa [himg] at h'

/-- Order isomorphisms preserve `Set.IsOpenIntervalOrRay` under preimages. -/
theorem _root_.OrderIso.isOpenIntervalOrRay_preimage_iff (e : M ≃o N) {J : Set N} :
    (e ⁻¹' J).IsOpenIntervalOrRay ↔ J.IsOpenIntervalOrRay := by
  have hpre : e ⁻¹' J = e.symm '' J := by
    ext x; simp [e.symm_apply_eq]
  rw [hpre, e.symm.isOpenIntervalOrRay_image_iff]

private lemma isOpenIntervalOrRay_preimage_ofDual {α : Type*} [LinearOrder α] {I : Set α}
    (hI : I.IsOpenIntervalOrRay) : (OrderDual.ofDual ⁻¹' I : Set αᵒᵈ).IsOpenIntervalOrRay := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact .empty
  · exact .univ
  · exact .Ioi (OrderDual.toDual b)
  · exact .Iio (OrderDual.toDual a)
  · have h_eq : (OrderDual.ofDual ⁻¹' Set.Ioo a b : Set αᵒᵈ) =
        Set.Ioo (OrderDual.toDual b) (OrderDual.toDual a) := by ext x; exact and_comm
    exact h_eq ▸ .Ioo (OrderDual.toDual b) (OrderDual.toDual a)

/-- Order-dual invariance of `Set.IsOpenIntervalOrRay`. -/
theorem isOpenIntervalOrRay_preimage_ofDual_iff {I : Set M} :
    (OrderDual.ofDual ⁻¹' I : Set Mᵒᵈ).IsOpenIntervalOrRay ↔ I.IsOpenIntervalOrRay :=
  ⟨fun h ↦ (OrderIso.dualDual M).isOpenIntervalOrRay_preimage_iff.mpr
      (isOpenIntervalOrRay_preimage_ofDual (α := Mᵒᵈ) h),
    isOpenIntervalOrRay_preimage_ofDual⟩

/-- A subset $S \subseteq M$ of a linearly ordered type is a finite union of points and open
intervals if there exist a finite subset $P \subseteq M$ and a finite collection
$\mathcal{I} \subseteq \mathcal{P}(M)$ of open intervals or rays such that
$S = P \cup \bigcup_{I \in \mathcal{I}} I$. -/
def IsFiniteUnionOfPointsAndIntervals (S : Set M) : Prop :=
  ∃ (P : Set M) (ℐ : Set (Set M)),
    P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ

/-- Definitional equality for `Set.IsFiniteUnionOfPointsAndIntervals`. -/
lemma isFiniteUnionOfPointsAndIntervals_def (S : Set M) :
    S.IsFiniteUnionOfPointsAndIntervals =
      ∃ (P : Set M) (ℐ : Set (Set M)),
        P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ :=
  rfl

/-- Unfolding characterization of `Set.IsFiniteUnionOfPointsAndIntervals`. -/
@[simp, grind =]
lemma isFiniteUnionOfPointsAndIntervals_iff {S : Set M} :
    S.IsFiniteUnionOfPointsAndIntervals ↔
      ∃ (P : Set M) (ℐ : Set (Set M)),
        P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ := Iff.rfl

/-- Characterization of `Set.IsFiniteUnionOfPointsAndIntervals` using `⋃ I ∈ ℐ, I`. -/
theorem isFiniteUnionOfPointsAndIntervals_iff_biUnion {S : Set M} :
    S.IsFiniteUnionOfPointsAndIntervals ↔
      ∃ (P : Set M) (ℐ : Set (Set M)),
        P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃ I ∈ ℐ, I := by
  simp_rw [isFiniteUnionOfPointsAndIntervals_iff, sUnion_eq_biUnion]

/-- Every open interval or ray is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.of_isOpenIntervalOrRay {I : Set M}
    (hI : I.IsOpenIntervalOrRay) : I.IsFiniteUnionOfPointsAndIntervals :=
  ⟨∅, {I}, finite_empty, finite_singleton I, fun _ h ↦ h.symm ▸ hI, by simp⟩

/-- Every finite subset of a linear order is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.of_finite {F : Set M} (hF : F.Finite) :
    F.IsFiniteUnionOfPointsAndIntervals :=
  ⟨F, ∅, hF, finite_empty, fun _ h ↦ False.elim h, by simp⟩

/-- The empty set is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.empty : (∅ : Set M).IsFiniteUnionOfPointsAndIntervals :=
  .of_finite finite_empty

/-- The whole carrier `Set.univ` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.univ :
    (Set.univ : Set M).IsFiniteUnionOfPointsAndIntervals := .of_isOpenIntervalOrRay .univ

/-- Every singleton `{a}` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.singleton (a : M) :
    ({a} : Set M).IsFiniteUnionOfPointsAndIntervals := .of_finite (finite_singleton a)

/-- Every open interval `Set.Ioo a b` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Ioo (a b : M) :
    (Set.Ioo a b).IsFiniteUnionOfPointsAndIntervals := .of_isOpenIntervalOrRay (.Ioo a b)

/-- Every open lower ray `Set.Iio b` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Iio (b : M) :
    (Set.Iio b).IsFiniteUnionOfPointsAndIntervals := .of_isOpenIntervalOrRay (.Iio b)

/-- Every open upper ray `Set.Ioi a` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Ioi (a : M) :
    (Set.Ioi a).IsFiniteUnionOfPointsAndIntervals := .of_isOpenIntervalOrRay (.Ioi a)

/-- Every closed lower ray `Set.Iic b` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Iic (b : M) :
    (Set.Iic b).IsFiniteUnionOfPointsAndIntervals := by
  refine ⟨{b}, {Set.Iio b}, finite_singleton b, finite_singleton _,
    fun _ h ↦ h.symm ▸ IsOpenIntervalOrRay.Iio b, ?_⟩
  ext x; simp [le_iff_eq_or_lt, eq_comm]

/-- Every closed upper ray `Set.Ici a` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Ici (a : M) :
    (Set.Ici a).IsFiniteUnionOfPointsAndIntervals := by
  refine ⟨{a}, {Set.Ioi a}, finite_singleton a, finite_singleton _,
    fun _ h ↦ h.symm ▸ IsOpenIntervalOrRay.Ioi a, ?_⟩
  ext x; simp [le_iff_eq_or_lt]

/-- Binary union closure for `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem IsFiniteUnionOfPointsAndIntervals.union {S₁ S₂ : Set M}
    (h₁ : S₁.IsFiniteUnionOfPointsAndIntervals) (h₂ : S₂.IsFiniteUnionOfPointsAndIntervals) :
    (S₁ ∪ S₂).IsFiniteUnionOfPointsAndIntervals := by
  rcases h₁ with ⟨P₁, ℐ₁, hP₁, hℐ₁, hI₁, rfl⟩
  rcases h₂ with ⟨P₂, ℐ₂, hP₂, hℐ₂, hI₂, rfl⟩
  refine ⟨P₁ ∪ P₂, ℐ₁ ∪ ℐ₂, hP₁.union hP₂, hℐ₁.union hℐ₂, ?_, ?_⟩
  · rintro I (hI | hI); exacts [hI₁ I hI, hI₂ I hI]
  · rw [sUnion_union]; ext x; simp only [mem_union]; tauto

/-- Finite indexed union closure for `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem IsFiniteUnionOfPointsAndIntervals.biUnion_finset {ι : Type*} {f : ι → Set M}
    (s : Finset ι) (hf : ∀ i ∈ s, (f i).IsFiniteUnionOfPointsAndIntervals) :
    (⋃ i ∈ s, f i).IsFiniteUnionOfPointsAndIntervals := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using .empty
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Binary intersection closure for `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem IsFiniteUnionOfPointsAndIntervals.inter {S₁ S₂ : Set M}
    (h₁ : S₁.IsFiniteUnionOfPointsAndIntervals) (h₂ : S₂.IsFiniteUnionOfPointsAndIntervals) :
    (S₁ ∩ S₂).IsFiniteUnionOfPointsAndIntervals := by
  rcases h₁ with ⟨P₁, ℐ₁, hP₁, hℐ₁, hI₁, hS₁⟩
  rcases h₂ with ⟨P₂, ℐ₂, hP₂, hℐ₂, hI₂, hS₂⟩
  refine ⟨(P₁ ∩ S₂) ∪ (S₁ ∩ P₂), (fun p : Set M × Set M ↦ p.1 ∩ p.2) '' (ℐ₁ ×ˢ ℐ₂),
    (hP₁.inter_of_left S₂).union (hP₂.inter_of_right S₁),
    (hℐ₁.prod hℐ₂).image _, ?_, ?_⟩
  · rintro K ⟨⟨I, J⟩, ⟨hI, hJ⟩, rfl⟩
    exact (hI₁ I hI).inter (hI₂ J hJ)
  · ext x
    simp only [mem_inter_iff, mem_union, mem_sUnion, mem_image, Prod.exists, mem_prod]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      rcases (hS₁ ▸ hx₁ : x ∈ P₁ ∪ ⋃₀ ℐ₁) with hp₁ | ⟨I, hI, hxI⟩
      · exact Or.inl (Or.inl ⟨hp₁, hx₂⟩)
      · rcases (hS₂ ▸ hx₂ : x ∈ P₂ ∪ ⋃₀ ℐ₂) with hp₂ | ⟨J, hJ, hxJ⟩
        · exact Or.inl (Or.inr ⟨hx₁, hp₂⟩)
        · exact Or.inr ⟨I ∩ J, ⟨I, J, ⟨hI, hJ⟩, rfl⟩, hxI, hxJ⟩
    · rintro ((⟨hxP₁, hx₂⟩ | ⟨hx₁, hxP₂⟩) | ⟨K, ⟨I, J, ⟨hI, hJ⟩, rfl⟩, hxI, hxJ⟩)
      · exact ⟨hS₁.symm ▸ Or.inl hxP₁, hx₂⟩
      · exact ⟨hx₁, hS₂.symm ▸ Or.inl hxP₂⟩
      · exact ⟨hS₁.symm ▸ Or.inr ⟨I, hI, hxI⟩, hS₂.symm ▸ Or.inr ⟨J, hJ, hxJ⟩⟩

/-- Every half-open interval `Set.Ico a b` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Ico (a b : M) :
    (Set.Ico a b).IsFiniteUnionOfPointsAndIntervals := by
  rw [← Ici_inter_Iio]; exact (IsFiniteUnionOfPointsAndIntervals.Ici a).inter (.Iio b)

/-- Every half-open interval `Set.Ioc a b` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Ioc (a b : M) :
    (Set.Ioc a b).IsFiniteUnionOfPointsAndIntervals := by
  rw [← Ioi_inter_Iic]; exact (IsFiniteUnionOfPointsAndIntervals.Ioi a).inter (.Iic b)

/-- Every closed interval `Set.Icc a b` is a finite union of points and open intervals. -/
theorem IsFiniteUnionOfPointsAndIntervals.Icc (a b : M) :
    (Set.Icc a b).IsFiniteUnionOfPointsAndIntervals := by
  rw [← Ici_inter_Iic]; exact (IsFiniteUnionOfPointsAndIntervals.Ici a).inter (.Iic b)

/-- Finite indexed intersection closure for `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem IsFiniteUnionOfPointsAndIntervals.biInter_finset {ι : Type*} {f : ι → Set M}
    (s : Finset ι) (hf : ∀ i ∈ s, (f i).IsFiniteUnionOfPointsAndIntervals) :
    (⋂ i ∈ s, f i).IsFiniteUnionOfPointsAndIntervals := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.notMem_empty, iInter_of_empty, iInter_univ] using .univ
  | insert i s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hf i (Finset.mem_insert_self i s)).inter
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma IsOpenIntervalOrRay.isFiniteUnionOfPointsAndIntervals_compl {I : Set M}
    (hI : I.IsOpenIntervalOrRay) : Iᶜ.IsFiniteUnionOfPointsAndIntervals := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · simpa only [compl_empty] using IsFiniteUnionOfPointsAndIntervals.univ
  · simpa only [compl_univ] using IsFiniteUnionOfPointsAndIntervals.empty
  · simpa only [compl_Iio] using IsFiniteUnionOfPointsAndIntervals.Ici b
  · simpa only [compl_Ioi] using IsFiniteUnionOfPointsAndIntervals.Iic a
  · have h_eq : (Set.Ioo a b)ᶜ = Set.Iic a ∪ Set.Ici b := by
      ext x
      simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and, not_lt]
      by_cases hax : a < x
      · exact ⟨fun h ↦ Or.inr (h hax), fun h _ ↦ h.resolve_left hax.not_ge⟩
      · exact ⟨fun _ ↦ Or.inl (le_of_not_gt hax), fun _ h ↦ False.elim (hax h)⟩
    rw [h_eq]
    exact (IsFiniteUnionOfPointsAndIntervals.Iic a).union (IsFiniteUnionOfPointsAndIntervals.Ici b)

/-- Complement closure for `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem IsFiniteUnionOfPointsAndIntervals.compl {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : Sᶜ.IsFiniteUnionOfPointsAndIntervals := by
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have h_eq : (P ∪ ⋃₀ ℐ)ᶜ =
      (⋂ p ∈ hP.toFinset, ({p} : Set M)ᶜ) ∩ (⋂ I ∈ hℐ.toFinset, Iᶜ) := by
    ext x
    simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_sUnion, not_exists, not_and,
      mem_iInter, Finite.mem_toFinset, mem_singleton_iff]
    exact ⟨fun ⟨hxP, hxI⟩ ↦ ⟨fun p hp hxp ↦ hxP (hxp ▸ hp), hxI⟩,
      fun ⟨hp, hxI⟩ ↦ ⟨fun hxP ↦ hp x hxP rfl, hxI⟩⟩
  rw [h_eq]
  refine (IsFiniteUnionOfPointsAndIntervals.biInter_finset hP.toFinset fun p _ ↦ ?_).inter
    (IsFiniteUnionOfPointsAndIntervals.biInter_finset hℐ.toFinset fun I hImem ↦
      (hI I (hℐ.mem_toFinset.mp hImem)).isFiniteUnionOfPointsAndIntervals_compl)
  have hp_eq : ({p} : Set M)ᶜ = Set.Iio p ∪ Set.Ioi p := by
    ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [hp_eq]
  exact (IsFiniteUnionOfPointsAndIntervals.Iio p).union (IsFiniteUnionOfPointsAndIntervals.Ioi p)

/-- Equivalence of `Set.IsFiniteUnionOfPointsAndIntervals` under complementation. -/
theorem isFiniteUnionOfPointsAndIntervals_compl_iff {S : Set M} :
    Sᶜ.IsFiniteUnionOfPointsAndIntervals ↔ S.IsFiniteUnionOfPointsAndIntervals :=
  ⟨fun h ↦ compl_compl S ▸ h.compl, IsFiniteUnionOfPointsAndIntervals.compl⟩

/-- Set-difference closure for `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem IsFiniteUnionOfPointsAndIntervals.sdiff {S₁ S₂ : Set M}
    (h₁ : S₁.IsFiniteUnionOfPointsAndIntervals) (h₂ : S₂.IsFiniteUnionOfPointsAndIntervals) :
    (S₁ \ S₂).IsFiniteUnionOfPointsAndIntervals := by
  rw [sdiff_eq]; exact h₁.inter h₂.compl

/-- The finite unions of points and open intervals in any linear order form an algebra of sets. -/
theorem isSetAlgebra_isFiniteUnionOfPointsAndIntervals :
    MeasureTheory.IsSetAlgebra {S : Set M | S.IsFiniteUnionOfPointsAndIntervals} where
  empty_mem := .empty
  compl_mem _ h := h.compl
  union_mem _ _ h₁ h₂ := h₁.union h₂

/-- Forward image of a finite union of points and open intervals along an order isomorphism. -/
theorem _root_.OrderIso.isFiniteUnionOfPointsAndIntervals_image (e : M ≃o N) {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    (e '' S).IsFiniteUnionOfPointsAndIntervals := by
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  refine ⟨e '' P, (fun I : Set M ↦ e '' I) '' ℐ, hP.image e, hℐ.image _,
    fun J ⟨I, hImem, hJ⟩ ↦ hJ ▸ e.isOpenIntervalOrRay_image (hI I hImem), ?_⟩
  ext y
  simp only [mem_image, mem_union, mem_sUnion]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hx.elim (fun hxP ↦ Or.inl ⟨x, hxP, hy⟩)
      fun ⟨I, hImem, hxI⟩ ↦ Or.inr ⟨e '' I, ⟨I, hImem, rfl⟩, x, hxI, hy⟩,
    fun h ↦ h.elim (fun ⟨x, hxP, hy⟩ ↦ ⟨x, Or.inl hxP, hy⟩)
      fun ⟨_, ⟨I, hImem, rfl⟩, x, hxI, hy⟩ ↦ ⟨x, Or.inr ⟨I, hImem, hxI⟩, hy⟩⟩

/-- Order-isomorphism invariance of `Set.IsFiniteUnionOfPointsAndIntervals` under direct images. -/
theorem _root_.OrderIso.isFiniteUnionOfPointsAndIntervals_image_iff (e : M ≃o N) {S : Set M} :
    (e '' S).IsFiniteUnionOfPointsAndIntervals ↔ S.IsFiniteUnionOfPointsAndIntervals := by
  refine ⟨fun h ↦ ?_, e.isFiniteUnionOfPointsAndIntervals_image⟩
  have h' := e.symm.isFiniteUnionOfPointsAndIntervals_image h
  have himg : e.symm '' (e '' S) = S := image_image e.symm e S |>.trans (by simp)
  rwa [himg] at h'

/-- Order-isomorphism invariance of `Set.IsFiniteUnionOfPointsAndIntervals` under preimages. -/
theorem _root_.OrderIso.isFiniteUnionOfPointsAndIntervals_preimage_iff (e : M ≃o N) {T : Set N} :
    (e ⁻¹' T).IsFiniteUnionOfPointsAndIntervals ↔ T.IsFiniteUnionOfPointsAndIntervals := by
  have hpre : e ⁻¹' T = e.symm '' T := by ext x; simp [e.symm_apply_eq]
  rw [hpre, e.symm.isFiniteUnionOfPointsAndIntervals_image_iff]

private lemma isFiniteUnionOfPointsAndIntervals_preimage_ofDual {α : Type*} [LinearOrder α]
    {S : Set α} (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    (OrderDual.ofDual ⁻¹' S : Set αᵒᵈ).IsFiniteUnionOfPointsAndIntervals := by
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  refine ⟨OrderDual.ofDual ⁻¹' P, (fun I : Set α ↦ (OrderDual.ofDual ⁻¹' I : Set αᵒᵈ)) '' ℐ,
    hP, hℐ.image _,
    fun J ⟨I, hImem, hJ⟩ ↦ hJ ▸ isOpenIntervalOrRay_preimage_ofDual_iff.mpr (hI I hImem), ?_⟩
  ext x; simp

/-- Order-dual invariance of `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem isFiniteUnionOfPointsAndIntervals_preimage_ofDual_iff {S : Set M} :
    (OrderDual.ofDual ⁻¹' S : Set Mᵒᵈ).IsFiniteUnionOfPointsAndIntervals ↔
      S.IsFiniteUnionOfPointsAndIntervals :=
  ⟨fun h ↦ (OrderIso.dualDual M).isFiniteUnionOfPointsAndIntervals_preimage_iff.mpr
      (isFiniteUnionOfPointsAndIntervals_preimage_ofDual (α := Mᵒᵈ) h),
    isFiniteUnionOfPointsAndIntervals_preimage_ofDual⟩

end IntervalAlgebra

section UpwardAndInfiniteDichotomy

section LinearOrder

variable {M : Type*} [LinearOrder M]

private lemma union_upper_rays {R₁ R₂ : Set M}
    (h₁ : ∃ c : M, R₁ = Set.Ici c ∨ R₁ = Set.Ioi c)
    (h₂ : ∃ c : M, R₂ = Set.Ici c ∨ R₂ = Set.Ioi c) :
    ∃ c : M, R₁ ∪ R₂ = Set.Ici c ∨ R₁ ∪ R₂ = Set.Ioi c := by
  rcases h₁ with ⟨c₁, rfl | rfl⟩ <;> rcases h₂ with ⟨c₂, rfl | rfl⟩
  · refine ⟨min c₁ c₂, Or.inl ?_⟩; ext x; simp [min_le_iff]
  · rcases le_or_gt c₁ c₂ with hle | hlt
    · exact ⟨c₁, Or.inl (union_eq_self_of_subset_right fun _ hx ↦ hle.trans hx.le)⟩
    · exact ⟨c₂, Or.inr (union_eq_self_of_subset_left fun _ hx ↦ hlt.trans_le hx)⟩
  · rcases le_or_gt c₂ c₁ with hle | hlt
    · exact ⟨c₂, Or.inl (union_eq_self_of_subset_left fun _ hx ↦ hle.trans hx.le)⟩
    · exact ⟨c₁, Or.inr (union_eq_self_of_subset_right fun _ hx ↦ hlt.trans_le hx)⟩
  · refine ⟨min c₁ c₂, Or.inr ?_⟩; ext x; simp [min_lt_iff]

private lemma biUnion_finset_upper_rays {ℱ : Finset (Set M)} (hne : ℱ.Nonempty)
    (hℱ : ∀ R ∈ ℱ, ∃ c : M, R = Set.Ici c ∨ R = Set.Ioi c) :
    ∃ c : M, (⋃ R ∈ ℱ, R) = Set.Ici c ∨ (⋃ R ∈ ℱ, R) = Set.Ioi c := by
  classical
  induction ℱ using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | insert R s _ ih =>
    rw [Finset.set_biUnion_insert]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] using
        hℱ R (Finset.mem_insert_self R ∅)
    · exact union_upper_rays (hℱ R (Finset.mem_insert_self R s))
        (ih hs fun T hT ↦ hℱ T (Finset.mem_insert_of_mem hT))

/-- Every nonempty, proper, upward-closed finite union of points and open intervals in a linear
order is a single upper ray `[c, +∞)` or `(c, +∞)`. -/
theorem IsFiniteUnionOfPointsAndIntervals.exists_Ici_or_Ioi_of_isUpperSet {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) (hne : S.Nonempty) (hproper : S ≠ Set.univ)
    (hup : IsUpperSet S) : ∃ c : M, S = Set.Ici c ∨ S = Set.Ioi c := by
  classical
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, hSeq⟩
  have hray : ∀ I ∈ ℐ, I.Nonempty → ∃ a : M, I ⊆ Set.Ioi a ∧ Set.Ioi a ⊆ S := by
    intro I hImem ⟨u, huI⟩
    have huS : u ∈ S := hSeq.symm ▸ Or.inr ⟨I, hImem, huI⟩
    rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · cases huI
    · exact False.elim (hproper (eq_univ_of_forall fun x ↦
        hSeq.symm ▸ Or.inr ⟨Set.univ, hImem, mem_univ x⟩))
    · refine False.elim (hproper (eq_univ_of_forall fun z ↦ ?_))
      rcases lt_or_ge z b with hzb | hbz
      · exact hSeq.symm ▸ Or.inr ⟨Set.Iio b, hImem, hzb⟩
      · exact hup (le_of_lt (lt_of_lt_of_le huI hbz)) huS
    · exact ⟨a, Subset.rfl, fun z hz ↦ hSeq.symm ▸ Or.inr ⟨Set.Ioi a, hImem, hz⟩⟩
    · refine ⟨a, Ioo_subset_Ioi_self, fun z hz ↦ ?_⟩
      rcases lt_or_ge z b with hzb | hbz
      · exact hSeq.symm ▸ Or.inr ⟨Set.Ioo a b, hImem, hz, hzb⟩
      · exact hup (le_of_lt (lt_of_lt_of_le huI.2 hbz)) huS
  let ℐplus : Finset (Set M) := hℐ.toFinset.filter fun I ↦ I.Nonempty
  let g : ∀ I, I ∈ ℐplus → Set M := fun I hIplus ↦
    Set.Ioi (Exists.choose (hray I (hℐ.mem_toFinset.mp (Finset.mem_filter.mp hIplus).1)
      (Finset.mem_filter.mp hIplus).2))
  let ℱ : Finset (Set M) := hP.toFinset.image Set.Ici ∪ ℐplus.attach.image (fun x ↦ g x.1 x.2)
  have hS_eq_ℱ : S = ⋃ R ∈ ℱ, R := by
    apply Subset.antisymm
    · intro x hx
      rcases (hSeq ▸ hx : x ∈ P ∪ ⋃₀ ℐ) with hxP | ⟨I, hImem, hxI⟩
      · exact mem_biUnion (Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (hP.mem_toFinset.mpr hxP))) le_rfl
      · have hIplus : I ∈ ℐplus :=
          Finset.mem_filter.mpr ⟨hℐ.mem_toFinset.mpr hImem, ⟨x, hxI⟩⟩
        exact mem_biUnion (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_attach ℐplus ⟨I, hIplus⟩)))
          ((Exists.choose_spec (hray I hImem ⟨x, hxI⟩)).1 hxI)
    · refine iUnion₂_subset fun R hR ↦ ?_
      rcases Finset.mem_union.mp hR with hRP | hRI
      · rcases Finset.mem_image.mp hRP with ⟨p, hp, rfl⟩
        exact fun _ hz ↦ hup hz (hSeq.symm ▸ Or.inl (hP.mem_toFinset.mp hp))
      · rcases Finset.mem_image.mp hRI with ⟨⟨I, hIplus⟩, _, rfl⟩
        exact (Exists.choose_spec (hray I (hℐ.mem_toFinset.mp (Finset.mem_filter.mp hIplus).1)
          (Finset.mem_filter.mp hIplus).2)).2
  have hℱ_ne : ℱ.Nonempty := by
    rcases hne with ⟨x, hx⟩; rw [hS_eq_ℱ, mem_iUnion₂] at hx
    rcases hx with ⟨R, hR, _⟩; exact ⟨R, hR⟩
  rw [hS_eq_ℱ]
  refine biUnion_finset_upper_rays hℱ_ne fun R hR ↦ ?_
  rcases Finset.mem_union.mp hR with hRP | hRI
  · rcases Finset.mem_image.mp hRP with ⟨p, _, rfl⟩; exact ⟨p, Or.inl rfl⟩
  · rcases Finset.mem_image.mp hRI with ⟨⟨I, hIplus⟩, _, rfl⟩; exact ⟨_, Or.inr rfl⟩

/-- Every nonempty, proper, downward-closed finite union of points and open intervals in a linear
order is a single lower ray `(-∞, c]` or `(-∞, c)`. -/
theorem IsFiniteUnionOfPointsAndIntervals.exists_Iic_or_Iio_of_isLowerSet {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) (hne : S.Nonempty) (hproper : S ≠ Set.univ)
    (hlow : IsLowerSet S) : ∃ c : M, S = Set.Iic c ∨ S = Set.Iio c := by
  have hproper' : (OrderDual.ofDual ⁻¹' S : Set Mᵒᵈ) ≠ Set.univ := fun h ↦
    hproper (OrderDual.ofDual.surjective.preimage_injective h)
  have hup' : IsUpperSet (OrderDual.ofDual ⁻¹' S : Set Mᵒᵈ) := fun _ _ hab ha ↦ hlow hab ha
  have hS' : (OrderDual.ofDual ⁻¹' S : Set Mᵒᵈ).IsFiniteUnionOfPointsAndIntervals :=
    isFiniteUnionOfPointsAndIntervals_preimage_ofDual_iff.mpr hS
  rcases hS'.exists_Ici_or_Ioi_of_isUpperSet
      (hne.preimage OrderDual.ofDual.surjective) hproper' hup' with ⟨c, hc | hc⟩
  · exact ⟨OrderDual.ofDual c, Or.inl (Set.ext fun x ↦ Set.ext_iff.mp hc (OrderDual.toDual x))⟩
  · exact ⟨OrderDual.ofDual c, Or.inr (Set.ext fun x ↦ Set.ext_iff.mp hc (OrderDual.toDual x))⟩

end LinearOrder

section DenselyOrdered

variable {M : Type*} [LinearOrder M] [DenselyOrdered M]

/-- On a densely ordered linear order, a finite union of points and open intervals is infinite if
and only if it contains a nonempty open interval `Set.Ioo a b` with `a < b`. -/
theorem IsFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    S.Infinite ↔ ∃ a b : M, a < b ∧ Set.Ioo a b ⊆ S := by
  refine ⟨fun hinf ↦ ?_, fun ⟨a, b, hab, hsub⟩ ↦ (Set.Ioo_infinite hab).mono hsub⟩
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hinf_union : (⋃₀ ℐ).Infinite := fun hfin ↦ hinf (hP.union hfin)
  have ⟨I, hImem, hIinf⟩ : ∃ I ∈ ℐ, I.Infinite := by
    by_contra! h_all_fin
    exact hinf_union (hℐ.sUnion h_all_fin)
  have hsubI : I ⊆ P ∪ ⋃₀ ℐ := (subset_sUnion_of_mem hImem).trans subset_union_right
  rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact False.elim (hIinf finite_empty)
  · have : Infinite M := infinite_univ_iff.mp hIinf
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, (subset_univ _).trans hsubI⟩
    · exact ⟨y, x, hgt, (subset_univ _).trans hsubI⟩
  · obtain ⟨a, ha⟩ := hIinf.nonempty
    exact ⟨a, b, ha, Ioo_subset_Iio_self.trans hsubI⟩
  · obtain ⟨b, hb⟩ := hIinf.nonempty
    exact ⟨a, b, hb, Ioo_subset_Ioi_self.trans hsubI⟩
  · obtain ⟨u, hu⟩ := hIinf.nonempty
    exact ⟨a, b, hu.1.trans hu.2, hsubI⟩

end DenselyOrdered

end UpwardAndInfiniteDichotomy

end Set
