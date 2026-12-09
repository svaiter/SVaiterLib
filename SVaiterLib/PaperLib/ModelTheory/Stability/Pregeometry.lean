/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/Stability/Pregeometry.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/Stability/Pregeometry.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Order.Hom.CompleteLattice

import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Finitary Closure Operators, Pregeometries, and Matroids

This module develops combinatorial geometries (pregeometries) directly on canonical
`ClosureOperator (Set α)` and `Matroid α` carriers: finite character (`ClosureOperator.IsFinitary`),
Steinitz exchange (`ClosureOperator.HasSteinitzExchange`), pregeometries
(`ClosureOperator.IsPregeometry`), relative independence (`ClosureOperator.IsIndependentOver`) and
bases (`ClosureOperator.IsBasisOver`), conjugation invariance along `Set α ≃o Set β` and `α ≃ β`,
Zorn basis extension, disjoint-union transitivity, the Steinitz replacement bound and finite basis
equicardinality, the equivalence with finitary matroids (`Matroid.Finitary`) on `Set.univ`, and
concrete closure operators separating finite character and Steinitz exchange.

## Main declarations

- `ClosureOperator.IsFinitary`, `ClosureOperator.HasSteinitzExchange`,
  `ClosureOperator.IsPregeometry`, `ClosureOperator.IsIndependentOver`,
  `ClosureOperator.IsBasisOver`: pregeometry and relative independence/basis predicates.
- `ClosureOperator.IsPregeometry.exists_isBasisOver_superset`,
  `ClosureOperator.IsPregeometry.isIndependentOver_union_iff`,
  `ClosureOperator.HasSteinitzExchange.card_le_card_of_isIndependentOver_of_subset_closure`,
  `ClosureOperator.HasSteinitzExchange.card_eq_card_of_isBasisOver`: Zorn basis extension,
  disjoint-union transitivity, Steinitz replacement, and finite basis equicardinality.
- `ClosureOperator.IsPregeometry.matroidOver`, `Matroid.toClosureOperator`,
  `ClosureOperator.pregeometryEquivFinitaryMatroid`: equivalence with finitary matroids on
  `Set.univ`.
- `ClosureOperator.uniformClosure`, `ClosureOperator.asymmetricClosure`,
  `ClosureOperator.infiniteClosure`: concrete closure operators separating the pregeometry axioms.
-/

@[expose] public section

open Set

namespace ClosureOperator

section CoreDefs

variable {α β : Type*}

/-- A closure operator `c : ClosureOperator (Set α)` has *finite character* (`IsFinitary`) if for
every `A : Set α` and `x ∈ c A`, there exists a finite subset `A₀ ⊆ A` with `x ∈ c A₀`. -/
def IsFinitary (c : ClosureOperator (Set α)) : Prop :=
  ∀ (A : Set α) ⦃x : α⦄, x ∈ c A → ∃ A₀ : Set α, A₀ ⊆ A ∧ A₀.Finite ∧ x ∈ c A₀

/-- Definitional unfolding of `ClosureOperator.IsFinitary`. -/
theorem isFinitary_def (c : ClosureOperator (Set α)) :
    c.IsFinitary = (∀ (A : Set α) ⦃x : α⦄, x ∈ c A → ∃ A₀ : Set α, A₀ ⊆ A ∧ A₀.Finite ∧ x ∈ c A₀) :=
  rfl

/-- Propositional unfolding of `ClosureOperator.IsFinitary`. -/
@[grind =] theorem isFinitary_iff {c : ClosureOperator (Set α)} :
    c.IsFinitary ↔ ∀ (A : Set α) ⦃x : α⦄, x ∈ c A → ∃ A₀ : Set α, A₀ ⊆ A ∧ A₀.Finite ∧ x ∈ c A₀ :=
  Iff.rfl

/-- Characterization of `ClosureOperator.IsFinitary` in terms of `Finset α` subsets. -/
theorem isFinitary_iff_finset {c : ClosureOperator (Set α)} :
    c.IsFinitary ↔
      ∀ (A : Set α) ⦃x : α⦄, x ∈ c A → ∃ A₀ : Finset α, (A₀ : Set α) ⊆ A ∧ x ∈ c (A₀ : Set α) :=
  ⟨fun hc A _ hx ↦ let ⟨_, hA₀, hfin, hx₀⟩ := hc A hx
    ⟨hfin.toFinset, by simpa using hA₀, by simpa using hx₀⟩,
   fun hc A _ hx ↦ let ⟨A₀, hA₀, hx₀⟩ := hc A hx; ⟨A₀, hA₀, A₀.finite_toSet, hx₀⟩⟩

/-- A closure operator `c : ClosureOperator (Set α)` satisfies the *Steinitz exchange property*
(`HasSteinitzExchange`) if `x ∈ c (A ∪ {y}) \ c A → y ∈ c (A ∪ {x})` for all `A`, `x`, and `y`. -/
def HasSteinitzExchange (c : ClosureOperator (Set α)) : Prop :=
  ∀ (A : Set α) ⦃x y : α⦄, x ∈ c (A ∪ {y}) \ c A → y ∈ c (A ∪ {x})

/-- Definitional unfolding of `ClosureOperator.HasSteinitzExchange`. -/
theorem hasSteinitzExchange_def (c : ClosureOperator (Set α)) :
    c.HasSteinitzExchange = (∀ (A : Set α) ⦃x y : α⦄, x ∈ c (A ∪ {y}) \ c A → y ∈ c (A ∪ {x})) :=
  rfl

/-- Propositional unfolding of `ClosureOperator.HasSteinitzExchange`. -/
@[grind =] theorem hasSteinitzExchange_iff {c : ClosureOperator (Set α)} :
    c.HasSteinitzExchange ↔ ∀ (A : Set α) ⦃x y : α⦄, x ∈ c (A ∪ {y}) \ c A → y ∈ c (A ∪ {x}) :=
  Iff.rfl

/-- Characterization of `ClosureOperator.HasSteinitzExchange` formulated via `insert`. -/
theorem hasSteinitzExchange_iff_insert {c : ClosureOperator (Set α)} :
    c.HasSteinitzExchange ↔
      ∀ (A : Set α) ⦃x y : α⦄, x ∈ c (insert y A) \ c A → y ∈ c (insert x A) := by
  simp only [hasSteinitzExchange_iff, union_singleton]

/-- A closure operator `c : ClosureOperator (Set α)` is a *pregeometry* (`IsPregeometry`) if it is
finitary and satisfies the Steinitz exchange property. -/
def IsPregeometry (c : ClosureOperator (Set α)) : Prop :=
  c.IsFinitary ∧ c.HasSteinitzExchange

/-- Definitional unfolding of `ClosureOperator.IsPregeometry`. -/
theorem isPregeometry_def (c : ClosureOperator (Set α)) :
    c.IsPregeometry = (c.IsFinitary ∧ c.HasSteinitzExchange) := rfl

/-- Propositional unfolding of `ClosureOperator.IsPregeometry`. -/
@[grind =] theorem isPregeometry_iff {c : ClosureOperator (Set α)} :
    c.IsPregeometry ↔ c.IsFinitary ∧ c.HasSteinitzExchange := Iff.rfl

/-- Every pregeometry has finite character. -/
theorem IsPregeometry.isFinitary {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) :
    c.IsFinitary := hc.1

/-- Every pregeometry satisfies the Steinitz exchange property. -/
theorem IsPregeometry.hasSteinitzExchange {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) :
    c.HasSteinitzExchange := hc.2

/-- The identity closure operator `ClosureOperator.id (Set α)` has finite character. -/
theorem isFinitary_id : (ClosureOperator.id (Set α)).IsFinitary :=
  fun _ x hx ↦ ⟨{x}, singleton_subset_iff.mpr hx, finite_singleton x, mem_singleton x⟩

/-- The identity closure operator `ClosureOperator.id (Set α)` satisfies Steinitz exchange. -/
theorem hasSteinitzExchange_id : (ClosureOperator.id (Set α)).HasSteinitzExchange :=
  fun _ x _ ⟨hxy, hxA⟩ ↦ hxy.elim (fun hx ↦ (hxA hx).elim) (fun h ↦ h ▸ Or.inr (mem_singleton x))

/-- The identity closure operator `ClosureOperator.id (Set α)` is a pregeometry. -/
theorem isPregeometry_id : (ClosureOperator.id (Set α)).IsPregeometry :=
  ⟨isFinitary_id, hasSteinitzExchange_id⟩

/-- Given a base parameter set `B : Set α`, a subset `I : Set α` is *`c`-independent over `B`*
(`IsIndependentOver c B I`) if `x ∉ c (B ∪ (I \ {x}))` for every `x ∈ I`. -/
def IsIndependentOver (c : ClosureOperator (Set α)) (B I : Set α) : Prop :=
  ∀ x ∈ I, x ∉ c (B ∪ (I \ {x}))

/-- Definitional unfolding of `ClosureOperator.IsIndependentOver`. -/
theorem isIndependentOver_def (c : ClosureOperator (Set α)) (B I : Set α) :
    c.IsIndependentOver B I = (∀ x ∈ I, x ∉ c (B ∪ (I \ {x}))) := rfl

/-- Propositional unfolding of `ClosureOperator.IsIndependentOver`. -/
@[grind =] theorem isIndependentOver_iff {c : ClosureOperator (Set α)} {B I : Set α} :
    c.IsIndependentOver B I ↔ ∀ x ∈ I, x ∉ c (B ∪ (I \ {x})) := Iff.rfl

/-- If `I` is `c`-independent over `B`, then no `x ∈ I` lies in `c (B ∪ (I \ {x}))`. -/
theorem IsIndependentOver.notMem_closure {c : ClosureOperator (Set α)} {B I : Set α}
    (hI : c.IsIndependentOver B I) {x : α} (hx : x ∈ I) : x ∉ c (B ∪ (I \ {x})) := hI x hx

/-- A subset `I : Set α` is a *`c`-basis of `X` over `B`* (`IsBasisOver c B X I`) if `I ⊆ X`, `I`
is `c`-independent over `B`, and `X ⊆ c (B ∪ I)`. -/
def IsBasisOver (c : ClosureOperator (Set α)) (B X I : Set α) : Prop :=
  I ⊆ X ∧ c.IsIndependentOver B I ∧ X ⊆ c (B ∪ I)

/-- Definitional unfolding of `ClosureOperator.IsBasisOver`. -/
theorem isBasisOver_def (c : ClosureOperator (Set α)) (B X I : Set α) :
    c.IsBasisOver B X I = (I ⊆ X ∧ c.IsIndependentOver B I ∧ X ⊆ c (B ∪ I)) := rfl

/-- Propositional unfolding of `ClosureOperator.IsBasisOver`. -/
@[grind =] theorem isBasisOver_iff {c : ClosureOperator (Set α)} {B X I : Set α} :
    c.IsBasisOver B X I ↔ I ⊆ X ∧ c.IsIndependentOver B I ∧ X ⊆ c (B ∪ I) := Iff.rfl

/-- Every `c`-basis `I` of `X` over `B` is contained in `X`. -/
theorem IsBasisOver.subset {c : ClosureOperator (Set α)} {B X I : Set α}
    (h : c.IsBasisOver B X I) : I ⊆ X := h.1

/-- Every `c`-basis `I` of `X` over `B` is `c`-independent over `B`. -/
theorem IsBasisOver.isIndependentOver {c : ClosureOperator (Set α)} {B X I : Set α}
    (h : c.IsBasisOver B X I) : c.IsIndependentOver B I := h.2.1

/-- If `I` is a `c`-basis of `X` over `B`, then `X ⊆ c (B ∪ I)`. -/
theorem IsBasisOver.subset_closure {c : ClosureOperator (Set α)} {B X I : Set α}
    (h : c.IsBasisOver B X I) : X ⊆ c (B ∪ I) := h.2.2

/-- If `I` is a `c`-basis of `X` over `B`, then `c (B ∪ I) = c (B ∪ X)`. -/
theorem IsBasisOver.closure_eq {c : ClosureOperator (Set α)} {B X I : Set α}
    (h : c.IsBasisOver B X I) : c (B ∪ I) = c (B ∪ X) := by
  refine Subset.antisymm (c.monotone (union_subset_union_right B h.subset)) ?_
  simpa only [c.idempotent] using
    c.monotone (union_subset (subset_union_left.trans (c.le_closure _)) h.subset_closure)

/-- Absorbing a closure on the right of a union: `c (A ∪ c B) = c (A ∪ B)`. -/
@[simp] theorem closure_union_closure_right (c : ClosureOperator (Set α)) (A B : Set α) :
    c (A ∪ c B) = c (A ∪ B) := c.closure_sup_closure_right A B

/-- Absorbing a closure on the left of a union: `c (c A ∪ B) = c (A ∪ B)`. -/
@[simp] theorem closure_union_closure_left (c : ClosureOperator (Set α)) (A B : Set α) :
    c (c A ∪ B) = c (A ∪ B) := c.closure_sup_closure_left A B

/-- Relative `c`-independence over `c B` is equivalent to relative `c`-independence over `B`. -/
theorem isIndependentOver_closure_left_iff {c : ClosureOperator (Set α)} {B I : Set α} :
    c.IsIndependentOver (c B) I ↔ c.IsIndependentOver B I := by
  simp only [isIndependentOver_iff, closure_union_closure_left]

/-- Being a `c`-basis of `X` over `c B` is equivalent to being a `c`-basis of `X` over `B`. -/
theorem isBasisOver_closure_left_iff {c : ClosureOperator (Set α)} {B X I : Set α} :
    c.IsBasisOver (c B) X I ↔ c.IsBasisOver B X I := by
  simp only [isBasisOver_iff, isIndependentOver_closure_left_iff, closure_union_closure_left]

/-! ### Conjugation by order isomorphisms and set bijections -/

private lemma conjBy_toOrderIsoSet_apply (c : ClosureOperator (Set α)) (f : α ≃ β) (S : Set β) :
    c.conjBy f.toOrderIsoSet S = f '' c (f.symm '' S) := rfl

private lemma orderIso_singleton (e : Set α ≃o Set β) (x : α) : ∃ y : β, e {x} = {y} := by
  have hne : (e {x}).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
    singleton_ne_empty x (e.injective (hemp.trans (map_bot e).symm))
  obtain ⟨y, hy⟩ := hne
  have hsub : e.symm {y} ⊆ {x} := e.symm_apply_le.mpr (singleton_subset_iff.mpr hy)
  have hne' : (e.symm {y}).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
    singleton_ne_empty y (e.symm.injective (hemp.trans (map_bot e.symm).symm))
  exact ⟨y, e.eq_symm_apply.mp ((subset_singleton_iff_eq.mp hsub).resolve_left hne'.ne_empty).symm⟩

private noncomputable def equivOfOrderIsoSet (e : Set α ≃o Set β) : α ≃ β where
  toFun x := (orderIso_singleton e x).choose
  invFun y := (orderIso_singleton e.symm y).choose
  left_inv x := singleton_injective <|
    (orderIso_singleton e.symm (orderIso_singleton e x).choose).choose_spec.symm.trans
      ((congrArg e.symm (orderIso_singleton e x).choose_spec.symm).trans (e.symm_apply_apply {x}))
  right_inv y := singleton_injective <|
    (orderIso_singleton e (orderIso_singleton e.symm y).choose).choose_spec.symm.trans
      ((congrArg e (orderIso_singleton e.symm y).choose_spec.symm).trans (e.apply_symm_apply {y}))

private lemma eq_toOrderIsoSet (e : Set α ≃o Set β) : e = (equivOfOrderIsoSet e).toOrderIsoSet := by
  ext S y
  have hy : e.symm {y} = {(equivOfOrderIsoSet e).symm y} :=
    (orderIso_singleton e.symm y).choose_spec
  rw [← singleton_subset_iff, ← e.symm_apply_le, hy, singleton_subset_iff]; simp

/-- Conjugating a finitary closure operator by `e : Set α ≃o Set β` preserves finite character. -/
theorem IsFinitary.conjBy {c : ClosureOperator (Set α)} (hc : c.IsFinitary)
    (e : Set α ≃o Set β) : (c.conjBy e).IsFinitary := by
  rw [eq_toOrderIsoSet e]
  set f := equivOfOrderIsoSet e
  intro B y hy
  rw [conjBy_toOrderIsoSet_apply] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨A₀, hA₀_sub, hA₀_fin, hx₀⟩ := hc (f.symm '' B) hx
  refine ⟨f '' A₀, ?_, hA₀_fin.image f, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hA₀_sub ha
    simpa using hb
  · rw [conjBy_toOrderIsoSet_apply, f.symm_image_image]
    exact ⟨x, hx₀, rfl⟩

/-- Equivalence of finite character under conjugation by `e : Set α ≃o Set β`. -/
theorem isFinitary_conjBy_iff {c : ClosureOperator (Set α)} (e : Set α ≃o Set β) :
    (c.conjBy e).IsFinitary ↔ c.IsFinitary :=
  ⟨fun h ↦ by simpa only [← ClosureOperator.conjBy_trans, e.self_trans_symm,
      ClosureOperator.conjBy_refl] using h.conjBy e.symm, fun h ↦ h.conjBy e⟩

/-- Conjugating by `e : Set α ≃o Set β` preserves the Steinitz exchange property. -/
theorem HasSteinitzExchange.conjBy {c : ClosureOperator (Set α)} (hc : c.HasSteinitzExchange)
    (e : Set α ≃o Set β) : (c.conjBy e).HasSteinitzExchange := by
  rw [eq_toOrderIsoSet e]
  set f := equivOfOrderIsoSet e
  intro B x y ⟨hxy, hxB⟩
  rw [conjBy_toOrderIsoSet_apply] at hxy hxB ⊢
  obtain ⟨x', hx', rfl⟩ := hxy
  have hsymm : ∀ z : β, f.symm '' (B ∪ {z}) = (f.symm '' B) ∪ {f.symm z} := fun z ↦ by
    rw [image_union, image_singleton]
  have hx'_in : x' ∈ c ((f.symm '' B) ∪ {f.symm y}) \ c (f.symm '' B) :=
    ⟨hsymm y ▸ hx', fun h ↦ hxB ⟨x', h, rfl⟩⟩
  refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
  rw [hsymm (f x'), f.symm_apply_apply]
  exact hc (f.symm '' B) hx'_in

/-- Equivalence of Steinitz exchange under conjugation by `e : Set α ≃o Set β`. -/
theorem hasSteinitzExchange_conjBy_iff {c : ClosureOperator (Set α)} (e : Set α ≃o Set β) :
    (c.conjBy e).HasSteinitzExchange ↔ c.HasSteinitzExchange :=
  ⟨fun h ↦ by simpa only [← ClosureOperator.conjBy_trans, e.self_trans_symm,
      ClosureOperator.conjBy_refl] using h.conjBy e.symm, fun h ↦ h.conjBy e⟩

/-- Conjugating a pregeometry by `e : Set α ≃o Set β` yields a pregeometry. -/
theorem IsPregeometry.conjBy {c : ClosureOperator (Set α)} (hc : c.IsPregeometry)
    (e : Set α ≃o Set β) : (c.conjBy e).IsPregeometry :=
  ⟨hc.isFinitary.conjBy e, hc.hasSteinitzExchange.conjBy e⟩

/-- Equivalence of `IsPregeometry` under conjugation by `e : Set α ≃o Set β`. -/
theorem isPregeometry_conjBy_iff {c : ClosureOperator (Set α)} (e : Set α ≃o Set β) :
    (c.conjBy e).IsPregeometry ↔ c.IsPregeometry := by
  rw [isPregeometry_iff, isPregeometry_iff, isFinitary_conjBy_iff, hasSteinitzExchange_conjBy_iff]

/-- Invariance of relative independence under conjugation by `e : Set α ≃o Set β`. -/
theorem isIndependentOver_conjBy_iff (c : ClosureOperator (Set α)) (e : Set α ≃o Set β)
    {B I : Set α} :
    (c.conjBy e).IsIndependentOver (e B) (e I) ↔ c.IsIndependentOver B I := by
  rw [eq_toOrderIsoSet e]
  set f := equivOfOrderIsoSet e
  change (c.conjBy f.toOrderIsoSet).IsIndependentOver (f '' B) (f '' I) ↔ c.IsIndependentOver B I
  have hset : ∀ x : α, f.symm '' (f '' B ∪ (f '' I \ {f x})) = B ∪ (I \ {x}) := fun x ↦ by
    ext z; simp
  refine ⟨fun h x hx hx_cl ↦ ?_, fun h _ hy hy_cl ↦ ?_⟩
  · refine h.notMem_closure ⟨x, hx, rfl⟩ ?_
    rw [conjBy_toOrderIsoSet_apply, hset x]
    exact ⟨x, hx_cl, rfl⟩
  · rcases hy with ⟨x, hx, rfl⟩
    rw [conjBy_toOrderIsoSet_apply, hset x] at hy_cl
    rcases hy_cl with ⟨z, hz, hzx⟩
    exact h.notMem_closure hx (f.injective hzx ▸ hz)

/-- Invariance of relative bases under conjugation by `e : Set α ≃o Set β`. -/
theorem isBasisOver_conjBy_iff (c : ClosureOperator (Set α)) (e : Set α ≃o Set β) {B X I : Set α} :
    (c.conjBy e).IsBasisOver (e B) (e X) (e I) ↔ c.IsBasisOver B X I := by
  have hcl : (c.conjBy e) (e B ∪ e I) = e (c (B ∪ I)) := by
    rw [show e B ∪ e I = e (B ∪ I) from (map_sup e B I).symm]; simp [ClosureOperator.conjBy_apply]
  simp only [isBasisOver_iff, c.isIndependentOver_conjBy_iff e, hcl, map_le_map_iff]

/-- Invariance of relative independence along `e : α ≃ β` via `e.toOrderIsoSet` (`e.setCongr`). -/
theorem isIndependentOver_conjBy_toOrderIsoSet_iff (c : ClosureOperator (Set α)) (e : α ≃ β)
    {B I : Set α} :
    (c.conjBy e.toOrderIsoSet).IsIndependentOver (e '' B) (e '' I) ↔ c.IsIndependentOver B I :=
  c.isIndependentOver_conjBy_iff e.toOrderIsoSet

/-- Invariance of relative bases along `e : α ≃ β` via `e.toOrderIsoSet` (`e.setCongr`). -/
theorem isBasisOver_conjBy_toOrderIsoSet_iff (c : ClosureOperator (Set α)) (e : α ≃ β)
    {B X I : Set α} :
    (c.conjBy e.toOrderIsoSet).IsBasisOver (e '' B) (e '' X) (e '' I) ↔ c.IsBasisOver B X I :=
  c.isBasisOver_conjBy_iff e.toOrderIsoSet

/-- Bijection between pregeometries on `α` and `β` induced by `e : α ≃ β` via `e.toOrderIsoSet`. -/
def pregeometryCongr (e : α ≃ β) :
    {c : ClosureOperator (Set α) // c.IsPregeometry} ≃
      {c : ClosureOperator (Set β) // c.IsPregeometry} where
  toFun c := ⟨c.1.conjBy e.toOrderIsoSet, c.2.conjBy e.toOrderIsoSet⟩
  invFun c := ⟨c.1.conjBy e.symm.toOrderIsoSet, c.2.conjBy e.symm.toOrderIsoSet⟩
  left_inv c := Subtype.ext ((OrderIso.equivClosureOperator e.toOrderIsoSet).left_inv c.1)
  right_inv c := Subtype.ext ((OrderIso.equivClosureOperator e.toOrderIsoSet).right_inv c.1)

/-- Action of `pregeometryCongr e` on a pregeometry on `α`. -/
@[simp] theorem pregeometryCongr_apply (e : α ≃ β)
    (c : {c : ClosureOperator (Set α) // c.IsPregeometry}) :
    pregeometryCongr e c = ⟨c.1.conjBy e.toOrderIsoSet, c.2.conjBy e.toOrderIsoSet⟩ := rfl

/-- Action of `(pregeometryCongr e).symm` on a pregeometry on `β`. -/
@[simp] theorem pregeometryCongr_symm_apply (e : α ≃ β)
    (c : {c : ClosureOperator (Set β) // c.IsPregeometry}) :
    (pregeometryCongr e).symm c =
      ⟨c.1.conjBy e.symm.toOrderIsoSet, c.2.conjBy e.symm.toOrderIsoSet⟩ := rfl

end CoreDefs

/-! ### Independence calculus, Zorn basis extension, and Steinitz basis equicardinality -/

section IndependenceAndExchange

variable {α : Type*}

/-- Any set `I` that is `c`-independent over `B` is disjoint from `c B`. -/
theorem IsIndependentOver.disjoint_closure_base {c : ClosureOperator (Set α)} {B I : Set α}
    (hI : c.IsIndependentOver B I) : Disjoint I (c B) :=
  disjoint_left.mpr fun _ hxI hxB ↦ hI.notMem_closure hxI (c.monotone subset_union_left hxB)

/-- The empty set `∅` is `c`-independent over any parameter set `B`. -/
theorem isIndependentOver_empty (c : ClosureOperator (Set α)) (B : Set α) :
    c.IsIndependentOver B ∅ := by rintro _ ⟨⟩

/-- A singleton `{x}` is `c`-independent over `B` if and only if `x ∉ c B`. -/
theorem isIndependentOver_singleton_iff {c : ClosureOperator (Set α)} {B : Set α} {x : α} :
    c.IsIndependentOver B {x} ↔ x ∉ c B := by simp [isIndependentOver_iff]

/-- Every subset `I₀ ⊆ I` of a `B`-independent set `I` is `c`-independent over `B`. -/
theorem IsIndependentOver.mono {c : ClosureOperator (Set α)} {B I₀ I : Set α}
    (hI : c.IsIndependentOver B I) (hsub : I₀ ⊆ I) : c.IsIndependentOver B I₀ :=
  fun _ hx hx_cl ↦ hI.notMem_closure (hsub hx)
    (c.monotone (union_subset_union_right B (sdiff_subset_sdiff_left hsub)) hx_cl)

/-- If `I` is `c`-independent over `B` and `B' ⊆ B`, then `I` is `c`-independent over `B'`. -/
theorem IsIndependentOver.antitone_base {c : ClosureOperator (Set α)} {B' B I : Set α}
    (hI : c.IsIndependentOver B I) (hB : B' ⊆ B) : c.IsIndependentOver B' I :=
  fun _ hx hx_cl ↦ hI.notMem_closure hx (c.monotone (union_subset_union_left _ hB) hx_cl)

/-- Finite character of relative independence (`Finset` form) for a finitary closure operator. -/
theorem IsFinitary.isIndependentOver_iff_finset {c : ClosureOperator (Set α)}
    (hfin : c.IsFinitary) {B I : Set α} :
    c.IsIndependentOver B I ↔
      ∀ I₀ : Finset α, (I₀ : Set α) ⊆ I → c.IsIndependentOver B (I₀ : Set α) := by
  refine ⟨fun hI I₀ hI₀ ↦ hI.mono hI₀, fun h x hx hx_cl ↦ ?_⟩
  classical
  obtain ⟨A₀, hA₀, hA₀_fin, hx₀⟩ := hfin (B ∪ (I \ {x})) hx_cl
  let I₀ : Finset α := insert x (hA₀_fin.toFinset.filter (· ∈ I))
  have hI₀_sub : (I₀ : Set α) ⊆ I := fun y hy ↦
    (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hx) fun h ↦ (Finset.mem_filter.mp h).2
  have hsub : A₀ ⊆ B ∪ ((I₀ : Set α) \ {x}) := fun y hy ↦ (hA₀ hy).elim Or.inl fun ⟨hyI, hyx⟩ ↦
    Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA₀_fin.mem_toFinset.mpr hy, hyI⟩),
      hyx⟩
  exact h I₀ hI₀_sub x (Finset.mem_insert_self x _) (c.monotone hsub hx₀)

/-- Finite character of relative independence (`Set.Finite` form). -/
theorem IsFinitary.isIndependentOver_iff_finite {c : ClosureOperator (Set α)}
    (hfin : c.IsFinitary) {B I : Set α} :
    c.IsIndependentOver B I ↔ ∀ I₀ : Set α, I₀ ⊆ I → I₀.Finite → c.IsIndependentOver B I₀ :=
  ⟨fun hI _ hsub _ ↦ hI.mono hsub,
   fun h ↦ hfin.isIndependentOver_iff_finset.mpr fun I₀ hI₀ ↦ h I₀ hI₀ I₀.finite_toSet⟩

/-- For a finitary closure operator `c`, the union `⋃₀ C` of any chain `C` of `B`-independent sets
is `c`-independent over `B`. -/
theorem IsFinitary.isIndependentOver_sUnion_of_isChain {c : ClosureOperator (Set α)}
    (hfin : c.IsFinitary) {B : Set α} {C : Set (Set α)}
    (hchain : IsChain (· ⊆ ·) C) (hC : ∀ I ∈ C, c.IsIndependentOver B I) :
    c.IsIndependentOver B (⋃₀ C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simpa only [sUnion_empty] using c.isIndependentOver_empty B
  · rw [hfin.isIndependentOver_iff_finset]
    intro I₀ hI₀
    have hex : ∃ U ∈ C, (I₀ : Set α) ⊆ U := by
      classical
      induction I₀ using Finset.induction_on with
      | empty => exact let ⟨U, hU⟩ := hne; ⟨U, hU, by simp⟩
      | insert a s _ ih =>
        obtain ⟨U₁, hU₁C, haU₁⟩ := mem_sUnion.mp (hI₀ (Finset.mem_insert_self a s))
        obtain ⟨U₂, hU₂C, hsU₂⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert a s)).trans hI₀)
        obtain ⟨U, hUC, hU₁U, hU₂U⟩ := hchain.directedOn U₁ hU₁C U₂ hU₂C
        refine ⟨U, hUC, ?_⟩
        rw [Finset.coe_insert, insert_subset_iff]
        exact ⟨hU₁U haU₁, hsU₂.trans hU₂U⟩
    obtain ⟨U, hUC, hI₀U⟩ := hex
    exact (hC U hUC).mono hI₀U

/-- Single-element extension under Steinitz exchange (`∪ {x}` form). -/
theorem IsIndependentOver.union_singleton {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) {B I : Set α} {x : α}
    (hI : c.IsIndependentOver B I) (hx : x ∉ c (B ∪ I)) :
    c.IsIndependentOver B (I ∪ {x}) := by
  intro y hy hy_cl
  by_cases hyx : y = x
  · subst hyx
    have hsub : (I ∪ {y}) \ {y} ⊆ I := fun _ hz ↦ hz.1.resolve_right hz.2
    exact hx (c.monotone (union_subset_union_right B hsub) hy_cl)
  · have hyI : y ∈ I := hy.resolve_right hyx
    have hdiff : B ∪ ((I ∪ {x}) \ {y}) ⊆ (B ∪ (I \ {y})) ∪ {x} := by
      rintro z (hzB | ⟨hzI | rfl, hzy⟩)
      exacts [Or.inl (Or.inl hzB), Or.inl (Or.inr ⟨hzI, hzy⟩), Or.inr rfl]
    have hx_ex := hexc (B ∪ (I \ {y})) ⟨c.monotone hdiff hy_cl, hI.notMem_closure hyI⟩
    refine hx (c.monotone ?_ hx_ex)
    rintro z ((hzB | ⟨hzI, _⟩) | rfl)
    exacts [Or.inl hzB, Or.inr hzI, Or.inr hyI]

/-- Single-element extension under Steinitz exchange (`insert` form). -/
theorem IsIndependentOver.insert {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) {B I : Set α} {x : α}
    (hI : c.IsIndependentOver B I) (hx : x ∉ c (B ∪ I)) :
    c.IsIndependentOver B (Insert.insert x I) :=
  Set.union_singleton.symm ▸ hI.union_singleton hexc hx

/-- Minimal-spanning characterization of relative bases: `I` is a `c`-basis of `X` over `B` if and
only if `I` is minimal among subsets `J ⊆ X` satisfying `X ⊆ c (B ∪ J)`. -/
theorem isBasisOver_iff_minimal_subset_closure {c : ClosureOperator (Set α)} {B X I : Set α} :
    c.IsBasisOver B X I ↔ Minimal (fun J : Set α ↦ J ⊆ X ∧ X ⊆ c (B ∪ J)) I := by
  refine ⟨fun h ↦ ⟨⟨h.subset, h.subset_closure⟩, fun J ⟨_, hJcl⟩ hJI x hxI ↦ ?_⟩,
    fun h ↦ ⟨h.prop.1, fun x hxI hx_cl ↦ ?_, h.prop.2⟩⟩
  · by_contra hxJ
    exact h.isIndependentOver.notMem_closure hxI
      (c.monotone (union_subset_union_right B (subset_sdiff_singleton hJI hxJ))
        (hJcl (h.subset hxI)))
  · have hBI : B ∪ I ⊆ c (B ∪ (I \ {x})) := by
      rintro y (hyB | hyI)
      · exact c.le_closure _ (Or.inl hyB)
      · by_cases hyx : y = x
        · exact hyx ▸ hx_cl
        · exact c.le_closure _ (Or.inr ⟨hyI, hyx⟩)
    have hX_cl : X ⊆ c (B ∪ (I \ {x})) :=
      h.prop.2.trans (by simpa only [c.idempotent] using c.monotone hBI)
    exact (h.le_of_le ⟨sdiff_subset.trans h.prop.1, hX_cl⟩ sdiff_subset hxI).2 rfl

/-- Maximal-independent characterization of relative bases under Steinitz exchange. -/
theorem HasSteinitzExchange.isBasisOver_iff_maximal_isIndependentOver
    {c : ClosureOperator (Set α)} (hexc : c.HasSteinitzExchange) {B X I : Set α} :
    c.IsBasisOver B X I ↔ Maximal (fun J : Set α ↦ J ⊆ X ∧ c.IsIndependentOver B J) I := by
  refine ⟨fun h ↦ ⟨⟨h.subset, h.isIndependentOver⟩, fun J ⟨hJX, hJind⟩ hIJ x hxJ ↦ ?_⟩,
    fun h ↦ ⟨h.prop.1, h.prop.2, fun x hxX ↦ ?_⟩⟩
  · by_contra hxI
    exact hJind.notMem_closure hxJ
      (c.monotone (union_subset_union_right B (subset_sdiff_singleton hIJ hxI))
        (h.subset_closure (hJX hxJ)))
  · by_contra hx_cl
    have h_ins : insert x I ⊆ X ∧ c.IsIndependentOver B (insert x I) :=
      ⟨insert_subset hxX h.prop.1, h.prop.2.insert hexc hx_cl⟩
    exact hx_cl (c.le_closure (B ∪ I) (Or.inr (h.le_of_ge h_ins (subset_insert x I)
      (mem_insert x I))))

/-- Maximal-independent characterization of relative bases in a pregeometry. -/
theorem IsPregeometry.isBasisOver_iff_maximal_isIndependentOver
    {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) {B X I : Set α} :
    c.IsBasisOver B X I ↔ Maximal (fun J : Set α ↦ J ⊆ X ∧ c.IsIndependentOver B J) I :=
  hc.hasSteinitzExchange.isBasisOver_iff_maximal_isIndependentOver

/-- **Zorn Relative Basis Extension**: in a pregeometry, every `B`-independent subset `I₀ ⊆ X`
extends to a `c`-basis `I` of `X` over `B` satisfying `I₀ ⊆ I`. -/
theorem IsPregeometry.exists_isBasisOver_superset {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {B X I₀ : Set α} (hI₀X : I₀ ⊆ X)
    (hI₀ : c.IsIndependentOver B I₀) : ∃ I : Set α, I₀ ⊆ I ∧ c.IsBasisOver B X I := by
  obtain ⟨I, hI₀I, hmax⟩ :=
    zorn_subset_nonempty {J : Set α | J ⊆ X ∧ c.IsIndependentOver B J}
      (fun C hC hchain _ ↦ ⟨⋃₀ C, ⟨sUnion_subset fun J hJ ↦ (hC hJ).1,
        hc.isFinitary.isIndependentOver_sUnion_of_isChain hchain fun J hJ ↦ (hC hJ).2⟩,
        fun _ ↦ subset_sUnion_of_mem⟩) I₀ ⟨hI₀X, hI₀⟩
  exact ⟨I, hI₀I, hc.isBasisOver_iff_maximal_isIndependentOver.mpr hmax⟩

/-- In a pregeometry, every subset `X` admits a `c`-basis over every parameter set `B`. -/
theorem IsPregeometry.exists_isBasisOver {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (B X : Set α) : ∃ I : Set α, c.IsBasisOver B X I :=
  let ⟨I, _, hI⟩ := hc.exists_isBasisOver_superset (empty_subset X) (c.isIndependentOver_empty B)
  ⟨I, hI⟩

/-- Under Steinitz exchange, adjoining a finite set `J : Finset α` that is `c`-independent over
`B ∪ I` to a `B`-independent set `I` yields a `B`-independent set `I ∪ ↑J`. -/
theorem HasSteinitzExchange.isIndependentOver_union_finset {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) {B I : Set α} (J : Finset α)
    (hI : c.IsIndependentOver B I) (hJ : c.IsIndependentOver (B ∪ I) (J : Set α)) :
    c.IsIndependentOver B (I ∪ (J : Set α)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using hI
  | insert a s ha ih =>
    have hIs := ih (hJ.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
    have ha_not_cl : a ∉ c (B ∪ (I ∪ (s : Set α))) := fun ha_cl ↦
      hJ.notMem_closure (Finset.mem_coe.mpr (Finset.mem_insert_self a s)) (c.monotone (by
        rintro z (hzB | hzI | hzs)
        exacts [Or.inl (Or.inl hzB), Or.inl (Or.inr hzI),
          Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hzs),
            fun hza ↦ ha (hza ▸ hzs)⟩]) ha_cl)
    have h_eq : (I ∪ (s : Set α)) ∪ {a} = I ∪ (Insert.insert a s : Finset α) := by
      ext; simp [or_comm]
    exact h_eq ▸ hIs.union_singleton hexc ha_not_cl

/-- Transitivity of relative independence in a pregeometry: if `I` is `c`-independent over `B` and
`J` is `c`-independent over `B ∪ I`, then `I ∪ J` is `c`-independent over `B`. -/
theorem IsPregeometry.isIndependentOver_union {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {B I J : Set α}
    (hI : c.IsIndependentOver B I) (hJ : c.IsIndependentOver (B ∪ I) J) :
    c.IsIndependentOver B (I ∪ J) := by
  rw [hc.isFinitary.isIndependentOver_iff_finset]
  intro K hK
  classical
  let J₀ : Finset α := K.filter (· ∈ J)
  have hJ₀ : (J₀ : Set α) ⊆ J := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hK_sub : (K : Set α) ⊆ I ∪ (J₀ : Set α) := fun x hxK ↦
    (hK hxK).elim Or.inl fun hxJ ↦ Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxK, hxJ⟩))
  exact (hc.hasSteinitzExchange.isIndependentOver_union_finset J₀ hI (hJ.mono hJ₀)).mono hK_sub

/-- Disjoint-union transitivity of relative independence in a pregeometry. -/
theorem IsPregeometry.isIndependentOver_union_iff {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {B I J : Set α} (hdisj : Disjoint I J) :
    c.IsIndependentOver B (I ∪ J) ↔
      c.IsIndependentOver B I ∧ c.IsIndependentOver (B ∪ I) J := by
  refine ⟨fun h ↦ ⟨h.mono subset_union_left, fun x hxJ hx_cl ↦ ?_⟩,
    fun ⟨hI, hJ⟩ ↦ hc.isIndependentOver_union hI hJ⟩
  have hxI : x ∉ I := disjoint_right.mp hdisj hxJ
  refine h.notMem_closure (Or.inr hxJ) (c.monotone ?_ hx_cl)
  rintro z ((hzB | hzI) | ⟨hzJ, hzx⟩)
  exacts [Or.inl hzB, Or.inr ⟨Or.inl hzI, fun hzx ↦ hxI (hzx ▸ hzI)⟩, Or.inr ⟨Or.inr hzJ, hzx⟩]

/-- Exchange step for relative independence: if `I` is `c`-independent over `B`, `I ⊆ c (B ∪ S)`,
and `x ∈ I`, then there exists `s ∈ S` such that `s ∉ c (B ∪ (I \ {x}))`. -/
theorem IsIndependentOver.exists_mem_notMem_closure_diff {c : ClosureOperator (Set α)}
    {B I S : Set α} {x : α} (hI : c.IsIndependentOver B I) (hIS : I ⊆ c (B ∪ S)) (hx : x ∈ I) :
    ∃ s ∈ S, s ∉ c (B ∪ (I \ {x})) := by
  by_contra! hS_sub
  have hBS : B ∪ S ⊆ c (B ∪ (I \ {x})) :=
    union_subset (subset_union_left.trans (c.le_closure _)) hS_sub
  exact hI.notMem_closure hx (by simpa only [c.idempotent] using c.monotone hBS (hIS hx))

private lemma card_le_card_of_sdiff_card_le [DecidableEq α]
    {c : ClosureOperator (Set α)} (hexc : c.HasSteinitzExchange) {B : Set α} (S : Finset α) :
    ∀ (n : ℕ) (I : Finset α), (I \ S).card ≤ n →
      c.IsIndependentOver B (I : Set α) → (I : Set α) ⊆ c (B ∪ (S : Set α)) → I.card ≤ S.card
  | 0, I, hn, _, _ =>
    Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)))
  | n + 1, I, hn, hI, hIS => by
    by_cases hempty : (I \ S) = ∅
    · exact Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
      obtain ⟨s, hsS, hs_not_cl⟩ : ∃ s ∈ S, s ∉ c (B ∪ (I.erase x : Set α)) := by
        simpa only [Finset.mem_coe, Finset.coe_erase] using
          hI.exists_mem_notMem_closure_diff hIS (Finset.mem_coe.mpr hxI)
      have hs_not_erase : s ∉ I.erase x := fun hs_in ↦ hs_not_cl (c.le_closure _ (Or.inr hs_in))
      let I' : Finset α := insert s (I.erase x)
      have hI'_ind : c.IsIndependentOver B (I' : Set α) := by
        rw [Finset.coe_insert]
        exact (hI.mono (Finset.coe_subset.mpr (Finset.erase_subset x I))).insert hexc hs_not_cl
      have hI'_sub : (I' : Set α) ⊆ c (B ∪ (S : Set α)) := by
        rw [Finset.coe_insert, insert_subset_iff]
        exact ⟨c.le_closure _ (Or.inr hsS),
          (Finset.coe_subset.mpr (Finset.erase_subset x I)).trans hIS⟩
      have hI'_sdiff : I' \ S ⊆ (I \ S).erase x := fun z hz ↦ by
        obtain ⟨hzI', hzS⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_insert.mp hzI' with rfl | hz_er
        · exact (hzS hsS).elim
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz_er).1,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hz_er).2, hzS⟩⟩
      have hcard_sdiff : (I' \ S).card ≤ n :=
        (Finset.card_le_card hI'_sdiff).trans
          ((Finset.card_erase_of_mem hx).trans_le (Nat.sub_le_of_le_add hn))
      have hcard_eq : I'.card = I.card := by
        rw [Finset.card_insert_of_notMem hs_not_erase, Finset.card_erase_add_one hxI]
      exact hcard_eq ▸ card_le_card_of_sdiff_card_le hexc S n I' hcard_sdiff hI'_ind hI'_sub

/-- **Steinitz Replacement Bound** (`Finset` form): if `c` satisfies Steinitz exchange and
`I, S : Finset α` satisfy `c.IsIndependentOver B ↑I` and `↑I ⊆ c (B ∪ ↑S)`, then
`I.card ≤ S.card`. -/
theorem HasSteinitzExchange.card_le_card_of_isIndependentOver_of_subset_closure
    {c : ClosureOperator (Set α)} (hexc : c.HasSteinitzExchange) {B : Set α} {I S : Finset α}
    (hI : c.IsIndependentOver B (I : Set α)) (hIS : (I : Set α) ⊆ c (B ∪ (S : Set α))) :
    I.card ≤ S.card := by
  classical
  exact card_le_card_of_sdiff_card_le hexc S (I \ S).card I le_rfl hI hIS

/-- **Steinitz Finite Basis Equicardinality** (`Finset` form): if `c` satisfies Steinitz exchange
and `I₁, I₂ : Finset α` are two finite `c`-bases of `X` over `B`, then `I₁.card = I₂.card`. -/
theorem HasSteinitzExchange.card_eq_card_of_isBasisOver
    {c : ClosureOperator (Set α)} (hexc : c.HasSteinitzExchange) {B X : Set α} {I₁ I₂ : Finset α}
    (h₁ : c.IsBasisOver B X (I₁ : Set α)) (h₂ : c.IsBasisOver B X (I₂ : Set α)) :
    I₁.card = I₂.card :=
  le_antisymm
    (hexc.card_le_card_of_isIndependentOver_of_subset_closure h₁.isIndependentOver
      (h₁.subset.trans h₂.subset_closure))
    (hexc.card_le_card_of_isIndependentOver_of_subset_closure h₂.isIndependentOver
      (h₂.subset.trans h₁.subset_closure))

/-- **Steinitz Replacement Bound** (`Set.ncard` form) for finite subsets `I, S : Set α`. -/
theorem HasSteinitzExchange.ncard_le_ncard_of_isIndependentOver_of_subset_closure
    {c : ClosureOperator (Set α)} (hexc : c.HasSteinitzExchange) {B I S : Set α}
    (hI_fin : I.Finite) (hS_fin : S.Finite) (hI : c.IsIndependentOver B I)
    (hIS : I ⊆ c (B ∪ S)) : I.ncard ≤ S.ncard := by
  rw [Set.ncard_eq_toFinset_card I hI_fin, Set.ncard_eq_toFinset_card S hS_fin]
  exact hexc.card_le_card_of_isIndependentOver_of_subset_closure
    (by simpa using hI) (by simpa using hIS)

/-- **Steinitz Finite Basis Equicardinality** (`Set.ncard` form) for finite `c`-bases `I₁, I₂`. -/
theorem HasSteinitzExchange.ncard_eq_ncard_of_isBasisOver
    {c : ClosureOperator (Set α)} (hexc : c.HasSteinitzExchange) {B X I₁ I₂ : Set α}
    (h₁_fin : I₁.Finite) (h₂_fin : I₂.Finite) (h₁ : c.IsBasisOver B X I₁)
    (h₂ : c.IsBasisOver B X I₂) : I₁.ncard = I₂.ncard :=
  le_antisymm
    (hexc.ncard_le_ncard_of_isIndependentOver_of_subset_closure h₁_fin h₂_fin h₁.isIndependentOver
      (h₁.subset.trans h₂.subset_closure))
    (hexc.ncard_le_ncard_of_isIndependentOver_of_subset_closure h₂_fin h₁_fin h₂.isIndependentOver
      (h₂.subset.trans h₁.subset_closure))

/-! ### Equivalence between pregeometries and finitary matroids -/

/-- Finitary matroid on ground set `Set.univ` induced by a pregeometry `c` localized over a base
parameter set `B`, whose independent sets are `c.IsIndependentOver B`. -/
noncomputable def IsPregeometry.matroidOver {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (B : Set α) : Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment
    (E := univ)
    (Indep := c.IsIndependentOver B)
    (indep_empty := c.isIndependentOver_empty B)
    (indep_subset := fun _ _ hJ hIJ ↦ hJ.mono hIJ)
    (indep_aug := fun I J hI hIfin hJ hJfin hlt ↦ by
      have hnot_sub : ¬ J ⊆ c (B ∪ I) := fun hsub ↦
        hlt.not_ge (hc.hasSteinitzExchange.ncard_le_ncard_of_isIndependentOver_of_subset_closure
          hJfin hIfin hJ hsub)
      obtain ⟨e, heJ, he_cl⟩ := not_subset.mp hnot_sub
      exact ⟨e, heJ, fun heI ↦ he_cl (c.le_closure _ (Or.inr heI)),
        hI.insert hc.hasSteinitzExchange he_cl⟩)
    (indep_compact := fun I h ↦
      hc.isFinitary.isIndependentOver_iff_finset.mpr fun I₀ hI₀ ↦ h I₀ hI₀ I₀.finite_toSet)
    (subset_ground := fun _ _ ↦ subset_univ _)).matroid

namespace IsPregeometry

/-- The matroid `hc.matroidOver B` associated to a pregeometry `c` over `B` is finitary. -/
instance instFinitaryMatroidOver {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (B : Set α) : (hc.matroidOver B).Finitary where
  indep_of_forall_finite _ h := hc.isFinitary.isIndependentOver_iff_finite.mpr h

end IsPregeometry

/-- The ground set of `hc.matroidOver B` is `Set.univ`. -/
@[simp] theorem IsPregeometry.matroidOver_ground {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (B : Set α) : (hc.matroidOver B).E = univ := rfl

/-- A set `I` is independent in `hc.matroidOver B` if and only if `c.IsIndependentOver B I`. -/
@[simp, grind =] theorem IsPregeometry.matroidOver_indep_iff {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {B I : Set α} :
    (hc.matroidOver B).Indep I ↔ c.IsIndependentOver B I := Iff.rfl

/-- Matroid closure in `hc.matroidOver B` sends `X` to `c (B ∪ X)`. -/
@[simp] theorem IsPregeometry.matroidOver_closure_eq {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (B X : Set α) : (hc.matroidOver B).closure X = c (B ∪ X) := by
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver B X
  have hImat : (hc.matroidOver B).Indep I := hc.matroidOver_indep_iff.mpr hI.isIndependentOver
  have hI_cl : (hc.matroidOver B).closure I = c (B ∪ I) := by
    ext x
    rw [hImat.mem_closure_iff']
    simp only [matroidOver_ground, mem_univ, matroidOver_indep_iff, true_and]
    refine ⟨fun h ↦ by_contra fun hx_not ↦ hx_not
        (c.le_closure _ (Or.inr (h (hI.isIndependentOver.insert hc.hasSteinitzExchange hx_not)))),
      fun hx_cl h_ins ↦ by_contra fun hxI ↦ ?_⟩
    have hx_not := h_ins.notMem_closure (mem_insert x I)
    rw [insert_sdiff_self_of_notMem hxI] at hx_not
    exact hx_not hx_cl
  rw [← hI.closure_eq, ← hI_cl]
  refine Subset.antisymm ?_ ((hc.matroidOver B).closure_subset_closure hI.subset)
  simpa only [(hc.matroidOver B).closure_closure] using
    (hc.matroidOver B).closure_subset_closure (hI.subset_closure.trans hI_cl.symm.subset)

/-- A set `I` is a basis of `X` in `hc.matroidOver B` if and only if `c.IsBasisOver B X I`. -/
@[simp, grind =] theorem IsPregeometry.matroidOver_isBasis_iff {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {B X I : Set α} :
    (hc.matroidOver B).IsBasis I X ↔ c.IsBasisOver B X I := by
  rw [Matroid.isBasis_iff_indep_subset_closure, hc.matroidOver_indep_iff,
    hc.matroidOver_closure_eq, isBasisOver_iff]
  tauto

/-- Finitary matroid on ground set `Set.univ` associated to a pregeometry `c` over `∅`. -/
noncomputable def IsPregeometry.matroid {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) : Matroid α := hc.matroidOver ∅

/-- Definitional equality `hc.matroid = hc.matroidOver ∅`. -/
theorem IsPregeometry.matroid_def {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) :
    hc.matroid = hc.matroidOver ∅ := rfl

namespace IsPregeometry

/-- The matroid `hc.matroid` induced by a pregeometry `c` is finitary. -/
instance instFinitaryMatroid {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) : hc.matroid.Finitary := hc.instFinitaryMatroidOver ∅

end IsPregeometry

/-- The ground set of `hc.matroid` is `Set.univ`. -/
@[simp] theorem IsPregeometry.matroid_ground {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) : hc.matroid.E = univ := rfl

/-- A set `I` is independent in `hc.matroid` if and only if `c.IsIndependentOver ∅ I`. -/
@[simp, grind =] theorem IsPregeometry.matroid_indep_iff {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {I : Set α} :
    hc.matroid.Indep I ↔ c.IsIndependentOver ∅ I := hc.matroidOver_indep_iff

/-- A set `I` is a basis of `X` in `hc.matroid` if and only if `c.IsBasisOver ∅ X I`. -/
@[simp, grind =] theorem IsPregeometry.matroid_isBasis_iff {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {X I : Set α} :
    hc.matroid.IsBasis I X ↔ c.IsBasisOver ∅ X I := hc.matroidOver_isBasis_iff

/-- Matroid closure of `hc.matroid` agrees with `c` on every subset `X : Set α`. -/
@[simp] theorem IsPregeometry.matroid_closure_eq {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (X : Set α) : hc.matroid.closure X = c X := by
  simp [IsPregeometry.matroid]

end IndependenceAndExchange

end ClosureOperator

namespace Matroid

variable {α : Type*}

/-- Closure operator on `Set α` sending `X ↦ M.closure X` for a matroid `M : Matroid α` with ground
set `M.E = Set.univ`. -/
def toClosureOperator (M : Matroid α) (hE : M.E = univ) : ClosureOperator (Set α) :=
  ClosureOperator.mk' M.closure (fun _ _ h ↦ M.closure_subset_closure h)
    (fun X ↦ M.subset_closure X (hE.symm ▸ subset_univ X)) (fun X ↦ (M.closure_closure X).subset)

/-- The underlying function of `M.toClosureOperator hE` is `M.closure`. -/
theorem toClosureOperator_def (M : Matroid α) (hE : M.E = univ) :
    (M.toClosureOperator hE : Set α → Set α) = M.closure := rfl

/-- Evaluation of `M.toClosureOperator hE` at `X : Set α` is `M.closure X`. -/
@[simp, grind =] theorem toClosureOperator_apply (M : Matroid α) (hE : M.E = univ) (X : Set α) :
    M.toClosureOperator hE X = M.closure X := rfl

/-- For every matroid `M` with ground set `Set.univ`, `M.toClosureOperator hE` satisfies Steinitz
exchange. -/
theorem hasSteinitzExchange_toClosureOperator (M : Matroid α) (hE : M.E = univ) :
    (M.toClosureOperator hE).HasSteinitzExchange := by
  rw [ClosureOperator.hasSteinitzExchange_iff_insert]
  exact fun _ _ _ hxy ↦ (M.closure_exchange hxy).1

/-- For every finitary matroid `M` with ground set `Set.univ`, `M.toClosureOperator hE` has finite
character. -/
theorem isFinitary_toClosureOperator (M : Matroid α) [M.Finitary] (hE : M.E = univ) :
    (M.toClosureOperator hE).IsFinitary := fun _ _ hx ↦
  let ⟨I, hIA, hIfin, _, hxI⟩ := M.exists_mem_finite_closure_of_mem_closure hx
  ⟨I, hIA, hIfin, hxI⟩

/-- Every finitary matroid `M` on `Set.univ` induces a pregeometry `M.toClosureOperator hE`. -/
theorem isPregeometry_toClosureOperator (M : Matroid α) [M.Finitary] (hE : M.E = univ) :
    (M.toClosureOperator hE).IsPregeometry :=
  ⟨M.isFinitary_toClosureOperator hE, M.hasSteinitzExchange_toClosureOperator hE⟩

/-- Round-trip identity from finitary matroids on `Set.univ` to pregeometries and back: the matroid
induced by `M.isPregeometry_toClosureOperator hE` equals `M`. -/
@[simp] theorem matroid_isPregeometry_toClosureOperator (M : Matroid α) [M.Finitary]
    (hE : M.E = univ) : (M.isPregeometry_toClosureOperator hE).matroid = M :=
  Matroid.ext_closure fun X ↦ by simp

end Matroid

namespace ClosureOperator

section MatroidEquivAndSeparation

variable {α : Type*}

/-- Round-trip identity from pregeometries to finitary matroids and back: the closure operator of
`hc.matroid` equals `c`. -/
@[simp] theorem IsPregeometry.toClosureOperator_matroid {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) : hc.matroid.toClosureOperator hc.matroid_ground = c := by
  ext X x
  simp [hc.matroid_closure_eq]

/-- Mutually inverse bijection between pregeometries on `α` and finitary matroids on `α` with ground
set `Set.univ`, sending `⟨c, hc⟩` to `hc.matroid` and `⟨M, hE, hfin⟩` to
`M.toClosureOperator hE`. -/
noncomputable def pregeometryEquivFinitaryMatroid :
    {c : ClosureOperator (Set α) // c.IsPregeometry} ≃
      {M : Matroid α // M.E = Set.univ ∧ M.Finitary} where
  toFun c := ⟨c.2.matroid, c.2.matroid_ground, c.2.instFinitaryMatroid⟩
  invFun M := ⟨M.1.toClosureOperator M.2.1,
    @Matroid.isPregeometry_toClosureOperator α M.1 M.2.2 M.2.1⟩
  left_inv c := Subtype.ext c.2.toClosureOperator_matroid
  right_inv := fun ⟨M, hE, hfin⟩ ↦
    Subtype.ext (@Matroid.matroid_isPregeometry_toClosureOperator α M hfin hE)

/-- Action of `pregeometryEquivFinitaryMatroid` on a pregeometry. -/
@[simp] theorem pregeometryEquivFinitaryMatroid_apply
    (c : {c : ClosureOperator (Set α) // c.IsPregeometry}) :
    pregeometryEquivFinitaryMatroid c =
      ⟨c.2.matroid, c.2.matroid_ground, c.2.instFinitaryMatroid⟩ := rfl

/-- Action of `pregeometryEquivFinitaryMatroid.symm` on a finitary matroid on `Set.univ`. -/
@[simp] theorem pregeometryEquivFinitaryMatroid_symm_apply
    (M : {M : Matroid α // M.E = Set.univ ∧ M.Finitary}) :
    pregeometryEquivFinitaryMatroid.symm M =
      ⟨M.1.toClosureOperator M.2.1,
        @Matroid.isPregeometry_toClosureOperator α M.1 M.2.2 M.2.1⟩ := rfl

/-! ### Axiom separation and nontriviality witnesses -/

/-- The uniform rank-`1` closure operator `c_unif` on `Set α`, sending `∅` to `∅` and every
nonempty subset `A : Set α` to `Set.univ`. -/
def uniformClosure : ClosureOperator (Set α) :=
  ClosureOperator.mk' (fun A ↦ Set.ofPred fun _ : α ↦ A.Nonempty)
    (fun _ _ hAB _ hx ↦ hx.mono hAB) (fun _ x hx ↦ ⟨x, hx⟩) (fun _ _ ⟨_, hx⟩ ↦ hx)

/-- Definitional evaluation of `uniformClosure` on `A : Set α`. -/
theorem uniformClosure_def (A : Set α) :
    uniformClosure A = Set.ofPred fun _ : α ↦ A.Nonempty := rfl

/-- Membership in `uniformClosure A` holds if and only if `A.Nonempty`. -/
@[simp, grind =] theorem mem_uniformClosure_iff {x : α} {A : Set α} :
    x ∈ uniformClosure A ↔ A.Nonempty := Iff.rfl

/-- The uniform rank-`1` closure operator `uniformClosure` has finite character. -/
theorem isFinitary_uniformClosure : (uniformClosure (α := α)).IsFinitary :=
  fun _ _ ⟨y, hy⟩ ↦ ⟨{y}, singleton_subset_iff.mpr hy, finite_singleton y, singleton_nonempty y⟩

/-- The uniform rank-`1` closure operator `uniformClosure` satisfies Steinitz exchange. -/
theorem hasSteinitzExchange_uniformClosure : (uniformClosure (α := α)).HasSteinitzExchange :=
  fun _ x _ ⟨_, _⟩ ↦ union_nonempty.mpr (Or.inr (singleton_nonempty x))

/-- The uniform rank-`1` closure operator `uniformClosure` is a pregeometry on `α`. -/
theorem isPregeometry_uniformClosure : (uniformClosure (α := α)).IsPregeometry :=
  ⟨isFinitary_uniformClosure, hasSteinitzExchange_uniformClosure⟩

/-- On any nontrivial carrier `α`, `uniformClosure` differs from `ClosureOperator.id (Set α)`. -/
theorem uniformClosure_ne_id [Nontrivial α] : uniformClosure ≠ ClosureOperator.id (Set α) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  intro h_eq
  have hy : y ∈ uniformClosure {x} := singleton_nonempty x
  rw [h_eq] at hy
  exact hxy (mem_singleton_iff.mp hy).symm

/-- For every `x : α`, the singleton `{x}` is a `uniformClosure`-basis of `Set.univ` over `∅`. -/
theorem isBasisOver_uniformClosure_singleton (x : α) :
    (uniformClosure (α := α)).IsBasisOver ∅ Set.univ {x} :=
  ⟨subset_univ _, by simp [isIndependentOver_iff], fun _ _ ↦ ⟨x, Or.inr (mem_singleton x)⟩⟩

/-- On nontrivial `α`, `uniformClosure` admits singleton bases `{x} ≠ Set.univ` of `Set.univ`. -/
theorem exists_singleton_isBasisOver_uniformClosure [Nontrivial α] :
    ∃ x : α, ({x} : Set α) ≠ Set.univ ∧ (uniformClosure (α := α)).IsBasisOver ∅ Set.univ {x} :=
  let ⟨x, y, hxy⟩ := exists_pair_ne α
  ⟨x, fun h_eq ↦ hxy (mem_singleton_iff.mp (h_eq.symm ▸ mem_univ y)).symm,
    isBasisOver_uniformClosure_singleton x⟩

/-- Asymmetric closure operator `c_{a₀}` associated to `a₀ : α`:
`asymmetricClosure a₀ A = {x : α | x ∈ A ∨ a₀ ∈ A}`. -/
def asymmetricClosure (a₀ : α) : ClosureOperator (Set α) :=
  ClosureOperator.mk' (fun A ↦ {x : α | x ∈ A ∨ a₀ ∈ A})
    (fun _ _ hAB _ hx ↦ hx.elim (fun h ↦ Or.inl (hAB h)) (fun h ↦ Or.inr (hAB h)))
    (fun _ _ hx ↦ Or.inl hx)
    (fun _ _ hx ↦ hx.elim _root_.id (fun h ↦ h.elim Or.inr Or.inr))

/-- Definitional evaluation of `asymmetricClosure a₀` on `A : Set α`. -/
theorem asymmetricClosure_def (a₀ : α) (A : Set α) :
    asymmetricClosure a₀ A = {x : α | x ∈ A ∨ a₀ ∈ A} := rfl

/-- Membership `x ∈ asymmetricClosure a₀ A` holds if and only if `x ∈ A ∨ a₀ ∈ A`. -/
@[simp, grind =] theorem mem_asymmetricClosure_iff {a₀ x : α} {A : Set α} :
    x ∈ asymmetricClosure a₀ A ↔ x ∈ A ∨ a₀ ∈ A := Iff.rfl

/-- For every `a₀ : α`, `asymmetricClosure a₀` has finite character. -/
theorem isFinitary_asymmetricClosure (a₀ : α) : (asymmetricClosure a₀).IsFinitary := by
  rintro A x (hx | ha)
  · exact ⟨{x}, singleton_subset_iff.mpr hx, finite_singleton x, Or.inl (mem_singleton x)⟩
  · exact ⟨{a₀}, singleton_subset_iff.mpr ha, finite_singleton a₀, Or.inr (mem_singleton a₀)⟩

/-- On any nontrivial carrier `α`, `asymmetricClosure a₀` fails the Steinitz exchange property. -/
theorem not_hasSteinitzExchange_asymmetricClosure [Nontrivial α] (a₀ : α) :
    ¬ (asymmetricClosure a₀).HasSteinitzExchange := by
  obtain ⟨b, hb⟩ := exists_ne a₀
  intro hexc
  have hb_in : b ∈ asymmetricClosure a₀ (∅ ∪ {a₀}) \ asymmetricClosure a₀ ∅ :=
    ⟨Or.inr (Or.inr (mem_singleton a₀)), fun h ↦ h.elim _root_.id _root_.id⟩
  have ha_in := hexc ∅ hb_in
  simp only [mem_asymmetricClosure_iff, empty_union, mem_singleton_iff] at ha_in
  exact hb.symm (ha_in.elim _root_.id _root_.id)

/-- On any nontrivial carrier `α`, `asymmetricClosure a₀` is not a pregeometry. -/
theorem not_isPregeometry_asymmetricClosure [Nontrivial α] (a₀ : α) :
    ¬ (asymmetricClosure a₀).IsPregeometry :=
  fun h ↦ not_hasSteinitzExchange_asymmetricClosure a₀ h.hasSteinitzExchange

/-- Infinite-set closure operator `c_∞` on `Set α`, sending finite subsets to themselves and
infinite subsets to `Set.univ` (`infiniteClosure A = {x : α | x ∈ A ∨ A.Infinite}`). -/
def infiniteClosure : ClosureOperator (Set α) :=
  ClosureOperator.mk' (fun A ↦ {x : α | x ∈ A ∨ A.Infinite})
    (fun _ _ hAB _ hx ↦ hx.elim (fun h ↦ Or.inl (hAB h)) (fun h ↦ Or.inr (h.mono hAB)))
    (fun _ _ hx ↦ Or.inl hx)
    (fun _ _ hx ↦ hx.elim _root_.id (fun hinf ↦ Or.inr fun hA_fin ↦ hinf (hA_fin.subset
      fun _ hy ↦ hy.elim _root_.id (fun h ↦ (h hA_fin).elim))))

/-- Definitional evaluation of `infiniteClosure` on `A : Set α`. -/
theorem infiniteClosure_def (A : Set α) :
    infiniteClosure A = {x : α | x ∈ A ∨ A.Infinite} := rfl

/-- Membership `x ∈ infiniteClosure A` holds if and only if `x ∈ A ∨ A.Infinite`. -/
@[simp, grind =] theorem mem_infiniteClosure_iff {x : α} {A : Set α} :
    x ∈ infiniteClosure A ↔ x ∈ A ∨ A.Infinite := Iff.rfl

/-- The closure operator `infiniteClosure` satisfies Steinitz exchange on every carrier `α`. -/
theorem hasSteinitzExchange_infiniteClosure : (infiniteClosure (α := α)).HasSteinitzExchange := by
  intro A x y ⟨hxy, hxA⟩
  rcases hxy with (hx | rfl) | hinf
  · exact (hxA (Or.inl hx)).elim
  · exact Or.inl (Or.inr (mem_singleton x))
  · exact (hxA (Or.inr fun hA_fin ↦ hinf (hA_fin.union (finite_singleton y)))).elim

/-- On any infinite carrier `α`, `infiniteClosure` fails finite character. -/
theorem not_isFinitary_infiniteClosure [Infinite α] : ¬ (infiniteClosure (α := α)).IsFinitary := by
  intro hfin
  let x : α := Classical.arbitrary α
  have hx : x ∈ infiniteClosure (univ \ {x}) := Or.inr (infinite_univ.sdiff (finite_singleton x))
  obtain ⟨A₀, hA₀, hA₀_fin, hxA₀ | hA₀_inf⟩ := hfin (univ \ {x}) hx
  · exact (hA₀ hxA₀).2 (mem_singleton x)
  · exact hA₀_inf hA₀_fin

/-- On any infinite carrier `α`, `infiniteClosure` is not a pregeometry. -/
theorem not_isPregeometry_infiniteClosure [Infinite α] :
    ¬ (infiniteClosure (α := α)).IsPregeometry :=
  fun h ↦ not_isFinitary_infiniteClosure h.isFinitary

/-- Non-identity positive witness for `ClosureOperator.IsFinitary` on any nontrivial carrier. -/
theorem exists_isFinitary [Nontrivial α] :
    ∃ c : ClosureOperator (Set α), c ≠ ClosureOperator.id (Set α) ∧ c.IsFinitary :=
  ⟨uniformClosure, uniformClosure_ne_id, isFinitary_uniformClosure⟩

/-- Negative witness for `ClosureOperator.IsFinitary` on any infinite carrier. -/
theorem exists_not_isFinitary [Infinite α] : ∃ c : ClosureOperator (Set α), ¬ c.IsFinitary :=
  ⟨infiniteClosure, not_isFinitary_infiniteClosure⟩

/-- Non-identity positive witness for `ClosureOperator.HasSteinitzExchange`. -/
theorem exists_hasSteinitzExchange [Nontrivial α] :
    ∃ c : ClosureOperator (Set α), c ≠ ClosureOperator.id (Set α) ∧ c.HasSteinitzExchange :=
  ⟨uniformClosure, uniformClosure_ne_id, hasSteinitzExchange_uniformClosure⟩

/-- Negative witness for `ClosureOperator.HasSteinitzExchange` on any nontrivial carrier. -/
theorem exists_not_hasSteinitzExchange [Nontrivial α] :
    ∃ c : ClosureOperator (Set α), ¬ c.HasSteinitzExchange :=
  let ⟨a₀, _⟩ := exists_pair_ne α
  ⟨asymmetricClosure a₀, not_hasSteinitzExchange_asymmetricClosure a₀⟩

/-- Non-identity positive witness for `ClosureOperator.IsPregeometry` on any nontrivial carrier. -/
theorem exists_isPregeometry [Nontrivial α] :
    ∃ c : ClosureOperator (Set α), c ≠ ClosureOperator.id (Set α) ∧ c.IsPregeometry :=
  ⟨uniformClosure, uniformClosure_ne_id, isPregeometry_uniformClosure⟩

/-- Negative witness for `ClosureOperator.IsPregeometry` on any nontrivial carrier. -/
theorem exists_not_isPregeometry [Nontrivial α] :
    ∃ c : ClosureOperator (Set α), ¬ c.IsPregeometry :=
  let ⟨a₀, _⟩ := exists_pair_ne α
  ⟨asymmetricClosure a₀, not_isPregeometry_asymmetricClosure a₀⟩

private lemma not_isIndependentOver_uniformClosure_pair {x y : α} (hxy : x ≠ y) :
    ¬ (uniformClosure (α := α)).IsIndependentOver ∅ {x, y} := fun h ↦
  h.notMem_closure (mem_insert x {y})
    ⟨y, Or.inr ⟨mem_insert_of_mem x (mem_singleton y), hxy.symm⟩⟩

/-- Non-identity positive witness for `ClosureOperator.IsIndependentOver`. -/
theorem exists_isIndependentOver [Nontrivial α] :
    ∃ (c : ClosureOperator (Set α)) (B I : Set α),
      c ≠ ClosureOperator.id (Set α) ∧ c.IsPregeometry ∧ I.Nonempty ∧ c.IsIndependentOver B I :=
  let ⟨x, _⟩ := exists_pair_ne α
  ⟨uniformClosure, ∅, {x}, uniformClosure_ne_id, isPregeometry_uniformClosure,
    singleton_nonempty x, by simp [isIndependentOver_iff]⟩

/-- Negative witness for `ClosureOperator.IsIndependentOver` in a non-identity pregeometry. -/
theorem exists_not_isIndependentOver [Nontrivial α] :
    ∃ (c : ClosureOperator (Set α)) (B I : Set α),
      c ≠ ClosureOperator.id (Set α) ∧ c.IsPregeometry ∧ ¬ c.IsIndependentOver B I :=
  let ⟨x, y, hxy⟩ := exists_pair_ne α
  ⟨uniformClosure, ∅, {x, y}, uniformClosure_ne_id, isPregeometry_uniformClosure,
    not_isIndependentOver_uniformClosure_pair hxy⟩

/-- Non-identity positive witness for `ClosureOperator.IsBasisOver` on any nontrivial carrier. -/
theorem exists_nontrivial_isBasisOver [Nontrivial α] :
    ∃ (c : ClosureOperator (Set α)) (B X I : Set α),
      c ≠ ClosureOperator.id (Set α) ∧ c.IsPregeometry ∧ I.Nonempty ∧ I ≠ X ∧
        c.IsBasisOver B X I :=
  let ⟨x, hne, hbas⟩ := exists_singleton_isBasisOver_uniformClosure (α := α)
  ⟨uniformClosure, ∅, univ, {x}, uniformClosure_ne_id, isPregeometry_uniformClosure,
    singleton_nonempty x, hne, hbas⟩

/-- Negative witness for `ClosureOperator.IsBasisOver` in a non-identity pregeometry. -/
theorem exists_not_isBasisOver [Nontrivial α] :
    ∃ (c : ClosureOperator (Set α)) (B X I : Set α),
      c ≠ ClosureOperator.id (Set α) ∧ c.IsPregeometry ∧ I ⊆ X ∧ ¬ c.IsBasisOver B X I :=
  let ⟨x, y, hxy⟩ := exists_pair_ne α
  ⟨uniformClosure, ∅, univ, {x, y}, uniformClosure_ne_id, isPregeometry_uniformClosure,
    subset_univ _, fun h ↦ not_isIndependentOver_uniformClosure_pair hxy h.isIndependentOver⟩

end MatroidEquivAndSeparation

end ClosureOperator
