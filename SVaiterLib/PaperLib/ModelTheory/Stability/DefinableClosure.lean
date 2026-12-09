/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/Stability/DefinableClosure.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/Stability/DefinableClosure.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Stability.Pregeometry
public import Mathlib.ModelTheory.Order

import Mathlib.Algebra.CharZero.Infinite

/-!
# Definable and Algebraic Closures and Strongly Minimal Pregeometries

Model-theoretic definable closure (`FirstOrder.Language.dcl`) and algebraic closure
(`FirstOrder.Language.acl`) as finitary `ClosureOperator (Set M)` instances on single-sorted
first-order structures, minimal (`FirstOrder.Language.IsMinimal`) and strongly minimal
(`FirstOrder.Language.IsStronglyMinimal`) structures, compactness characterization across
`Type (max u v w)`, and Zilber–Baldwin–Lachlan algebraic-closure pregeometries.

## Main declarations

- `FirstOrder.Language.fiberCardLeFormula`, `FirstOrder.Language.dcl`, `FirstOrder.Language.acl`,
  `FirstOrder.Language.realize_fiberCardLeFormula_iff_encard_le`: pigeonhole fiber-cardinality
  formula and model-theoretic definable and algebraic closure operators.
- `FirstOrder.Language.isFinitary_dcl`, `FirstOrder.Language.isFinitary_acl`,
  `FirstOrder.Language.dcl_le_acl`, `FirstOrder.Language.dcl_acl`, `FirstOrder.Language.acl_dcl`,
  `FirstOrder.Language.Substructure.closure_subset_dcl`,
  `FirstOrder.Language.ElementarySubstructure.dcl_eq`,
  `FirstOrder.Language.ElementarySubstructure.acl_eq`,
  `FirstOrder.Language.ElementaryEmbedding.image_dcl`,
  `FirstOrder.Language.ElementaryEmbedding.image_acl`: closure laws and elementary invariance.
- `FirstOrder.Language.IsMinimal`, `FirstOrder.Language.IsStronglyMinimal`,
  `FirstOrder.Language.hasSteinitzExchange_acl_of_forall_definable₁`,
  `FirstOrder.Language.isPregeometry_acl_of_forall_definable₁`,
  `FirstOrder.Language.IsMinimal.isPregeometry_acl`,
  `FirstOrder.Language.IsStronglyMinimal.isPregeometry_acl`,
  `FirstOrder.Language.ElementarilyEquivalent.isStronglyMinimal_iff`,
  `FirstOrder.Language.IsStronglyMinimal.withConstants`,
  `FirstOrder.Language.isStronglyMinimal_iff_forall_elementarilyEquivalent_isMinimal`: minimal and
  strongly minimal structures, compactness characterization, and `acl` pregeometries.
-/

@[expose] public section

open Set FirstOrder

namespace FirstOrder.Language

/-! ### 1. Pigeonhole Fiber-Cardinality Formulas and Tuple Definability Helpers -/

section FiberAndDefinability

/- Explicit universe variables parameterize symbol and carrier universes independently. -/
universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Given `φ : L.Formula (β ⊕ Fin 1)` and `k : ℕ`, `fiberCardLeFormula φ k` is the first-order
pigeonhole formula on `β` asserting that `{y : M | φ(u, y)}` has size at most `k`. -/
noncomputable def fiberCardLeFormula {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    L.Formula β :=
  Formula.iAlls (Fin (k + 1))
    ((Formula.iInf fun i : Fin (k + 1) ↦ φ.relabel (Sum.map id (fun _ ↦ i))).imp
      (Formula.iSup fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2} ↦
        (Term.var (Sum.inr p.1.1)).equal (Term.var (Sum.inr p.1.2))))

/-- Definitional unfolding of `fiberCardLeFormula φ k`. -/
theorem fiberCardLeFormula_def {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    fiberCardLeFormula φ k =
      Formula.iAlls (Fin (k + 1))
        ((Formula.iInf fun i : Fin (k + 1) ↦ φ.relabel (Sum.map id (fun _ ↦ i))).imp
          (Formula.iSup fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2} ↦
            (Term.var (Sum.inr p.1.1)).equal (Term.var (Sum.inr p.1.2)))) := rfl

/-- Realization of `fiberCardLeFormula φ k` at a parameter assignment `u : β → M`. -/
@[simp, grind =]
theorem realize_fiberCardLeFormula {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) (u : β → M) :
    (fiberCardLeFormula φ k).Realize u ↔
      ∀ z : Fin (k + 1) → M,
        (∀ i : Fin (k + 1), φ.Realize (Sum.elim u ![z i])) →
          ∃ i j : Fin (k + 1), i ≠ j ∧ z i = z j := by
  simp only [fiberCardLeFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf,
    Formula.realize_iSup, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  refine forall_congr' fun z ↦ imp_congr (forall_congr' fun i ↦ ?_) (by simp [Subtype.exists])
  rw [Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ match x with
    | .inl _ => rfl | .inr j => by simp [Subsingleton.elim j 0]))

private lemma encard_le_nat_iff_forall_fin_succ_exists_eq {α : Type*} {S : Set α} {k : ℕ} :
    S.encard ≤ k ↔
      ∀ z : Fin (k + 1) → α, (∀ i, z i ∈ S) → ∃ i j : Fin (k + 1), i ≠ j ∧ z i = z j := by
  refine ⟨fun hS z hz ↦ ?_, fun h ↦ ?_⟩
  · have hfin : S.Finite := finite_of_encard_le_coe hS
    have hcard : hfin.toFinset.card ≤ k := by exact_mod_cast hfin.encard_eq_coe_toFinset_card ▸ hS
    have hnotinj : ¬ Function.Injective
        (fun i : Fin (k + 1) ↦ (⟨z i, hfin.mem_toFinset.mpr (hz i)⟩ : hfin.toFinset)) :=
      fun hinj ↦ Nat.not_succ_le_self k
        (le_trans (by simpa using Fintype.card_le_of_injective _ hinj) hcard)
    obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnotinj
    exact ⟨i, j, hij_ne, congr_arg Subtype.val hij_eq⟩
  · have hfin : S.Finite := by
      by_contra h_inf; have : Infinite S := Set.infinite_coe_iff.mpr h_inf
      let emb : Fin (k + 1) ↪ S := Fin.valEmbedding.trans (Infinite.natEmbedding S)
      obtain ⟨i, j, hij, heq⟩ := h (fun i ↦ (emb i).1) (fun i ↦ (emb i).2)
      exact hij (emb.injective (Subtype.ext heq))
    rw [hfin.encard_eq_coe_toFinset_card]; norm_cast; by_contra! hgt
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    let e : Fin (k + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
    obtain ⟨i, j, hij, heq⟩ := h (fun i ↦ (e i).1) fun i ↦ hfin.mem_toFinset.mp (hs (e i).2)
    exact hij (e.injective (Subtype.ext heq))

/-- `fiberCardLeFormula φ k` holds at `u : β → M` iff `{y : M | φ(u, y)}.encard ≤ k`. -/
theorem realize_fiberCardLeFormula_iff_encard_le {β : Type*} (φ : L.Formula (β ⊕ Fin 1))
    (k : ℕ) (u : β → M) :
    (fiberCardLeFormula φ k).Realize u ↔
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k := by
  have hfun : ∀ y : M, (![y] : Fin 1 → M) = fun _ ↦ y :=
    fun y ↦ funext fun i ↦ by simp [Subsingleton.elim i 0]
  rw [realize_fiberCardLeFormula, encard_le_nat_iff_forall_fin_succ_exists_eq]
  exact forall_congr' fun z ↦ imp_congr (forall_congr' fun i ↦ by rw [hfun (z i)]; rfl) Iff.rfl

private lemma finite_of_realize_fiberCardLeFormula {β : Type*} {φ : L.Formula (β ⊕ Fin 1)}
    {k : ℕ} {u : β → M} (h : (fiberCardLeFormula φ k).Realize u) :
    {y : M | φ.Realize (Sum.elim u ![y])}.Finite := by
  have hfun : ∀ y : M, (![y] : Fin 1 → M) = fun _ ↦ y :=
    fun y ↦ funext fun i ↦ by simp [Subsingleton.elim i 0]
  refine (finite_of_encard_le_coe ((realize_fiberCardLeFormula_iff_encard_le φ k u).mp h)).subset
    fun y hy ↦ ?_
  simpa only [Set.mem_ofPred, hfun y] using hy

private lemma realize_fiberCardLeFormula_of_card_le {β : Type*} (φ : L.Formula (β ⊕ Fin 1))
    {u : β → M} {D : Set M} (hDfin : D.Finite) {k : ℕ} (hk : hDfin.toFinset.card ≤ k)
    (hsub : ∀ y : M, φ.Realize (Sum.elim u ![y]) → y ∈ D) :
    (fiberCardLeFormula φ k).Realize u := by
  rw [realize_fiberCardLeFormula_iff_encard_le]
  have hfun : ∀ y : M, (fun _ : Fin 1 ↦ y) = ![y] :=
    fun y ↦ funext fun i ↦ by simp [Subsingleton.elim i 0]
  refine (encard_le_encard fun y hy ↦ hsub y (by simpa [← hfun y] using hy)).trans ?_
  rw [hDfin.encard_eq_coe_toFinset_card]; exact_mod_cast hk

private lemma realize_fiberCardLeFormula_mono {β : Type*} {φ : L.Formula (β ⊕ Fin 1)} {k K : ℕ}
    (hk : k ≤ K) {u : β → M} (h : (fiberCardLeFormula φ k).Realize u) :
    (fiberCardLeFormula φ K).Realize u := by
  rw [realize_fiberCardLeFormula_iff_encard_le] at h ⊢
  exact h.trans (by exact_mod_cast hk)

/-- For any parameter-free formula `φ : L.Formula (β ⊕ Fin 1)` and `k : ℕ`, the locus of parameter
tuples `u : β → M` with `{y : M | φ(u, y)}.encard ≤ k` is `∅`-definable in `M`. -/
theorem definable_fiber_encard_le {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    (∅ : Set M).Definable L
      {u : β → M | {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k} :=
  Set.empty_definable_iff.mpr ⟨fiberCardLeFormula φ k,
    Set.ext fun u ↦ (realize_fiberCardLeFormula_iff_encard_le φ k u).symm⟩

private lemma definable_pi_of_finite {α : Type*} [Finite α] {A : Set M} {D : α → Set M}
    (hD : ∀ i, A.Definable₁ L (D i)) : A.Definable L {v : α → M | ∀ i, v i ∈ D i} := by
  have hcoord : ∀ i : α, A.Definable L {v : α → M | v i ∈ D i} := fun i ↦ by
    simpa [Set.Definable₁] using (hD i).preimage_comp (fun _ : Fin 1 ↦ i)
  convert Set.definable_iInter_of_finite hcoord using 1; ext v; simp

private lemma definable_realize_swap {α β : Type*} (A : Set M) (φ : L.Formula (β ⊕ α)) :
    A.Definable L {w : α ⊕ β → M | φ.Realize (Sum.elim (w ∘ Sum.inr) (w ∘ Sum.inl))} := by
  refine (Set.empty_definable_iff.mpr ⟨φ.relabel Sum.swap, Set.ext fun w ↦ ?_⟩).mono
    (empty_subset A)
  simp only [Set.mem_ofPred, Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ by cases x <;> rfl))

private lemma definable_of_forall_singleton_definable {α : Type*} {A B : Set M} (hBfin : B.Finite)
    (hB : ∀ b ∈ B, A.Definable₁ L ({b} : Set M)) {S : Set (α → M)} (hS : B.Definable L S) :
    A.Definable L S := by
  have : Finite B := hBfin.to_subtype
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hS
  have hU := definable_pi_of_finite fun b : B ↦ hB b.1 b.2
  convert Set.Definable.exists_of_finite
    ((hU.preimage_comp Sum.inr).inter (definable_realize_swap A φ)) using 1
  ext v; simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Set.mem_singleton_iff, ← funext_iff]
  exact ⟨fun hv ↦ ⟨(↑), rfl, hv⟩, fun ⟨_, h, hv⟩ ↦ h ▸ hv⟩

private lemma definable₁_biUnion_fiber_of_definable {A : Set M} {B : Type*} [Finite B]
    {S : Set (B → M)} (hS : A.Definable L S) (φ : L.Formula (B ⊕ Fin 1)) :
    A.Definable₁ L (⋃ u ∈ S, {y : M | φ.Realize (Sum.elim u ![y])}) := by
  rw [Set.Definable₁]
  convert Set.Definable.exists_of_finite
    ((hS.preimage_comp Sum.inr).inter (definable_realize_swap A φ)) using 1
  ext y; simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop, Set.mem_inter_iff,
    Set.mem_preimage, Sum.elim_comp_inr, Sum.elim_comp_inl]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [← (funext fun i ↦ by simp [Subsingleton.elim i 0] : y = ![y 0])]

private lemma definable₁_iff_exists_formula_sum {A D : Set M} :
    A.Definable₁ L D ↔
      ∃ φ : L.Formula (A ⊕ Fin 1), ∀ y : M, y ∈ D ↔ φ.Realize (Sum.elim (↑) ![y]) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun y ↦ ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, Set.ext fun v ↦ ?_⟩⟩
  · simpa only [Set.mem_ofPred, Matrix.cons_val_zero] using (congr_arg (![y] ∈ ·) hφ).to_iff
  · have hv : ![v 0] = v := funext fun i ↦ by simp [Subsingleton.elim i 0]
    simpa only [Set.mem_ofPred, hv] using hφ (v 0)

private lemma definable₁_fiber {A : Set M} {α : Type*} (u : α → A) (φ : L.Formula (α ⊕ Fin 1)) :
    A.Definable₁ L {y : M | φ.Realize (Sum.elim (Subtype.val ∘ u) ![y])} := by
  refine definable₁_iff_exists_formula_sum.mpr ⟨φ.relabel (Sum.map u id), fun y ↦ ?_⟩
  simp only [Set.mem_ofPred, Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ match x with
    | .inl _ => rfl | .inr i => by simp [Subsingleton.elim i 0]))

end FiberAndDefinability

/-! ### 2. Definable and Algebraic Closure Operators and Elementary Invariance -/

section ClosureOperators

/- Explicit universe variables parameterize symbol and carrier universes independently. -/
universe u v w w'

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- Model-theoretic definable closure `L.dcl M : ClosureOperator (Set M)`, sending `A ⊆ M` to
`{x : M | A.Definable₁ L {x}}`. -/
def dcl : ClosureOperator (Set M) :=
  ClosureOperator.mk' (fun A ↦ {x : M | A.Definable₁ L {x}})
    (fun _ _ hAB _ hx ↦ Set.Definable.mono hx hAB)
    (fun _ _ hx ↦ Set.Definable.singleton_of_mem L hx)
    (fun _ _ hx ↦ by
      obtain ⟨B, hB, hxB⟩ := Set.definable_iff_finitely_definable.mp hx
      exact definable_of_forall_singleton_definable B.finite_toSet (fun _ hb ↦ hB hb) hxB)

/-- Model-theoretic algebraic closure `L.acl M : ClosureOperator (Set M)`, sending `A ⊆ M` to
`{x : M | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D}`. -/
def acl : ClosureOperator (Set M) :=
  ClosureOperator.mk' (fun A ↦ {x : M | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D})
    (fun _ _ hAB _ ⟨D, hD, hfin, hx⟩ ↦ ⟨D, Set.Definable.mono hD hAB, hfin, hx⟩)
    (fun _ x hx ↦ ⟨{x}, Set.Definable.singleton_of_mem L hx, finite_singleton x, mem_singleton x⟩)
    (fun A x ⟨D, hD, hDfin, hxD⟩ ↦ by
      classical
      obtain ⟨B₀, hB, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
      have : Finite ↥(B₀ : Set M) := B₀.finite_toSet.to_subtype
      obtain ⟨φ, hφ⟩ := definable₁_iff_exists_formula_sum.mp hD₀
      choose E hE hEfin hbE using fun b : ↥(B₀ : Set M) ↦ hB b.2
      let k := hDfin.toFinset.card
      let UP : Set (↥(B₀ : Set M) → M) := {u | ∀ b, u b ∈ E b} ∩
        {u | {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k}
      have hUP_def : A.Definable L UP :=
        (definable_pi_of_finite hE).inter ((definable_fiber_encard_le φ k).mono (empty_subset A))
      have hUP_fin : UP.Finite := (Set.Finite.pi' hEfin).subset inter_subset_left
      refine ⟨⋃ u ∈ UP, {y : M | φ.Realize (Sum.elim u ![y])},
        definable₁_biUnion_fiber_of_definable hUP_def φ,
        hUP_fin.biUnion fun u hu ↦ finite_of_realize_fiberCardLeFormula
          ((realize_fiberCardLeFormula_iff_encard_le φ k u).mpr hu.2),
        mem_iUnion₂.mpr ⟨(↑), ⟨hbE, (realize_fiberCardLeFormula_iff_encard_le φ k _).mp
          (realize_fiberCardLeFormula_of_card_le φ hDfin le_rfl fun y ↦ (hφ y).mpr)⟩,
          (hφ x).mp hxD⟩⟩)

variable {L M}

/-- Definitional evaluation of `L.dcl M` on `A : Set M`. -/
theorem dcl_apply (A : Set M) : L.dcl M A = {x : M | A.Definable₁ L {x}} := rfl

/-- Membership `x ∈ L.dcl M A` holds if and only if `{x}` is `A`-definable in `M`. -/
@[simp, grind =] theorem mem_dcl_iff {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔ A.Definable₁ L {x} := Iff.rfl

/-- A set `A ⊆ M` is `L.dcl M`-closed if and only if `L.dcl M A = A`. -/
@[simp, grind =] theorem isClosed_dcl_iff {A : Set M} :
    (L.dcl M).IsClosed A ↔ L.dcl M A = A := (L.dcl M).isClosed_iff

/-- Definitional evaluation of `L.acl M` on `A : Set M`. -/
theorem acl_apply (A : Set M) :
    L.acl M A = {x : M | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D} := rfl

/-- Membership `x ∈ L.acl M A` holds if and only if `x` lies in a finite `A`-definable set. -/
@[simp, grind =] theorem mem_acl_iff {A : Set M} {x : M} :
    x ∈ L.acl M A ↔ ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D := Iff.rfl

/-- A set `A ⊆ M` is `L.acl M`-closed if and only if `L.acl M A = A`. -/
@[simp, grind =] theorem isClosed_acl_iff {A : Set M} :
    (L.acl M).IsClosed A ↔ L.acl M A = A := (L.acl M).isClosed_iff

/-- Definable closure is contained in algebraic closure for every parameter set `A ⊆ M`. -/
theorem dcl_subset_acl (A : Set M) : L.dcl M A ⊆ L.acl M A :=
  fun x hx ↦ ⟨{x}, hx, finite_singleton x, mem_singleton x⟩

/-- Pointwise order comparison `(L.dcl M : Set M →o Set M) ≤ (L.acl M : Set M →o Set M)`. -/
theorem dcl_le_acl : (L.dcl M : Set M →o Set M) ≤ (L.acl M : Set M →o Set M) := dcl_subset_acl

/-- Mutual absorption `L.dcl M (L.acl M A) = L.acl M A`. -/
@[simp] theorem dcl_acl (A : Set M) : L.dcl M (L.acl M A) = L.acl M A :=
  Subset.antisymm ((dcl_subset_acl (L.acl M A)).trans ((L.acl M).idempotent A).subset)
    ((L.dcl M).le_closure (L.acl M A))

/-- Mutual absorption `L.acl M (L.dcl M A) = L.acl M A`. -/
@[simp] theorem acl_dcl (A : Set M) : L.acl M (L.dcl M A) = L.acl M A :=
  Subset.antisymm (((L.acl M).monotone (dcl_subset_acl A)).trans ((L.acl M).idempotent A).subset)
    ((L.acl M).monotone ((L.dcl M).le_closure A))

/-- Finite-subset characterization of `L.dcl M`. -/
theorem mem_dcl_iff_exists_finset {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔ ∃ A₀ : Finset M, (A₀ : Set M) ⊆ A ∧ x ∈ L.dcl M (A₀ : Set M) :=
  Set.definable_iff_finitely_definable

/-- Finite-subset characterization of `L.acl M`. -/
theorem mem_acl_iff_exists_finset {A : Set M} {x : M} :
    x ∈ L.acl M A ↔ ∃ A₀ : Finset M, (A₀ : Set M) ⊆ A ∧ x ∈ L.acl M (A₀ : Set M) :=
  ⟨fun ⟨D, hD, hfin, hx⟩ ↦ let ⟨A₀, hA₀, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
    ⟨A₀, hA₀, D, hD₀, hfin, hx⟩, fun ⟨_, hA₀, hx⟩ ↦ (L.acl M).monotone hA₀ hx⟩

/-- The definable closure operator `L.dcl M` has finite character. -/
theorem isFinitary_dcl : (L.dcl M).IsFinitary :=
  ClosureOperator.isFinitary_iff_finset.mpr fun _ _ ↦ mem_dcl_iff_exists_finset.mp

/-- The algebraic closure operator `L.acl M` has finite character. -/
theorem isFinitary_acl : (L.acl M).IsFinitary :=
  ClosureOperator.isFinitary_iff_finset.mpr fun _ _ ↦ mem_acl_iff_exists_finset.mp

private lemma definable₁_of_finite_of_subset_dcl {A D : Set M} (hfin : D.Finite)
    (hD : D ⊆ L.dcl M A) : A.Definable₁ L D := by
  induction D, hfin using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | @insert a s _ _ ih =>
    exact singleton_union ▸ (hD (mem_insert a s)).union (ih fun _ hx ↦ hD (mem_insert_of_mem a hx))

/-- For every parameter set `A ⊆ M`, `(Substructure.closure L A : Set M) ⊆ L.dcl M A`. -/
theorem Substructure.closure_subset_dcl (A : Set M) :
    (Substructure.closure L A : Set M) ⊆ L.dcl M A := by
  rw [Substructure.coe_closure_eq_range_term_realize]
  rintro x ⟨t, rfl⟩
  exact ⟨(Term.var 0).equal (t.relabel Sum.inl).varsToConstants, by ext y; simp⟩

/-- Every elementary substructure `S ≼[L] M` satisfies `L.dcl M (S : Set M) = (S : Set M)`. -/
@[simp] theorem ElementarySubstructure.dcl_eq (S : L.ElementarySubstructure M) :
    L.dcl M (S : Set M) = (S : Set M) :=
  Subset.antisymm (fun x hx ↦ let ⟨_, hyx, hyS⟩ := S.meetsDefinable {x} (singleton_nonempty x) hx
    (mem_singleton_iff.mp hyx) ▸ hyS) ((L.dcl M).le_closure (S : Set M))

/-- Every elementary substructure `S ≼[L] M` satisfies `L.acl M (S : Set M) = (S : Set M)`. -/
@[simp] theorem ElementarySubstructure.acl_eq (S : L.ElementarySubstructure M) :
    L.acl M (S : Set M) = (S : Set M) := by
  refine Subset.antisymm (fun x ⟨D, hD, hfin, hxD⟩ ↦ ?_) ((L.acl M).le_closure (S : Set M))
  classical
  by_contra hxS
  obtain ⟨y, hy_diff, hyS⟩ := S.meetsDefinable (D \ (D ∩ (S : Set M))) ⟨x, hxD, fun h ↦ hxS h.2⟩
    (hD.sdiff (definable₁_of_finite_of_subset_dcl (hfin.subset inter_subset_left)
      (inter_subset_right.trans ((L.dcl M).le_closure (S : Set M)))))
  exact hy_diff.2 ⟨hy_diff.1, hyS⟩

/-- The range of `f : M ↪ₑ[L] N`, bundled as an elementary substructure of `N`. -/
def ElementaryEmbedding.range {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) : L.ElementarySubstructure N where
  toSubstructure := f.toHom.range
  isElementary' _ φ x := by
    let e : M ≃[L] f.toHom.range := f.toEmbedding.equivRange
    have hcoe : ((↑) : f.toHom.range → N) ∘ x = f ∘ e.symm ∘ x :=
      funext fun i ↦ (congr_arg Subtype.val (e.apply_symm_apply (x i))).symm
    have hx : e ∘ e.symm ∘ x = x := funext fun i ↦ e.apply_symm_apply (x i)
    rw [hcoe, f.map_formula, ← StrongHomClass.realize_formula e, hx]

/-- The underlying set of `f.range` is `Set.range f`. -/
@[simp, grind =] theorem ElementaryEmbedding.coe_range {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) : (f.range : Set N) = Set.range f := rfl

private lemma ElementaryEmbedding.definable₁_preimage {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A : Set M} {D : Set N} (hD : (f '' A).Definable₁ L D) :
    A.Definable₁ L (f ⁻¹' D) := by
  classical
  let e : A ≃ (f '' A) := _root_.Equiv.Set.image f A f.injective
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD ⊢
  obtain ⟨φ, hφ⟩ := hD
  refine ⟨φ.relabel (Sum.map ⇑e.symm id), Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred, Set.mem_preimage, Formula.realize_relabel]
  have hreal : φ.Realize (Sum.elim (Subtype.val : A → M) v ∘ Sum.map ⇑e.symm id) ↔
      φ.Realize (Sum.elim (Subtype.val : f '' A → N) (f ∘ v)) := by
    rw [← f.map_formula]
    exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ match x with
      | .inl a => congr_arg Subtype.val (e.apply_symm_apply a) | .inr _ => rfl))
  exact (hreal.trans
    (by simpa [Function.comp_apply] using (congr_arg (f ∘ v ∈ ·) hφ).symm.to_iff)).symm

private lemma ElementaryEmbedding.definable₁_image_of_finite {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A D₀ : Set M} (hD₀ : A.Definable₁ L D₀) (hfin : D₀.Finite) :
    (f '' A).Definable₁ L (f '' D₀) := by
  classical
  let e : A ≃ (f '' A) := _root_.Equiv.Set.image f A f.injective
  obtain ⟨φ, hφ⟩ := definable₁_iff_exists_formula_sum.mp hD₀
  let k := hfin.toFinset.card
  have hcard : (fiberCardLeFormula φ k).Realize (f ∘ (Subtype.val : A → M)) :=
    (f.map_formula _ _).mpr (realize_fiberCardLeFormula_of_card_le φ hfin le_rfl fun y ↦ (hφ y).mpr)
  let ψ : L.Formula ((f '' A) ⊕ Fin 1) := φ.relabel (Sum.map ⇑e id)
  let D : Set N := {y : N | ψ.Realize (Sum.elim (Subtype.val : f '' A → N) ![y])}
  have hD_def : (f '' A).Definable₁ L D := definable₁_fiber id ψ
  have hD_fin : D.Finite := finite_of_realize_fiberCardLeFormula <|
    (realize_fiberCardLeFormula ψ k _).mpr fun z hz ↦ (realize_fiberCardLeFormula φ k _).mp hcard z
      fun i ↦ by have hzi := hz i; simp only [ψ, Formula.realize_relabel] at hzi
                 convert hzi using 1; ext (_ | _) <;> rfl
  have hD_pre : f ⁻¹' D = D₀ := Set.ext fun x ↦ by
    simp only [D, Set.mem_preimage, Set.mem_ofPred, ψ, Formula.realize_relabel]
    refine (?_ : φ.Realize _ ↔ φ.Realize (Sum.elim (Subtype.val : A → M) ![x])).trans (hφ x).symm
    rw [← f.map_formula]; exact Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ match p with
      | .inl _ => rfl | .inr i => by simp [Subsingleton.elim i 0]))
  have hD_eq : D = f '' D₀ := Set.ext fun y ↦ ⟨fun hyD ↦ by
    have hy_acl : y ∈ (f.range : Set N) := f.range.acl_eq ▸
      (L.acl N).monotone (image_subset_range f A) ⟨D, hD_def, hD_fin, hyD⟩
    obtain ⟨x, rfl⟩ := hy_acl; exact ⟨x, hD_pre ▸ hyD, rfl⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mem_preimage.mp (hD_pre.symm ▸ hx)⟩
  exact hD_eq ▸ hD_def

/-- Along `f : M ↪ₑ[L] N`, `f x ∈ L.dcl N (f '' A)` iff `x ∈ L.dcl M A`. -/
theorem ElementaryEmbedding.mem_dcl_image_iff {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A : Set M} {x : M} : f x ∈ L.dcl N (f '' A) ↔ x ∈ L.dcl M A :=
  ⟨fun hfx ↦ by
    have hsingle : f ⁻¹' ({f x} : Set N) = {x} := Set.ext fun _ ↦ by simp [f.injective.eq_iff]
    simpa only [mem_dcl_iff, hsingle] using f.definable₁_preimage hfx,
   fun hx ↦ by simpa only [mem_dcl_iff, image_singleton] using
    f.definable₁_image_of_finite hx (finite_singleton x)⟩

/-- Every elementary embedding `f : M ↪ₑ[L] N` commutes with definable closure:
`L.dcl N (f '' A) = f '' L.dcl M A`. -/
theorem ElementaryEmbedding.image_dcl {N : Type w'} [L.Structure N] (f : M ↪ₑ[L] N) (A : Set M) :
    L.dcl N (f '' A) = f '' L.dcl M A := Set.ext fun y ↦
  ⟨fun hy ↦ let ⟨x, hx⟩ := (f.range.dcl_eq ▸ (L.dcl N).monotone (image_subset_range f A) hy :
    y ∈ (f.range : Set N)); ⟨x, f.mem_dcl_image_iff.mp (hx ▸ hy), hx⟩,
   fun ⟨_, hx, hxy⟩ ↦ hxy ▸ f.mem_dcl_image_iff.mpr hx⟩

/-- Along `f : M ↪ₑ[L] N`, `f x ∈ L.acl N (f '' A)` iff `x ∈ L.acl M A`. -/
theorem ElementaryEmbedding.mem_acl_image_iff {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A : Set M} {x : M} : f x ∈ L.acl N (f '' A) ↔ x ∈ L.acl M A :=
  ⟨fun ⟨D, hD, hfin, hfx⟩ ↦ ⟨f ⁻¹' D, f.definable₁_preimage hD, hfin.preimage f.injective.injOn,
    hfx⟩,
   fun ⟨D₀, hD₀, hfin, hx⟩ ↦ ⟨f '' D₀, f.definable₁_image_of_finite hD₀ hfin, hfin.image f,
    ⟨x, hx, rfl⟩⟩⟩

/-- Every elementary embedding `f : M ↪ₑ[L] N` commutes with algebraic closure:
`L.acl N (f '' A) = f '' L.acl M A`. -/
theorem ElementaryEmbedding.image_acl {N : Type w'} [L.Structure N] (f : M ↪ₑ[L] N) (A : Set M) :
    L.acl N (f '' A) = f '' L.acl M A := Set.ext fun y ↦
  ⟨fun hy ↦ let ⟨x, hx⟩ := (f.range.acl_eq ▸ (L.acl N).monotone (image_subset_range f A) hy :
    y ∈ (f.range : Set N)); ⟨x, f.mem_acl_image_iff.mp (hx ▸ hy), hx⟩,
   fun ⟨_, hx, hxy⟩ ↦ hxy ▸ f.mem_acl_image_iff.mpr hx⟩

/-- Every `L`-isomorphism `e : M ≃[L] N` commutes with definable closure. -/
theorem Equiv.image_dcl {N : Type w'} [L.Structure N] (e : M ≃[L] N) (A : Set M) :
    L.dcl N (e '' A) = e '' L.dcl M A := e.toElementaryEmbedding.image_dcl A

/-- Every `L`-isomorphism `e : M ≃[L] N` commutes with algebraic closure. -/
theorem Equiv.image_acl {N : Type w'} [L.Structure N] (e : M ≃[L] N) (A : Set M) :
    L.acl N (e '' A) = e '' L.acl M A := e.toElementaryEmbedding.image_acl A

/-- Lift an `L`-automorphism `e : M ≃[L] M` fixing `A ⊆ M` pointwise to `M ≃[L[[A]]] M`. -/
def Equiv.withConstants (e : M ≃[L] M) {A : Set M} (heA : ∀ x ∈ A, e x = x) : M ≃[L[[A]]] M where
  toEquiv := e.toEquiv
  map_fun' := fun {m} f x ↦ match f with
    | .inl f => e.map_fun' f x
    | .inr c => match m with | 0 => heA c.1 c.2 | _ + 1 => isEmptyElim c
  map_rel' := fun {_} R x ↦ match R with | .inl R => e.map_rel' R x | .inr R => isEmptyElim R

/-- Forward evaluation of the constant-expanded automorphism `e.withConstants heA`. -/
@[simp, grind =] theorem Equiv.withConstants_apply (e : M ≃[L] M) {A : Set M}
    (heA : ∀ x ∈ A, e x = x) (x : M) : e.withConstants heA x = e x := rfl

/-- Inverse evaluation of the constant-expanded automorphism `e.withConstants heA`. -/
@[simp, grind =] theorem Equiv.withConstants_symm_apply (e : M ≃[L] M) {A : Set M}
    (heA : ∀ x ∈ A, e x = x) (x : M) : (e.withConstants heA).symm x = e.symm x := rfl

private lemma Equiv.mem_of_definable₁ (e : M ≃[L] M) {A D : Set M} (he : ∀ a ∈ A, e a = a)
    (hD : A.Definable₁ L D) {x : M} (hx : x ∈ D) : e x ∈ D := by
  obtain ⟨φ, hφ⟩ := hD
  have h1 : ![x] ∈ ({v : Fin 1 → M | v 0 ∈ D} : Set (Fin 1 → M)) := hx
  rw [hφ, Set.mem_ofPred, ← StrongHomClass.realize_formula (e.withConstants he) φ] at h1
  have h2 : ![e x] ∈ Set.ofPred φ.Realize := by
    rw [Set.mem_ofPred]; convert h1 using 1; ext i; simp [Subsingleton.elim i 0]
  rwa [← hφ] at h2

/-- Every `L`-automorphism `e : M ≃[L] M` fixing `A` pointwise fixes `L.dcl M A` pointwise. -/
theorem Equiv.dcl_pointwise_fixpoint (e : M ≃[L] M) {A : Set M}
    (he : ∀ a ∈ A, e a = a) {x : M} (hx : x ∈ L.dcl M A) : e x = x :=
  mem_singleton_iff.mp (e.mem_of_definable₁ he hx (mem_singleton x))

/-- Every `L`-automorphism `e : M ≃[L] M` fixing `A` pointwise stabilizes `L.acl M A` setwise. -/
theorem Equiv.acl_setwise_invariant (e : M ≃[L] M) {A : Set M} (he : ∀ a ∈ A, e a = a) :
    e '' L.acl M A = L.acl M A := by
  have hA : e '' A = A := Set.ext fun y ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, he x hx], fun hy ↦ ⟨y, hy, he y hy⟩⟩
  rw [← e.image_acl, hA]

end ClosureOperators

section ExpansionAndSeparation

universe u v u' v' w

/-- Monotonicity of definable closure under language expansions `ϕ : L →ᴸ L'`. -/
theorem LHom.dcl_subset {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
    [L.Structure M] [Structure L' M] (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] (A : Set M) :
    L.dcl M A ⊆ L'.dcl M A := fun _ hx ↦ Set.Definable.map_expansion hx ϕ

/-- Monotonicity of algebraic closure under language expansions `ϕ : L →ᴸ L'`. -/
theorem LHom.acl_subset {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
    [L.Structure M] [Structure L' M] (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] (A : Set M) :
    L.acl M A ⊆ L'.acl M A :=
  fun _ ⟨D, hD, hfin, hx⟩ ↦ ⟨D, Set.Definable.map_expansion hD ϕ, hfin, hx⟩

/-- On any nontrivial carrier `M` over `Language.empty`, `Language.empty.dcl M ∅ = ∅`. -/
theorem dcl_empty_eq_empty (M : Type w) [Nontrivial M] [Language.empty.Structure M] :
    Language.empty.dcl M ∅ = ∅ := by
  classical
  ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
  obtain ⟨y, hy⟩ := exists_ne x
  let e : M ≃[Language.empty] M := StrongHomClass.toEquiv (_root_.Equiv.swap x y)
  have hfix : _root_.Equiv.swap x y x = x := e.dcl_pointwise_fixpoint (by simp) hx
  rw [_root_.Equiv.swap_apply_left] at hfix; exact hy hfix

/-- On `Fin 2` equipped with `Language.emptyStructure`, the definable closure of `∅` is `∅`. -/
theorem dcl_empty_fin_two_eq_empty : @dcl Language.empty (Fin 2) emptyStructure ∅ = ∅ := by
  let _ : Language.empty.Structure (Fin 2) := emptyStructure; exact dcl_empty_eq_empty (Fin 2)

/-- On `Fin 2` equipped with `Language.emptyStructure`, `acl ∅ = Set.univ`. -/
theorem acl_empty_fin_two_eq_univ : @acl Language.empty (Fin 2) emptyStructure ∅ = Set.univ := by
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  exact eq_univ_of_forall fun x ↦ ⟨Set.univ, Set.definable_univ, finite_univ, mem_univ x⟩

/-- Strict separation `Language.empty.dcl (Fin 2) ∅ ⊂ Language.empty.acl (Fin 2) ∅`. -/
theorem dcl_empty_ssubset_acl_empty_fin_two :
    @dcl Language.empty (Fin 2) emptyStructure ∅ ⊂
      @acl Language.empty (Fin 2) emptyStructure ∅ := by
  rw [dcl_empty_fin_two_eq_empty, acl_empty_fin_two_eq_univ]
  exact empty_ssubset.mpr ⟨0, mem_univ 0⟩

end ExpansionAndSeparation

/-! ### 3. Minimal and Strongly Minimal Structures and Algebraic-Closure Pregeometries -/

section MinimalAndStronglyMinimal

/- Explicit universe variables allow `L : Language.{u, v}`, `M : Type w`, and `N : Type w'` to live
in independent universes while compactness constructs models in `Type (max u v w)`. -/
universe u v w w'

section GeneralLanguage

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma definable₁_union_singleton_iff {A : Set M} {b : M} {D : Set M} :
    (A ∪ {b}).Definable₁ L D ↔ ∃ ψ : L.Formula ((A ⊕ Fin 1) ⊕ Fin 1),
      D = {x : M | ψ.Realize (Sum.elim (Sum.elim (Subtype.val : A → M) ![b]) ![x])} := by
  rw [definable₁_iff_exists_formula_sum]
  constructor
  · rintro ⟨φ, hφ⟩; classical
    let g : ↥(A ∪ {b}) → A ⊕ Fin 1 := fun z ↦
      if hz : z.1 ∈ A then Sum.inl ⟨z.1, hz⟩ else Sum.inr 0
    refine ⟨φ.relabel (Sum.map g id), Set.ext fun x ↦ (hφ x).trans ?_⟩
    simp only [Formula.realize_relabel]
    refine Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ ?_))
    rcases p with z | i
    · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, g]
      split_ifs with hz; · rfl
      exact (z.2.resolve_left hz).symm ▸ rfl
    · simp [Subsingleton.elim i 0]
  · rintro ⟨ψ, rfl⟩
    let f : A ⊕ Fin 1 → ↥(A ∪ {b}) :=
      Sum.elim (fun a ↦ ⟨a.1, subset_union_left a.2⟩) (fun _ ↦ ⟨b, subset_union_right rfl⟩)
    refine ⟨ψ.relabel (Sum.map f id), fun x ↦ ?_⟩
    simp only [Set.mem_ofPred, Formula.realize_relabel]
    exact Eq.to_iff (congr_arg ψ.Realize (funext fun q ↦ match q with
      | .inl (.inl _) => rfl
      | .inl (.inr j) => by simp [f, Subsingleton.elim j 0]
      | .inr i => by simp [Subsingleton.elim i 0]))

private def swapLastVar (α : Type*) : (α ⊕ Fin 1) ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 1
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr i) => .inr i
  | .inr j => .inl (.inr j)

private lemma realize_relabel_swapLastVar {α : Type*} (ψ : L.Formula ((α ⊕ Fin 1) ⊕ Fin 1))
    (u : α → M) (y x : M) :
    (ψ.relabel (swapLastVar α)).Realize (Sum.elim (Sum.elim u ![y]) ![x]) ↔
      ψ.Realize (Sum.elim (Sum.elim u ![x]) ![y]) := by
  rw [Formula.realize_relabel]
  exact Eq.to_iff (congr_arg ψ.Realize (funext fun q ↦ match q with
    | .inl (.inl _) => rfl
    | .inl (.inr i) => by simp [swapLastVar, Subsingleton.elim i 0]
    | .inr j => by simp [swapLastVar, Subsingleton.elim j 0]))

/-- If every `M`-definable unary subset `D ⊆ M` is finite or cofinite, then `L.acl M` satisfies the
Steinitz exchange property. -/
theorem hasSteinitzExchange_acl_of_forall_definable₁
    (hmin : ∀ D : Set M, (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite) :
    (L.acl M).HasSteinitzExchange := by
  rw [ClosureOperator.hasSteinitzExchange_iff]
  rintro A a b ⟨ha_mem, ha_not⟩
  by_cases hfinM : Finite M
  · exact (ha_not ⟨Set.univ, Set.definable_univ, finite_univ, trivial⟩).elim
  have : Infinite M := not_finite_iff_infinite.mp hfinM
  obtain ⟨D₀, hD₀_def, hD₀_fin, haD₀⟩ := ha_mem
  obtain ⟨ψ₀, rfl⟩ := definable₁_union_singleton_iff.mp hD₀_def
  let k : ℕ := hD₀_fin.toFinset.card
  let uA : A → M := Subtype.val
  let θ : L.Formula ((A ⊕ Fin 1) ⊕ Fin 1) := ψ₀ ⊓ (fiberCardLeFormula ψ₀ k).relabel Sum.inl
  have hb_card : (fiberCardLeFormula ψ₀ k).Realize (Sum.elim uA ![b]) :=
    realize_fiberCardLeFormula_of_card_le ψ₀ hD₀_fin le_rfl fun _ hy ↦ hy
  have hθ_ab : θ.Realize (Sum.elim (Sum.elim uA ![b]) ![a]) :=
    Formula.realize_inf.mpr ⟨haD₀, by simpa [Formula.realize_relabel] using hb_card⟩
  let E : Set M := {y : M | θ.Realize (Sum.elim (Sum.elim uA ![y]) ![a])}
  have hE_def : (A ∪ {a}).Definable₁ L E := definable₁_union_singleton_iff.mpr
    ⟨θ.relabel (swapLastVar A), Set.ext fun y ↦ (realize_relabel_swapLastVar θ uA a y).symm⟩
  rcases hmin E (hE_def.mono (subset_univ _)) with hE_fin | hEc_fin
  · exact ⟨E, hE_def, hE_fin, hθ_ab⟩
  · let m : ℕ := hEc_fin.toFinset.card
    let φF : L.Formula (A ⊕ Fin 1) := fiberCardLeFormula (θ.relabel (swapLastVar A)).not m
    let F : Set M := {x : M | φF.Realize (Sum.elim uA ![x])}
    have haF : a ∈ F := realize_fiberCardLeFormula_of_card_le _ hEc_fin le_rfl fun y hy ↦ by
      simpa only [E, Set.mem_compl_iff, Set.mem_ofPred, Formula.realize_not,
        realize_relabel_swapLastVar] using hy
    have hF_inf : Infinite F := Set.infinite_coe_iff.mpr fun hF_fin ↦
      ha_not ⟨F, definable₁_fiber id φF, hF_fin, haF⟩
    let emb : Fin (k + 1) ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
    have hunion_fin : (⋃ i : Fin (k + 1),
        {y : M | ¬ θ.Realize (Sum.elim (Sum.elim uA ![y]) ![(emb i).1])}).Finite :=
      finite_iUnion fun i ↦ (finite_of_realize_fiberCardLeFormula (emb i).2).subset fun y hy ↦ by
        simpa only [Set.mem_ofPred, Formula.realize_not, realize_relabel_swapLastVar] using hy
    obtain ⟨y₀, -, hy₀_nmem⟩ := (infinite_univ.sdiff hunion_fin).nonempty
    have hy₀_all : ∀ i : Fin (k + 1), θ.Realize (Sum.elim (Sum.elim uA ![y₀]) ![(emb i).1]) :=
      fun i ↦ Classical.not_not.mp fun hn ↦ hy₀_nmem (mem_iUnion.mpr ⟨i, hn⟩)
    have hy₀_card : (fiberCardLeFormula ψ₀ k).Realize (Sum.elim uA ![y₀]) := by
      simpa [Formula.realize_relabel] using (Formula.realize_inf.mp (hy₀_all 0)).2
    obtain ⟨i, j, hij, heq⟩ := (realize_fiberCardLeFormula ψ₀ k _).mp hy₀_card
      (fun i ↦ (emb i).1) fun i ↦ (Formula.realize_inf.mp (hy₀_all i)).1
    exact (hij (emb.injective (Subtype.ext heq))).elim

/-- If every `M`-definable unary subset `D ⊆ M` is finite or cofinite, then `L.acl M` is a
pregeometry on `M`. -/
theorem isPregeometry_acl_of_forall_definable₁
    (hmin : ∀ D : Set M, (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite) :
    (L.acl M).IsPregeometry :=
  ⟨isFinitary_acl, hasSteinitzExchange_acl_of_forall_definable₁ hmin⟩

variable (L M) in
/-- An `L`-structure `M` is *minimal* (`FirstOrder.Language.IsMinimal`) if `M` is infinite and every
`M`-definable unary subset `D ⊆ M` is either finite or cofinite. -/
def IsMinimal : Prop :=
  Infinite M ∧ ∀ D : Set M, (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite

/-- Definitional unfolding of `FirstOrder.Language.IsMinimal`. -/
theorem isMinimal_def :
    L.IsMinimal M =
      (Infinite M ∧ ∀ D : Set M, (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite) := rfl

/-- Propositional unfolding of `FirstOrder.Language.IsMinimal`. -/
@[grind =] theorem isMinimal_iff :
    L.IsMinimal M ↔
      Infinite M ∧ ∀ D : Set M, (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite :=
  Iff.rfl

variable (L M) in
/-- An `L`-structure `M` is *strongly minimal* (`FirstOrder.Language.IsStronglyMinimal`) if `M` is
infinite and for every `n : ℕ` and `φ : L.Formula (Fin n ⊕ Fin 1)` there exists `k : ℕ` such that
for every `u : Fin n → M`, `{y : M | φ(u, y)}.encard ≤ k` or `{y : M | ¬ φ(u, y)}.encard ≤ k`. -/
def IsStronglyMinimal : Prop :=
  Infinite M ∧ ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), ∃ k : ℕ,
    ∀ u : Fin n → M,
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k ∨
        {y : M | ¬ φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k

/-- Definitional unfolding of `FirstOrder.Language.IsStronglyMinimal`. -/
theorem isStronglyMinimal_def : L.IsStronglyMinimal M = (Infinite M ∧
    ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), ∃ k : ℕ, ∀ u : Fin n → M,
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k ∨
        {y : M | ¬ φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k) := rfl

/-- Propositional unfolding of `FirstOrder.Language.IsStronglyMinimal`. -/
@[grind =] theorem isStronglyMinimal_iff : L.IsStronglyMinimal M ↔ Infinite M ∧
    ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), ∃ k : ℕ, ∀ u : Fin n → M,
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k ∨
        {y : M | ¬ φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k := Iff.rfl

/-- Characterization of `FirstOrder.Language.IsStronglyMinimal` via `fiberCardLeFormula`. -/
theorem isStronglyMinimal_iff_fiberCardLeFormula :
    L.IsStronglyMinimal M ↔
      Infinite M ∧ ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), ∃ k : ℕ,
        ∀ u : Fin n → M,
          (fiberCardLeFormula φ k).Realize u ∨ (fiberCardLeFormula φ.not k).Realize u := by
  refine and_congr_right fun _ ↦ forall₂_congr fun n φ ↦ exists_congr fun k ↦
    forall_congr' fun u ↦ ?_
  rw [realize_fiberCardLeFormula_iff_encard_le, realize_fiberCardLeFormula_iff_encard_le]
  simp only [Formula.realize_not]

/-- Every strongly minimal `L`-structure is minimal. -/
theorem IsStronglyMinimal.isMinimal (h : L.IsStronglyMinimal M) : L.IsMinimal M := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  obtain ⟨A₀, -, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨φ, hφ⟩ := definable₁_iff_exists_formula_sum.mp hD₀
  let e : ↥(A₀ : Set M) ≃ Fin A₀.card := A₀.equivFin
  let ψ : L.Formula (Fin A₀.card ⊕ Fin 1) := φ.relabel (Sum.map ⇑e id)
  obtain ⟨k, hk⟩ := h.2 A₀.card ψ
  let u : Fin A₀.card → M := fun i ↦ (e.symm i).1
  have hmem : ∀ y : M, y ∈ D ↔ ψ.Realize (Sum.elim u (fun _ ↦ y)) := fun y ↦ by
    simp only [ψ, Formula.realize_relabel]
    refine (hφ y).trans (Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ match p with
      | .inl a => congr_arg Subtype.val (e.symm_apply_apply a).symm
      | .inr i => by simp [Subsingleton.elim i 0])))
  rcases hk u with hpos | hneg
  · exact Or.inl ((finite_of_encard_le_coe hpos).subset fun y hy ↦ (hmem y).mp hy)
  · exact Or.inr ((finite_of_encard_le_coe hneg).subset fun y hy ↦ mt (hmem y).mpr hy)

/-- In any minimal `L`-structure `M`, `L.acl M` is a pregeometry on `M`. -/
theorem IsMinimal.isPregeometry_acl (h : L.IsMinimal M) : (L.acl M).IsPregeometry :=
  isPregeometry_acl_of_forall_definable₁ h.2

/-- In any strongly minimal `L`-structure `M`, `L.acl M` is a pregeometry on `M`. -/
theorem IsStronglyMinimal.isPregeometry_acl (h : L.IsStronglyMinimal M) :
    (L.acl M).IsPregeometry := h.isMinimal.isPregeometry_acl

private lemma realize_iAlls_fiberCardLeFormula_sup {P : Type*} [L.Structure P] {n k : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin 1)) : P ⊨ (Formula.iAlls (Fin n)
      ((fiberCardLeFormula φ k ⊔ fiberCardLeFormula φ.not k).relabel Sum.inr)) ↔
      ∀ u : Fin n → P,
        (fiberCardLeFormula φ k).Realize u ∨ (fiberCardLeFormula φ.not k).Realize u := by
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel, Formula.realize_sup]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- Strong minimality is invariant under elementary equivalence `M ≅[L] N` across arbitrary carrier
universes. -/
theorem ElementarilyEquivalent.isStronglyMinimal_iff {N : Type w'} [L.Structure N]
    (hee : M ≅[L] N) : L.IsStronglyMinimal M ↔ L.IsStronglyMinimal N := by
  rw [isStronglyMinimal_iff_fiberCardLeFormula, isStronglyMinimal_iff_fiberCardLeFormula]
  refine and_congr hee.infinite_iff (forall₂_congr fun n φ ↦ exists_congr fun k ↦ ?_)
  rw [← realize_iAlls_fiberCardLeFormula_sup, ← realize_iAlls_fiberCardLeFormula_sup,
    hee.realize_sentence]

/-- Naming arbitrary constants from `A ⊆ M` preserves strong minimality. -/
theorem IsStronglyMinimal.withConstants (h : L.IsStronglyMinimal M) (A : Set M) :
    (L[[A]]).IsStronglyMinimal M := by
  rw [isStronglyMinimal_iff_fiberCardLeFormula] at h ⊢
  refine ⟨h.1, fun n φ ↦ ?_⟩
  have hdef : A.Definable L {w : Fin n ⊕ Fin 1 → M | φ.Realize w} :=
    Set.definable_iff_empty_definable_with_params.mpr (Set.empty_definable_iff.mpr ⟨φ, rfl⟩)
  obtain ⟨A₀, -, hdef₀⟩ := Set.definable_iff_finitely_definable.mp hdef
  obtain ⟨ψ₀, hψ₀⟩ := Set.definable_iff_exists_formula_sum.mp hdef₀
  let eA : ↥(A₀ : Set M) ≃ Fin A₀.card := A₀.equivFin
  let eVar : ↥(A₀ : Set M) ⊕ (Fin n ⊕ Fin 1) ≃ Fin (A₀.card + n) ⊕ Fin 1 :=
    (_root_.Equiv.sumAssoc _ _ _).symm.trans
      (_root_.Equiv.sumCongr ((_root_.Equiv.sumCongr eA (_root_.Equiv.refl _)).trans
        finSumFinEquiv) (_root_.Equiv.refl _))
  obtain ⟨k, hk⟩ := h.2 (A₀.card + n) (ψ₀.relabel ⇑eVar)
  refine ⟨k, fun u ↦ ?_⟩
  let u' : Fin (A₀.card + n) → M :=
    Sum.elim (fun i ↦ (eA.symm i).1) u ∘ ⇑finSumFinEquiv.symm
  have hiff : ∀ y : M, φ.Realize (Sum.elim u ![y]) ↔
      (ψ₀.relabel ⇑eVar).Realize (Sum.elim u' ![y]) := fun y ↦ by
    have hy := congr_arg (Sum.elim u ![y] ∈ ·) hψ₀
    simp only [Set.mem_ofPred, Formula.realize_relabel] at hy ⊢
    refine hy.to_iff.trans (Eq.to_iff (congr_arg ψ₀.Realize ?_))
    ext (a | p); · simp [eVar, u']
    rcases p with _ | _ <;> simp [eVar, u']
  rcases hk u' with hpos | hneg
  · exact Or.inl ((realize_fiberCardLeFormula _ k u).mpr fun z hz ↦
      (realize_fiberCardLeFormula _ k u').mp hpos z fun i ↦ (hiff (z i)).mp (hz i))
  · exact Or.inr ((realize_fiberCardLeFormula _ k u).mpr fun z hz ↦
      (realize_fiberCardLeFormula _ k u').mp hneg z fun i ↦
        Formula.realize_not.mpr (mt (hiff (z i)).mpr (Formula.realize_not.mp (hz i))))

variable (L M) in
private lemma elementarilyEquivalent_of_model_completeTheory (N : Type*) [L.Structure N]
    [N ⊨ L.completeTheory M] : M ≅[L] N :=
  elementarilyEquivalent_iff.mpr fun σ ↦ (L.realize_iff_of_model_completeTheory M N σ).symm

private lemma exists_model_in_max_univ [Nonempty M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N), M ≅[L] N := by
  let L₀ : Language.{max u w, v} := L.sum (Language.constantsOn PUnit.{w + 1})
  let ι₀ : L →ᴸ L₀ := LHom.sumInl
  let : (Language.constantsOn PUnit.{w + 1}).Structure M :=
    constantsOn.structure (fun _ ↦ Classical.arbitrary M)
  let : L₀.Structure M := L.sumStructure _ M
  have : ι₀.IsExpansionOn M := LHom.sumInl_isExpansionOn M
  have : M ⊨ ι₀.onTheory (L.completeTheory M) := (ι₀.onTheory_model _).mpr inferInstance
  obtain ⟨N₀⟩ := Theory.Model.isSatisfiable (T := ι₀.onTheory (L.completeTheory M)) M
  let : L.Structure N₀ := ι₀.reduct N₀
  have : ι₀.IsExpansionOn N₀ := ι₀.isExpansionOn_reduct N₀
  have : (N₀ : Type (max u v w)) ⊨ L.completeTheory M := (ι₀.onTheory_model _).mp N₀.is_model
  exact ⟨N₀, inferInstance, elementarilyEquivalent_of_model_completeTheory L M N₀⟩

/-- If every `L`-structure `N : Type (max u v w)` elementarily equivalent to `M` is minimal, then
`M` is strongly minimal. -/
theorem isStronglyMinimal_of_forall_elementarilyEquivalent_isMinimal
    (h : ∀ (N : Type (max u v w)) [L.Structure N], M ≅[L] N → L.IsMinimal N) :
    L.IsStronglyMinimal M := by
  rcases isEmpty_or_nonempty M with _ | _
  · let e : M ≃ PEmpty.{max u v w + 1} := _root_.Equiv.equivOfIsEmpty M PEmpty
    let : L.Structure PEmpty.{max u v w + 1} := e.inducedStructure
    exact (IsEmpty.false (h _ (@Equiv.inducedStructureEquiv L M _ _
      e).toElementaryEmbedding.elementarilyEquivalent).1.nonempty.some).elim
  obtain ⟨N₀, _, hee₀⟩ := exists_model_in_max_univ (L := L) (M := M)
  rw [isStronglyMinimal_iff_fiberCardLeFormula]
  refine ⟨hee₀.infinite_iff.mpr (h N₀ hee₀).1, fun n φ ↦ ?_⟩
  by_contra! hno
  let CType : Type w := ULift.{w} (Fin n)
  let L' : Language.{max u w, v} := L.sum (Language.constantsOn CType)
  let ι : L →ᴸ L' := LHom.sumInl
  let cTerm : Fin n → L'.Term Empty := fun i ↦ Constants.term (Sum.inr (ULift.up i))
  let σ : ℕ → L'.Sentence := fun k ↦ (((ι.onFormula (fiberCardLeFormula φ k)).subst cTerm) ⊔
    ((ι.onFormula (fiberCardLeFormula φ.not k)).subst cTerm)).not
  have hfsat : (ι.onTheory (L.completeTheory M) ∪ range σ).IsFinitelySatisfiable := fun T₀ hT ↦ by
    classical
    let idx : L'.Sentence → ℕ := fun s ↦ if hs : ∃ k, σ k = s then hs.choose else 0
    obtain ⟨u, hupos, huneg⟩ := hno (T₀.sup idx)
    let : (Language.constantsOn CType).Structure M := constantsOn.structure (fun c ↦ u c.down)
    let : L'.Structure M := L.sumStructure (Language.constantsOn CType) M
    have : ι.IsExpansionOn M := LHom.sumInl_isExpansionOn M
    have hsubstM (ψ : L.Formula (Fin n)) : M ⊨ (ι.onFormula ψ).subst cTerm ↔ ψ.Realize u := by
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        LHom.realize_onFormula]; rfl
    have : M ⊨ (T₀ : L'.Theory) := ⟨fun ψ hψ ↦ by
      rcases hT hψ with ⟨τ, hτ, rfl⟩ | hrange
      · exact (ι.realize_onSentence M τ).mpr hτ
      · have hex : ∃ k, σ k = ψ := mem_range.mp hrange
        have hk_eq : σ (idx ψ) = ψ := by simpa only [idx, hex, ↓reduceDIte] using hex.choose_spec
        have hkK : idx ψ ≤ T₀.sup idx := Finset.le_sup (f := idx) hψ
        rw [← hk_eq, Sentence.Realize, Formula.realize_not, Formula.realize_sup]
        exact not_or.mpr ⟨fun hp ↦ hupos (realize_fiberCardLeFormula_mono hkK
          ((hsubstM _).mp hp)), fun hn ↦ huneg (realize_fiberCardLeFormula_mono hkK
          ((hsubstM _).mp hn))⟩⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨N'⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfsat
  let : L.Structure N' := ι.reduct N'
  have : ι.IsExpansionOn N' := ι.isExpansionOn_reduct N'
  have : (N' : Type (max u v w)) ⊨ L.completeTheory M :=
    (ι.onTheory_model (L.completeTheory M)).mp (N'.is_model.mono subset_union_left)
  let uN : Fin n → N' := fun i ↦ (cTerm i).realize default
  have hsubstN (ψ : L.Formula (Fin n)) : N' ⊨ (ι.onFormula ψ).subst cTerm ↔ ψ.Realize uN := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
      LHom.realize_onFormula]
  have hnot (k : ℕ) := mt (Or.imp (hsubstN _).mpr (hsubstN _).mpr) (by
    simpa only [σ, Sentence.Realize, Formula.realize_not, Formula.realize_sup] using
      N'.is_model.realize_of_mem (σ k) (Or.inr ⟨k, rfl⟩))
  rcases (h N' (elementarilyEquivalent_of_model_completeTheory L M N')).2
    {y : N' | φ.Realize (Sum.elim uN ![y])}
    (definable₁_fiber (A := Set.univ) (fun i ↦ ⟨uN i, trivial⟩) φ) with hfin | hcfin
  · exact hnot _ (Or.inl (realize_fiberCardLeFormula_of_card_le φ hfin le_rfl fun _ hy ↦ hy))
  · exact hnot _ (Or.inr (realize_fiberCardLeFormula_of_card_le φ.not hcfin le_rfl
      fun _ hy ↦ Formula.realize_not.mp hy))

/-- First-order compactness characterization of strong minimality: an `L`-structure `M : Type w`
with `L : Language.{u, v}` is strongly minimal if and only if every `L`-structure
`N : Type (max u v w)` elementarily equivalent to `M` is minimal. -/
theorem isStronglyMinimal_iff_forall_elementarilyEquivalent_isMinimal :
    L.IsStronglyMinimal M ↔
      ∀ (N : Type (max u v w)) [L.Structure N], M ≅[L] N → L.IsMinimal N :=
  ⟨fun hM _ _ hee ↦ (hee.isStronglyMinimal_iff.mp hM).isMinimal,
    isStronglyMinimal_of_forall_elementarilyEquivalent_isMinimal⟩

variable (L) in
/-- Naming a constant `a₀ : M` produces a non-identity algebraic closure operator
`(L[[({a₀} : Set M)]]).acl M ≠ ClosureOperator.id (Set M)`, since `a₀ ∈ acl(∅)`. -/
theorem acl_withConstants_singleton_ne_id (a₀ : M) :
    (L[[({a₀} : Set M)]]).acl M ≠ ClosureOperator.id (Set M) := fun hEq ↦ by
  have hmem : a₀ ∈ (L[[({a₀} : Set M)]]).acl M ∅ :=
    dcl_subset_acl ∅ <| Substructure.closure_subset_dcl ∅ <| by
      rw [Substructure.coe_closure_eq_range_term_realize]
      exact ⟨Constants.term (Sum.inr (⟨a₀, rfl⟩ : ({a₀} : Set M))), rfl⟩
  rw [hEq] at hmem; exact hmem

end GeneralLanguage

/-! ### 4. Concrete Witnesses: Pure Sets, Constant Expansions on `ℤ`, and `(ℚ, ≤)` -/

/-- Every infinite structure `M` over the empty language `Language.empty` is minimal. -/
theorem isMinimal_empty_of_infinite (M : Type w) [Infinite M] [Language.empty.Structure M] :
    Language.empty.IsMinimal M := by
  refine ⟨‹Infinite M›, fun D hD ↦ ?_⟩
  obtain ⟨A₀, -, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
  by_cases hex : ∃ x₀ : M, x₀ ∉ (A₀ : Set M) ∧ x₀ ∈ D
  · obtain ⟨x₀, hx₀A, hx₀D⟩ := hex
    refine Or.inr (A₀.finite_toSet.subset fun y hyD ↦ ?_)
    by_contra hyA; classical
    let e : M ≃[Language.empty] M := StrongHomClass.toEquiv (_root_.Equiv.swap x₀ y)
    have heA : ∀ a ∈ (A₀ : Set M), e a = a := fun a ha ↦
      _root_.Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hx₀A)
        (ne_of_mem_of_not_mem ha hyA)
    exact hyD (_root_.Equiv.swap_apply_left x₀ y ▸ e.mem_of_definable₁ heA hD₀ hx₀D)
  · push Not at hex
    exact Or.inl (A₀.finite_toSet.subset fun x hxD ↦ by_contra fun hxA ↦ hex x hxA hxD)

/-- Every infinite structure `M` over the empty language `Language.empty` is strongly minimal. -/
theorem isStronglyMinimal_empty_of_infinite (M : Type w) [Infinite M]
    [Language.empty.Structure M] : Language.empty.IsStronglyMinimal M :=
  isStronglyMinimal_of_forall_elementarilyEquivalent_isMinimal fun N _ hee ↦ by
    have : Infinite N := hee.infinite_iff.mp ‹Infinite M›
    exact isMinimal_empty_of_infinite N

/-- The infinite pure set `ℤ` equipped with `Language.emptyStructure` is strongly minimal. -/
theorem isStronglyMinimal_empty_int : @IsStronglyMinimal Language.empty ℤ emptyStructure := by
  let _ : Language.empty.Structure ℤ := emptyStructure
  exact isStronglyMinimal_empty_of_infinite ℤ

/-- Any infinite structure `M` over `Language.empty` expanded by a constant `a₀ : M` is strongly
minimal. -/
theorem isStronglyMinimal_empty_withConstants_singleton (M : Type w) [Infinite M]
    [Language.empty.Structure M] (a₀ : M) :
    (Language.empty[[({a₀} : Set M)]]).IsStronglyMinimal M :=
  (isStronglyMinimal_empty_of_infinite M).withConstants {a₀}

/-- The single-constant expansion `(ℤ, {0})` of `(ℤ, Language.empty)` is strongly minimal. -/
theorem isStronglyMinimal_int_zero :
    @IsStronglyMinimal (Language.empty[[({(0 : ℤ)} : Set ℤ)]]) ℤ
      (@withConstantsStructure Language.empty ℤ emptyStructure
        ({(0 : ℤ)} : Set ℤ) inferInstance) := by
  let _ : Language.empty.Structure ℤ := emptyStructure
  exact isStronglyMinimal_empty_withConstants_singleton ℤ 0

/-- On `(ℤ, {0})`, `(Language.empty[[({0} : Set ℤ)]]).acl ℤ` is a non-identity pregeometry. -/
theorem acl_int_zero_ne_id :
    @acl (Language.empty[[({(0 : ℤ)} : Set ℤ)]]) ℤ
      (@withConstantsStructure Language.empty ℤ emptyStructure ({(0 : ℤ)} : Set ℤ) inferInstance) ≠
      ClosureOperator.id (Set ℤ) := by
  let _ : Language.empty.Structure ℤ := emptyStructure
  exact acl_withConstants_singleton_ne_id Language.empty (0 : ℤ)

/-- Every unbounded linear order `(M, ≤)` (`NoMaxOrder M`, `NoMinOrder M`, `Nonempty M`) over
`Language.order` fails to be minimal, since `{x : M | a ≤ x}` is infinite and co-infinite. -/
theorem not_isMinimal_order_of_noMaxOrder_noMinOrder (M : Type w) [LinearOrder M] [NoMaxOrder M]
    [NoMinOrder M] [Nonempty M] [Language.order.Structure M] [Language.order.OrderedStructure M] :
    ¬ Language.order.IsMinimal M := by
  rintro ⟨-, hmin⟩
  let a : M := Classical.arbitrary M
  let D : Set M := {x : M | a ≤ x}
  have hD : (Set.univ : Set M).Definable₁ Language.order D :=
    (Set.definable_iff_exists_formula_sum).mpr
      ⟨leSymb.boundedFormula₂ (Term.var (Sum.inl (Sum.inl (⟨a, trivial⟩ : ↥(Set.univ : Set M)))))
        (Term.var (Sum.inl (Sum.inr 0))), Set.ext fun _ ↦ by simp [D, Formula.Realize]⟩
  rcases hmin D hD with hfin | hcfin
  · obtain ⟨m, hmD, hmax⟩ := hfin.exists_maximal ⟨a, le_rfl⟩
    obtain ⟨y, hy⟩ := exists_gt m
    exact not_le_of_gt hy (hmax (le_trans hmD hy.le) hy.le)
  · obtain ⟨a₀, ha₀⟩ := exists_lt a
    obtain ⟨m, hmDc, hmin_m⟩ := hcfin.exists_minimal ⟨a₀, not_le.mpr ha₀⟩
    obtain ⟨y, hy⟩ := exists_lt m
    exact not_le_of_gt hy (hmin_m (not_le.mpr (hy.trans (not_le.mp hmDc))) hy.le)

/-- The dense linear order `(ℚ, ≤)` equipped with `Language.orderStructure ℚ` is not minimal. -/
theorem not_isMinimal_rat_order : ¬ @IsMinimal Language.order ℚ (orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  exact not_isMinimal_order_of_noMaxOrder_noMinOrder ℚ

/-- The dense linear order `(ℚ, ≤)` equipped with `Language.orderStructure ℚ` is not strongly
minimal. -/
theorem not_isStronglyMinimal_rat_order :
    ¬ @IsStronglyMinimal Language.order ℚ (orderStructure ℚ) :=
  fun h ↦ not_isMinimal_rat_order
    (@IsStronglyMinimal.isMinimal Language.order ℚ (orderStructure ℚ) h)

/-- Non-vacuity witness for `FirstOrder.Language.IsStronglyMinimal` with non-identity `acl`. -/
theorem exists_nontrivial_isStronglyMinimal :
    ∃ (L₀ : Language.{0, 0}) (N : Type) (_ : Nontrivial N) (_ : L₀.Structure N),
      L₀.IsStronglyMinimal N ∧ L₀.acl N ≠ ClosureOperator.id (Set N) := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact ⟨Language.empty[[({(0 : ℤ)} : Set ℤ)]], ℤ, inferInstance, inferInstance,
    isStronglyMinimal_int_zero, acl_int_zero_ne_id⟩

/-- Non-vacuity witness for `FirstOrder.Language.IsMinimal` with non-identity `acl`. -/
theorem exists_nontrivial_isMinimal :
    ∃ (L₀ : Language.{0, 0}) (N : Type) (_ : Nontrivial N) (_ : L₀.Structure N),
      L₀.IsMinimal N ∧ L₀.acl N ≠ ClosureOperator.id (Set N) :=
  let ⟨L₀, N, hnt, hstr, hsm, hne⟩ := exists_nontrivial_isStronglyMinimal
  ⟨L₀, N, hnt, hstr, hsm.isMinimal, hne⟩

/-- Non-tautology witness for `FirstOrder.Language.IsMinimal` on an infinite nontrivial carrier. -/
theorem exists_nontrivial_not_isMinimal :
    ∃ (L₀ : Language.{0, 0}) (N : Type) (_ : Nontrivial N) (_ : L₀.Structure N),
      Infinite N ∧ ¬ L₀.IsMinimal N :=
  ⟨Language.order, ℚ, inferInstance, orderStructure ℚ, inferInstance, not_isMinimal_rat_order⟩

/-- Non-tautology witness for `FirstOrder.Language.IsStronglyMinimal` on an infinite nontrivial
carrier. -/
theorem exists_nontrivial_not_isStronglyMinimal :
    ∃ (L₀ : Language.{0, 0}) (N : Type) (_ : Nontrivial N) (_ : L₀.Structure N),
      Infinite N ∧ ¬ L₀.IsStronglyMinimal N :=
  let ⟨L₀, N, hnt, hstr, hinf, hnot⟩ := exists_nontrivial_not_isMinimal
  ⟨L₀, N, hnt, hstr, hinf, fun h ↦ hnot h.isMinimal⟩

end MinimalAndStronglyMinimal

end FirstOrder.Language
