/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/Basic.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/Basic.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.Monotonicity

/-!
# Axiomatic Geometric O-Minimal Structures on `ℝ` and Definable Calculus

Formalizes axiomatic geometric o-minimal structures on `ℝ` (in the sense of van den Dries,
*Tame Topology and O-Minimal Structures*), establishes the definable-set
Boolean/projection/polynomial calculus, builds the relational first-order language bridge
`Real.OMinimalStructure.lang` into `FirstOrder.Language.IsOMinimal`, develops definable functions
and maps, and proves the non-definability witnesses for `ℤ ⊆ ℝ` and global `Real.sin`.

## Main declarations

- `Real.IsOMinimalCollection`, `Real.OMinimalStructure`, `Real.OMinimalStructure.definableSets`,
  `Real.OMinimalStructure.IsDefinable`, `Real.OMinimalStructure.ext`,
  `Real.OMinimalStructure.instPartialOrder`: axiomatic o-minimal structures on `ℝ`.
- `Real.OMinimalStructure.IsDefinable.*`, `Real.OMinimalStructure.isDefinable_pi_Icc`: definable-set
  Boolean, projection, polynomial, coordinate-reindexing, and compact-box calculus.
- `Real.OMinimalStructure.lang`, `Real.OMinimalStructure.definable_lang_iff`,
  `Real.OMinimalStructure.instLangIsOMinimal`: first-order language bridge to
  `FirstOrder.Language.IsOMinimal`.
- `Real.OMinimalStructure.IsDefinableFun`, `Real.OMinimalStructure.IsDefinableMap`,
  `Real.OMinimalStructure.IsDefinableFun.*`, `Real.OMinimalStructure.IsDefinableMap.comp`:
  definable functions and maps and their algebraic and compositional calculus.
- `Real.OMinimalStructure.not_isDefinable_intCast`,
  `Real.OMinimalStructure.not_isDefinableFun_sin`: non-definability of `ℤ` and global `Real.sin`.
-/

@[expose] public section

namespace Real

open Set MvPolynomial

/-! ### Axiomatic Geometric O-Minimal Structures on `ℝ` -/

/-- A graded family `S n ⊆ 𝒫(ℝ^n)` forms an *o-minimal collection expanding the real ordered field*
(in the sense of van den Dries, *Tame Topology and O-Minimal Structures*). -/
def IsOMinimalCollection (S : ∀ n : ℕ, Set (Set (Fin n → ℝ))) : Prop :=
  (∀ n, (∅ : Set (Fin n → ℝ)) ∈ S n) ∧ (∀ n A, A ∈ S n → Aᶜ ∈ S n) ∧
  (∀ n A B, A ∈ S n → B ∈ S n → A ∪ B ∈ S n) ∧
  (∀ n A, A ∈ S n → {z : Fin (n + 1) → ℝ | Fin.init z ∈ A} ∈ S (n + 1)) ∧
  (∀ n A, A ∈ S n → {z : Fin (n + 1) → ℝ | (fun i ↦ z i.succ) ∈ A} ∈ S (n + 1)) ∧
  (∀ n A, A ∈ S (n + 1) → {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} ∈ S n) ∧
  (∀ (n : ℕ) (i j : Fin n), {x : Fin n → ℝ | x i < x j} ∈ S n) ∧
  (∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ), {x : Fin n → ℝ | MvPolynomial.eval x P = 0} ∈ S n) ∧
  (∀ A ∈ S 1, ({t : ℝ | ![t] ∈ A}).IsFiniteUnionOfPointsAndIntervals)

/-- Unfolding characterization of `Real.IsOMinimalCollection`. -/
@[simp, grind =] lemma isOMinimalCollection_iff {S : ∀ n : ℕ, Set (Set (Fin n → ℝ))} :
    IsOMinimalCollection S ↔
      (∀ n, (∅ : Set (Fin n → ℝ)) ∈ S n) ∧ (∀ n A, A ∈ S n → Aᶜ ∈ S n) ∧
      (∀ n A B, A ∈ S n → B ∈ S n → A ∪ B ∈ S n) ∧
      (∀ n A, A ∈ S n → {z : Fin (n + 1) → ℝ | Fin.init z ∈ A} ∈ S (n + 1)) ∧
      (∀ n A, A ∈ S n → {z : Fin (n + 1) → ℝ | (fun i ↦ z i.succ) ∈ A} ∈ S (n + 1)) ∧
      (∀ n A, A ∈ S (n + 1) → {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} ∈ S n) ∧
      (∀ (n : ℕ) (i j : Fin n), {x : Fin n → ℝ | x i < x j} ∈ S n) ∧
      (∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ),
        {x : Fin n → ℝ | MvPolynomial.eval x P = 0} ∈ S n) ∧
      (∀ A ∈ S 1, ({t : ℝ | ![t] ∈ A}).IsFiniteUnionOfPointsAndIntervals) := Iff.rfl

/-- An *o-minimal structure on `ℝ`* expanding the real ordered field, packaged as a subtype of
graded families of subsets of `Fin n → ℝ` satisfying `Real.IsOMinimalCollection`. -/
def OMinimalStructure : Type := {S : ∀ n : ℕ, Set (Set (Fin n → ℝ)) // IsOMinimalCollection S}

namespace OMinimalStructure

/-- The family of `n`-ary definable subsets of `Fin n → ℝ` belonging to `D`. -/
def definableSets (D : OMinimalStructure) (n : ℕ) : Set (Set (Fin n → ℝ)) := D.1 n

lemma definableSets_def (D : OMinimalStructure) (n : ℕ) : D.definableSets n = D.1 n := rfl

/-- A subset `A ⊆ (Fin n → ℝ)` is *definable in `D`* if `A ∈ D.definableSets n`. -/
def IsDefinable (D : OMinimalStructure) {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  A ∈ D.definableSets n

@[simp, grind =] lemma isDefinable_iff {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)} :
    D.IsDefinable A ↔ A ∈ D.definableSets n := Iff.rfl

/-- Extensionality for `Real.OMinimalStructure`. -/
@[ext] theorem ext {D₁ D₂ : OMinimalStructure}
    (h : ∀ n (A : Set (Fin n → ℝ)), D₁.IsDefinable A ↔ D₂.IsDefinable A) : D₁ = D₂ :=
  Subtype.ext (funext fun n ↦ Set.ext (h n))

/-- Partial order on `Real.OMinimalStructure` by arity-wise inclusion of definable sets. -/
instance instPartialOrder : PartialOrder OMinimalStructure where
  le D₁ D₂ := ∀ n, D₁.definableSets n ⊆ D₂.definableSets n
  le_refl _ _ := Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ n := (h₁₂ n).trans (h₂₃ n)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun n _ ↦ ⟨fun h ↦ h₁₂ n h, fun h ↦ h₂₁ n h⟩

lemma le_def (D₁ D₂ : OMinimalStructure) :
    (D₁ ≤ D₂) = (∀ n, D₁.definableSets n ⊆ D₂.definableSets n) := rfl

@[simp, grind =] lemma le_iff {D₁ D₂ : OMinimalStructure} :
    D₁ ≤ D₂ ↔ ∀ n (A : Set (Fin n → ℝ)), D₁.IsDefinable A → D₂.IsDefinable A := Iff.rfl

/-! ### Core Definable-Set Calculus -/

private lemma append_snoc {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (t : ℝ) :
    Fin.append x (Fin.snoc y t) = Fin.snoc (Fin.append x y) t := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (Fin.lastCases ?_ fun c ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd (m + 1) a = (Fin.castAdd m a).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right, Fin.snoc_last,
      show Fin.natAdd n (Fin.last m) = Fin.last (n + m) by ext; simp]
    exact (Fin.snoc_last (α := fun _ ↦ ℝ) t (Fin.append x y)).symm
  · rw [Fin.append_right, Fin.snoc_castSucc,
      show Fin.natAdd n c.castSucc = (Fin.natAdd n c).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_right]

private lemma append_castAdd_natAdd {n m : ℕ} (z : Fin (n + m) → ℝ) :
    Fin.append (fun i : Fin n ↦ z (Fin.castAdd m i)) (fun j : Fin m ↦ z (Fin.natAdd n j)) = z := by
  ext k; exact Fin.addCases (fun _ ↦ Fin.append_left ..) (fun _ ↦ Fin.append_right ..) k

namespace IsDefinable

variable {D : OMinimalStructure}

/-- The empty set in `Fin n → ℝ` is definable in `D`. -/
theorem empty (D : OMinimalStructure) (n : ℕ) : D.IsDefinable (∅ : Set (Fin n → ℝ)) := D.2.1 n

/-- The complement of a definable set is definable in `D`. -/
theorem compl {n : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) : D.IsDefinable Aᶜ :=
  D.2.2.1 n A hA

/-- The whole space `Set.univ` in `Fin n → ℝ` is definable in `D`. -/
theorem univ (D : OMinimalStructure) (n : ℕ) : D.IsDefinable (Set.univ : Set (Fin n → ℝ)) := by
  simpa only [compl_empty] using (empty D n).compl

/-- The union of two definable sets is definable in `D`. -/
theorem union {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : D.IsDefinable A) (hB : D.IsDefinable B) :
    D.IsDefinable (A ∪ B) := D.2.2.2.1 n A B hA hB

/-- The intersection of two definable sets is definable in `D`. -/
theorem inter {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : D.IsDefinable A) (hB : D.IsDefinable B) :
    D.IsDefinable (A ∩ B) := by
  rw [show A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ by ext x; simp]; exact (hA.compl.union hB.compl).compl

/-- The set difference of two definable sets is definable in `D`. -/
theorem sdiff {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : D.IsDefinable A) (hB : D.IsDefinable B) :
    D.IsDefinable (A \ B) := by rw [Set.sdiff_eq]; exact hA.inter hB.compl

/-- Transport of definability across set equality. -/
theorem of_eq {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : D.IsDefinable A) (heq : A = B) :
    D.IsDefinable B := heq ▸ hA

private theorem iInter_fin {k n : ℕ} {F : Fin k → Set (Fin n → ℝ)}
    (hF : ∀ i : Fin k, D.IsDefinable (F i)) : D.IsDefinable (⋂ i : Fin k, F i) := by
  induction k with
  | zero => exact (univ D n).of_eq (by ext x; simp)
  | succ k ih => exact ((hF 0).inter (ih fun i ↦ hF i.succ)).of_eq (by
      ext x; simpa only [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (x ∈ F ·)).symm)

/-- Existential projection of the last coordinate (`Fin.snoc`) preserves definability. -/
theorem exists_snoc {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} := D.2.2.2.2.2.2.1 n A hA

/-- Universal quantification over the last coordinate (`Fin.snoc`) preserves definability. -/
theorem forall_snoc {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin n → ℝ | ∀ t : ℝ, Fin.snoc x t ∈ A} :=
  hA.compl.exists_snoc.compl.of_eq (by ext x; simp)

/-- Existential projection of a trailing block of `m` coordinates (`Fin.append`) preserves
definability. -/
theorem exists_append {n m : ℕ} {A : Set (Fin (n + m) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A} := by
  induction m with
  | zero =>
    refine hA.of_eq (Set.ext fun x ↦ ?_)
    have h0 : Fin.append x (Fin.elim0 : Fin 0 → ℝ) = x := by ext i; exact Fin.append_left ..
    exact ⟨fun hx ↦ ⟨Fin.elim0, h0.symm ▸ hx⟩,
      fun ⟨y, hy⟩ ↦ by rwa [Subsingleton.elim y _, h0] at hy⟩
  | succ m ih =>
    refine (ih hA.exists_snoc).of_eq (Set.ext fun x ↦ ?_)
    exact ⟨fun ⟨y, t, h⟩ ↦ ⟨Fin.snoc y t, (append_snoc x y t).symm ▸ h⟩,
      fun ⟨y, h⟩ ↦ ⟨Fin.init y, y (Fin.last m), by rwa [← append_snoc, Fin.snoc_init_self]⟩⟩

/-- Strict coordinate comparison `{x | x i < x j}` is definable in `D`. -/
theorem lt_coord (D : OMinimalStructure) {n : ℕ} (i j : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | x i < x j} := D.2.2.2.2.2.2.2.1 n i j

/-- Non-strict coordinate comparison `{x | x i ≤ x j}` is definable in `D`. -/
theorem le_coord (D : OMinimalStructure) {n : ℕ} (i j : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | x i ≤ x j} := (lt_coord D j i).compl.of_eq (by ext x; simp)

/-- Coordinate equality `{x | x i = x j}` is definable in `D`. -/
theorem eq_coord (D : OMinimalStructure) {n : ℕ} (i j : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | x i = x j} :=
  ((le_coord D i j).inter (le_coord D j i)).of_eq (by ext x; simp [le_antisymm_iff])

/-- Every real multivariate polynomial zero locus `{x | eval x P = 0}` is definable in `D`. -/
theorem poly_zero (D : OMinimalStructure) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    D.IsDefinable {x : Fin n → ℝ | MvPolynomial.eval x P = 0} := D.2.2.2.2.2.2.2.2.1 n P

/-- Every real multivariate polynomial inequality `{x | eval x P ≤ eval x Q}` is definable in
`D`. -/
theorem poly_le (D : OMinimalStructure) {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) :
    D.IsDefinable {x : Fin n → ℝ | MvPolynomial.eval x P ≤ MvPolynomial.eval x Q} := by
  refine (poly_zero D
    (MvPolynomial.rename Fin.castSucc (Q - P) - (X (Fin.last n)) ^ 2)).exists_snoc.of_eq (by
      ext x; have hinit : ∀ t : ℝ, Fin.snoc x t ∘ Fin.castSucc = x := fun _ ↦ by ext i; simp
      simp only [mem_ofPred_eq, map_sub, map_pow, eval_rename, eval_X, Fin.snoc_last, hinit,
        sub_eq_zero]
      exact ⟨fun ⟨t, ht⟩ ↦ by linarith [sq_nonneg t],
        fun hle ↦ ⟨Real.sqrt (eval x Q - eval x P), (Real.sq_sqrt (sub_nonneg.mpr hle)).symm⟩⟩)

/-- Lower open half-space `{x | c < x i}` is definable in `D`. -/
theorem const_lt_coord (D : OMinimalStructure) {n : ℕ} (c : ℝ) (i : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | c < x i} := (poly_le D (X i) (C c)).compl.of_eq (by ext x; simp)

/-- Upper closed half-space `{x | x i ≤ c}` is definable in `D`. -/
theorem coord_le_const (D : OMinimalStructure) {n : ℕ} (i : Fin n) (c : ℝ) :
    D.IsDefinable {x : Fin n → ℝ | x i ≤ c} := (poly_le D (X i) (C c)).of_eq (by ext x; simp)

/-- Upper open half-space `{x | x i < c}` is definable in `D`. -/
theorem coord_lt_const (D : OMinimalStructure) {n : ℕ} (i : Fin n) (c : ℝ) :
    D.IsDefinable {x : Fin n → ℝ | x i < c} := (poly_le D (C c) (X i)).compl.of_eq (by ext x; simp)

/-- Lower closed half-space `{x | c ≤ x i}` is definable in `D`. -/
theorem const_le_coord (D : OMinimalStructure) {n : ℕ} (c : ℝ) (i : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | c ≤ x i} := (poly_le D (C c) (X i)).of_eq (by ext x; simp)

private theorem lift_natAdd (n : ℕ) {k : ℕ} {A : Set (Fin k → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {z : Fin (n + k) → ℝ | (fun j : Fin k ↦ z (Fin.natAdd n j)) ∈ A} := by
  have hcast : ∀ {m₁ m₂} (h : m₁ = m₂) {B : Set (Fin m₁ → ℝ)}, D.IsDefinable B →
      D.IsDefinable {z : Fin m₂ → ℝ | (fun i ↦ z (Fin.cast h i)) ∈ B} := by
    rintro _ _ rfl _ hB; exact hB
  have htail : ∀ m, D.IsDefinable
      {z : Fin (k + m) → ℝ | (fun j : Fin k ↦ z ⟨j.1 + m, by omega⟩) ∈ A} := fun m ↦ by
    induction m with | zero => exact hA | succ m ih => exact D.2.2.2.2.2.1 _ _ ih
  exact (hcast (Nat.add_comm k n) (htail n)).of_eq (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ A) <|
    funext fun j ↦ congrArg z (by ext; simp [Nat.add_comm]))

private theorem preimage_term_tuple {n k : ℕ} {A : Set (Fin k → ℝ)} (hA : D.IsDefinable A)
    (ts : Fin k → Fin n ⊕ ℝ) :
    D.IsDefinable {x : Fin n → ℝ | (fun j : Fin k ↦ Sum.elim x id (ts j)) ∈ A} := by
  let S₂ : Fin k → Set (Fin (n + k) → ℝ) := fun j ↦ match ts j with
    | Sum.inl i => {z | z (Fin.natAdd n j) = z (Fin.castAdd k i)}
    | Sum.inr c => {z | z (Fin.natAdd n j) = c}
  have hS₂ : ∀ j, D.IsDefinable (S₂ j) := fun j ↦ by
    dsimp only [S₂]; cases ts j with
    | inl i => exact eq_coord D (Fin.natAdd n j) (Fin.castAdd k i)
    | inr c => exact (poly_zero D (X (Fin.natAdd n j) - C c)).of_eq (by ext z; simp [sub_eq_zero])
  refine ((lift_natAdd n hA).inter (iInter_fin hS₂)).exists_append.of_eq (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, S₂]
  refine ⟨fun ⟨y, hyA, hyEq⟩ ↦ ?_, fun hxA ↦
    ⟨fun j ↦ Sum.elim x id (ts j), by simpa only [Fin.append_right] using hxA,
      fun j ↦ by cases hts : ts j <;> simp [Fin.append_right, Fin.append_left, hts]⟩⟩
  have hfun : (fun j : Fin k ↦ Sum.elim x id (ts j)) = y := funext fun j ↦ by
    have hj := hyEq j
    cases hts : ts j <;> (rw [hts] at hj; simpa [Fin.append_right, Fin.append_left] using hj.symm)
  simpa only [Fin.append_right, ← hfun] using hyA

/-- Preimage of any definable set under an arbitrary coordinate reindexing `σ : Fin k → Fin n` is
definable in `D`. -/
theorem preimage_coord {n k : ℕ} {A : Set (Fin k → ℝ)} (hA : D.IsDefinable A)
    (σ : Fin k → Fin n) : D.IsDefinable {x : Fin n → ℝ | x ∘ σ ∈ A} :=
  preimage_term_tuple hA (fun j ↦ Sum.inl (σ j))

/-- Every unary definable subset of `Fin 1 → ℝ` yields a finite union of points and open intervals
in `ℝ`. -/
theorem isFiniteUnionOfPointsAndIntervals_fin_one {A : Set (Fin 1 → ℝ)} (hA : D.IsDefinable A) :
    ({t : ℝ | ![t] ∈ A}).IsFiniteUnionOfPointsAndIntervals := D.2.2.2.2.2.2.2.2.2 A hA

end IsDefinable

/-- Every compact coordinate box `Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)` is definable in
`D`. -/
theorem isDefinable_pi_Icc (D : OMinimalStructure) {n : ℕ} (a b : Fin n → ℝ) :
    D.IsDefinable (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) :=
  (IsDefinable.iInter_fin fun i ↦
    (IsDefinable.const_le_coord D (a i) i).inter (IsDefinable.coord_le_const D i (b i))).of_eq
    (by ext x; simp [Pi.le_def, forall_and])

/-! ### First-Order Language Bridge -/

/-- The purely relational first-order language whose `n`-ary relation symbols are all `n`-ary
`D`-definable subsets of `Fin n → ℝ`. -/
def lang (D : OMinimalStructure) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations n := {A : Set (Fin n → ℝ) // D.IsDefinable A}

/-- Canonical `D.lang`-structure on `ℝ` interpreting each definable-set symbol as itself. -/
instance instLangStructure (D : OMinimalStructure) : D.lang.Structure ℝ where
  funMap f := Empty.elim f
  RelMap R x := x ∈ R.1

/-- `D.lang` is an ordered language via the definable relation `{x : Fin 2 → ℝ | x 0 ≤ x 1}`. -/
instance instLangIsOrdered (D : OMinimalStructure) : D.lang.IsOrdered where
  leSymb := ⟨{x : Fin 2 → ℝ | x 0 ≤ x 1}, IsDefinable.le_coord D 0 1⟩

/-- `ℝ` is an ordered `D.lang`-structure. -/
instance instLangOrderedStructure (D : OMinimalStructure) : D.lang.OrderedStructure ℝ where
  relMap_leSymb _ := Iff.rfl

private def decodeTerm {D : OMinimalStructure} {n m : ℕ} :
    (D.lang.withConstants (Set.univ : Set ℝ)).Term (Fin n ⊕ Fin m) → Fin (n + m) ⊕ ℝ
  | .var (Sum.inl i) => Sum.inl (Fin.castAdd m i)
  | .var (Sum.inr j) => Sum.inl (Fin.natAdd n j)
  | .func (Sum.inl f) _ => Empty.elim f
  | @FirstOrder.Language.Term.func _ _ 0 (Sum.inr c) _ => Sum.inr c.1
  | @FirstOrder.Language.Term.func _ _ (_ + 1) (Sum.inr c) _ => PEmpty.elim c

private lemma realize_decodeTerm {D : OMinimalStructure} {n m : ℕ}
    (t : (D.lang.withConstants (Set.univ : Set ℝ)).Term (Fin n ⊕ Fin m))
    (v : Fin n → ℝ) (xs : Fin m → ℝ) :
    t.realize (Sum.elim v xs) = Sum.elim (Fin.append v xs) id (decodeTerm t) := by
  cases t with
  | var a => cases a <;> simp [decodeTerm, Fin.append_left, Fin.append_right]
  | @func l f _ => cases f with
    | inl f => exact Empty.elim f
    | inr c => cases l with | zero => rfl | succ _ => exact PEmpty.elim c

private lemma isDefinable_realize_boundedFormula (D : OMinimalStructure) {n m : ℕ}
    (φ : (D.lang.withConstants (Set.univ : Set ℝ)).BoundedFormula (Fin n) m) :
    D.IsDefinable {z : Fin (n + m) → ℝ |
      φ.Realize (fun i ↦ z (Fin.castAdd m i)) (fun j ↦ z (Fin.natAdd n j))} := by
  induction φ with
  | falsum =>
    exact (IsDefinable.empty D _).of_eq
      (by ext z; simp [FirstOrder.Language.BoundedFormula.Realize])
  | equal t₁ t₂ =>
    refine (IsDefinable.preimage_term_tuple (IsDefinable.eq_coord D 0 1)
      ![decodeTerm t₁, decodeTerm t₂]).of_eq (Set.ext fun z ↦ ?_)
    change Sum.elim z id (decodeTerm t₁) = Sum.elim z id (decodeTerm t₂) ↔
      t₁.realize (Sum.elim _ _) = t₂.realize (Sum.elim _ _)
    simp only [realize_decodeTerm, append_castAdd_natAdd]
  | rel R ts => cases R with
    | inr r => exact Empty.elim r
    | inl R =>
      refine (IsDefinable.preimage_term_tuple R.2 (fun j ↦ decodeTerm (ts j))).of_eq
        (Set.ext fun z ↦ ?_)
      change (fun j ↦ Sum.elim z id (decodeTerm (ts j))) ∈ R.1 ↔
        (fun j ↦ (ts j).realize (Sum.elim _ _)) ∈ R.1
      simp only [realize_decodeTerm, append_castAdd_natAdd]
  | imp _ _ ih₁ ih₂ => exact (ih₁.compl.union ih₂).of_eq (by ext z; simp [imp_iff_not_or])
  | @all k φ ih =>
    refine ih.forall_snoc.of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq, FirstOrder.Language.BoundedFormula.realize_all]
    refine forall_congr' fun a ↦
      iff_of_eq (congrArg₂ φ.Realize (funext fun i ↦ ?_) (funext fun j ↦ ?_))
    · rw [show Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc by ext; simp, Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [show Fin.natAdd n (Fin.last k) = Fin.last (n + k) by ext; simp, Fin.snoc_last]
        exact Fin.snoc_last (α := fun _ ↦ ℝ) a z
      · rw [show Fin.natAdd n r.castSucc = (Fin.natAdd n r).castSucc by ext; simp,
          Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- A subset of `Fin n → ℝ` is `D`-definable if and only if it is `ℝ`-definable in `D.lang`. -/
theorem definable_lang_iff {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)} :
    (Set.univ : Set ℝ).Definable D.lang A ↔ D.IsDefinable A := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ (isDefinable_realize_boundedFormula D φ).of_eq (Set.ext fun _ ↦
    iff_of_eq (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize (M := ℝ) φ)
      (funext fun _ ↦ rfl) (Subsingleton.elim _ _))),
    fun hA ↦ ⟨FirstOrder.Language.Relations.formula
      (R := (Sum.inl ⟨A, hA⟩ : (D.lang.withConstants (Set.univ : Set ℝ)).Relations n))
      (fun i ↦ FirstOrder.Language.Term.var i), Set.ext fun _ ↦ Iff.rfl⟩⟩

/-- Every geometric o-minimal structure `D` on `ℝ` yields an o-minimal first-order structure
in `D.lang`. -/
instance instLangIsOMinimal (D : OMinimalStructure) : D.lang.IsOMinimal ℝ where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ {s} hs := by
    convert (definable_lang_iff.mp hs).isFiniteUnionOfPointsAndIntervals_fin_one using 1
    ext t; simp

/-! ### Definable Functions and Maps -/

/-- A function `f : (Fin n → ℝ) → ℝ` is *definable on `U` in `D`* if its graph
`{(x, y) ∈ ℝ^(n + 1) | x ∈ U ∧ y = f x}` is definable in `D`. -/
def IsDefinableFun (D : OMinimalStructure) {n : ℕ} (U : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  D.IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)}

lemma isDefinableFun_def (D : OMinimalStructure) {n : ℕ} (U : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : D.IsDefinableFun U f =
      D.IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)} := rfl

@[simp, grind =] lemma isDefinableFun_iff {D : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} : D.IsDefinableFun U f ↔
      D.IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last n) = f (Fin.init z)} :=
  Iff.rfl

/-- A map `f : (Fin n → ℝ) → (Fin k → ℝ)` is *definable on `U` in `D`* if `U` is definable and
every coordinate function `x ↦ f x i` is definable on `U`. -/
def IsDefinableMap (D : OMinimalStructure) {n k : ℕ} (U : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin k → ℝ)) : Prop :=
  D.IsDefinable U ∧ ∀ i : Fin k, D.IsDefinableFun U (fun x ↦ f x i)

lemma isDefinableMap_def (D : OMinimalStructure) {n k : ℕ} (U : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin k → ℝ)) :
    D.IsDefinableMap U f = (D.IsDefinable U ∧ ∀ i : Fin k, D.IsDefinableFun U (fun x ↦ f x i)) :=
  rfl

@[simp, grind =] lemma isDefinableMap_iff {D : OMinimalStructure} {n k : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin k → ℝ)} :
    D.IsDefinableMap U f ↔ D.IsDefinable U ∧ ∀ i : Fin k, D.IsDefinableFun U (fun x ↦ f x i) :=
  Iff.rfl

namespace IsDefinableFun

variable {D : OMinimalStructure}

/-- The domain of a definable function is definable in `D`. -/
theorem definable_domain {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) : D.IsDefinable U :=
  hf.exists_snoc.of_eq <| Set.ext fun x ↦ by
    simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, hx, rfl⟩⟩

/-- Every constant function on a definable domain is definable in `D`. -/
theorem const {n : ℕ} {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (c : ℝ) :
    D.IsDefinableFun U (fun _ ↦ c) :=
  ((hU.preimage_coord Fin.castSucc).inter
    (IsDefinable.poly_zero D (X (Fin.last n) - C c))).of_eq
    (by ext z; simp only [mem_inter_iff, mem_ofPred_eq, map_sub, eval_X, eval_C, sub_eq_zero]; rfl)

/-- Every coordinate projection `x ↦ x i` on a definable domain is definable in `D`. -/
theorem proj {n : ℕ} {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (i : Fin n) :
    D.IsDefinableFun U (fun x ↦ x i) :=
  ((hU.preimage_coord Fin.castSucc).inter
    (IsDefinable.eq_coord D (Fin.last n) i.castSucc)).of_eq rfl

/-- Restriction of a definable function to a definable subset of its domain. -/
theorem mono {n : ℕ} {U V : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hV : D.IsDefinable V) (hVU : V ⊆ U) : D.IsDefinableFun V f :=
  (hf.inter (hV.preimage_coord Fin.castSucc)).of_eq <| Set.ext fun _ ↦
    ⟨fun ⟨⟨_, hy⟩, h⟩ ↦ ⟨h, hy⟩, fun ⟨h, hy⟩ ↦ ⟨⟨hVU h, hy⟩, h⟩⟩

/-- Congruence of `IsDefinableFun` under pointwise equality on `U`. -/
theorem congr {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hfg : Set.EqOn f g U) : D.IsDefinableFun U g :=
  hf.of_eq <| Set.ext fun _ ↦
    ⟨fun ⟨h, hy⟩ ↦ ⟨h, hy.trans (hfg h)⟩, fun ⟨h, hy⟩ ↦ ⟨h, hy.trans (hfg h).symm⟩⟩

/-- Piecewise gluing of definable functions along `U₁` and `U₂ \ U₁`. -/
theorem glue {n : ℕ} {U₁ U₂ : Set (Fin n → ℝ)} {f₁ f₂ h : (Fin n → ℝ) → ℝ}
    (hf₁ : D.IsDefinableFun U₁ f₁) (hf₂ : D.IsDefinableFun U₂ f₂)
    (hh₁ : Set.EqOn h f₁ U₁) (hh₂ : Set.EqOn h f₂ (U₂ \ U₁)) :
    D.IsDefinableFun (U₁ ∪ U₂) h :=
  ((hf₁.congr hh₁.symm).union
    ((hf₂.mono (hf₂.definable_domain.sdiff hf₁.definable_domain) Set.sdiff_subset).congr
      hh₂.symm)).of_eq (by ext z; simp only [mem_union, mem_ofPred_eq, Set.mem_sdiff]; tauto)

/-- Every multivariate polynomial defines a definable function on any definable domain. -/
theorem of_mvPolynomial (D : OMinimalStructure) {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : D.IsDefinable U) (P : MvPolynomial (Fin n) ℝ) :
    D.IsDefinableFun U (fun x ↦ MvPolynomial.eval x P) :=
  ((hU.preimage_coord Fin.castSucc).inter
    (IsDefinable.poly_zero D (X (Fin.last n) - MvPolynomial.rename Fin.castSucc P))).of_eq (by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, map_sub, eval_X, eval_rename, sub_eq_zero]
      rfl)

/-- Composition of a definable scalar function with a definable vector map. -/
theorem comp_map {n k : ℕ} {U : Set (Fin n → ℝ)} {V : Set (Fin k → ℝ)}
    {f : (Fin n → ℝ) → (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) (hf : D.IsDefinableMap U f) (hUV : Set.MapsTo f U V) :
    D.IsDefinableFun U (g ∘ f) := by
  let σf : Fin k → Fin (n + 1) → Fin ((n + 1) + k) := fun j ↦
    Fin.lastCases (Fin.natAdd (n + 1) j) (fun i ↦ Fin.castAdd k i.castSucc)
  let σg : Fin (k + 1) → Fin ((n + 1) + k) :=
    Fin.lastCases (Fin.castAdd k (Fin.last n)) (fun j ↦ Fin.natAdd (n + 1) j)
  refine (((hf.1.preimage_coord (fun i ↦ Fin.castAdd k i.castSucc)).inter
    (IsDefinable.iInter_fin fun j ↦ (hf.2 j).preimage_coord (σf j))).inter
    (hg.preimage_coord σg)).exists_append.of_eq (Set.ext fun z ↦ ?_)
  have h1 : ∀ w, Fin.append z w ∘ (fun i : Fin n ↦ Fin.castAdd k i.castSucc) = Fin.init z :=
    fun _ ↦ funext fun _ ↦ Fin.append_left ..
  have h2 : ∀ w j, Fin.init (Fin.append z w ∘ σf j) = Fin.init z :=
    fun _ _ ↦ funext fun _ ↦ by simp [Fin.init, σf, Fin.append_left]
  have h3 : ∀ w, Fin.init (Fin.append z w ∘ σg) = w :=
    fun _ ↦ funext fun _ ↦ by simp [Fin.init, σg, Fin.append_right]
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Function.comp_apply, h1, h2, h3, σf, σg,
    Fin.lastCases_last, Fin.append_left, Fin.append_right]
  exact ⟨fun ⟨_, ⟨hzU, hwf⟩, ⟨_, hwg⟩⟩ ↦ ⟨hzU, (funext fun j ↦ (hwf j).2) ▸ hwg⟩,
    fun ⟨hzU, hy⟩ ↦ ⟨f (Fin.init z), ⟨hzU, fun _ ↦ ⟨hzU, rfl⟩⟩, ⟨hUV hzU, hy⟩⟩⟩

private theorem comp_vec1 {n : ℕ} {U : Set (Fin n → ℝ)} {V : Set (Fin 1 → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin 1 → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) (hf : D.IsDefinableFun U f) (hUV : ∀ x ∈ U, ![f x] ∈ V) :
    D.IsDefinableFun U (fun x ↦ g ![f x]) :=
  hg.comp_map (f := fun x ↦ ![f x]) ⟨hf.definable_domain, fun i ↦ by fin_cases i; exact hf⟩ hUV

private theorem comp_poly2 {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) (P : MvPolynomial (Fin 2) ℝ) :
    D.IsDefinableFun U (fun x ↦ eval ![f x, g x] P) :=
  (of_mvPolynomial D (IsDefinable.univ D 2) P).comp_map (f := fun x ↦ ![f x, g x])
    ⟨hf.definable_domain, fun i ↦ by fin_cases i <;> [exact hf; exact hg]⟩ (fun _ _ ↦ trivial)

/-- Pointwise sum of definable functions on `U` is definable on `U`. -/
theorem add {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinableFun U (fun x ↦ f x + g x) := (hf.comp_poly2 hg (X 0 + X 1)).congr fun _ _ ↦ by simp

/-- Pointwise negation of a definable function on `U` is definable on `U`. -/
theorem neg {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) : D.IsDefinableFun U (fun x ↦ -f x) :=
  (comp_vec1 (of_mvPolynomial D (IsDefinable.univ D 1) (-X 0)) hf (fun _ _ ↦ trivial)).congr
    fun _ _ ↦ by simp

/-- Pointwise difference of definable functions on `U` is definable on `U`. -/
theorem sub {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinableFun U (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise product of definable functions on `U` is definable on `U`. -/
theorem mul {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinableFun U (fun x ↦ f x * g x) := (hf.comp_poly2 hg (X 0 * X 1)).congr fun _ _ ↦ by simp

/-- Pointwise reciprocal of a nonvanishing definable function on `U` is definable on `U`. -/
theorem inv {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hne : ∀ x ∈ U, f x ≠ 0) :
    D.IsDefinableFun U (fun x ↦ (f x)⁻¹) :=
  comp_vec1 (V := {x : Fin 1 → ℝ | x 0 ≠ 0}) (g := fun x ↦ (x 0)⁻¹)
    ((IsDefinable.poly_zero D (X 0 * X 1 - 1)).of_eq (Set.ext fun z ↦ by
      simp only [mem_ofPred_eq, map_sub, map_mul, map_one, eval_X, sub_eq_zero, Fin.init,
        Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
      exact ⟨fun h ↦ ⟨left_ne_zero_of_mul_eq_one h, eq_inv_of_mul_eq_one_right h⟩,
        fun ⟨h0, h1⟩ ↦ h1 ▸ mul_inv_cancel₀ h0⟩)) hf hne

/-- Pointwise quotient of definable functions with nonvanishing denominator is definable on `U`. -/
theorem div {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) (hne : ∀ x ∈ U, g x ≠ 0) :
    D.IsDefinableFun U (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

/-- Pointwise absolute value of a definable function on `U` is definable on `U`. -/
theorem abs {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) : D.IsDefinableFun U (fun x ↦ |f x|) :=
  comp_vec1 (V := Set.univ) (g := fun x : Fin 1 → ℝ ↦ |x 0|)
    (((IsDefinable.const_le_coord D 0 (1 : Fin 2)).inter
      (IsDefinable.poly_zero D (X 1 ^ 2 - X 0 ^ 2))).of_eq (Set.ext fun z ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, map_sub, map_pow, eval_X, sub_eq_zero, mem_univ,
        true_and, Fin.init, Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
      exact ⟨fun ⟨hy, hsq⟩ ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim
          (fun h ↦ (abs_of_nonneg (h ▸ hy)).symm ▸ h)
          (fun h ↦ by rw [h, abs_of_nonpos (by linarith)]),
        fun h ↦ h ▸ ⟨abs_nonneg _, sq_abs _⟩⟩)) hf (fun _ _ ↦ trivial)

end IsDefinableFun

/-- Composition of definable maps on compatible domains. -/
theorem IsDefinableMap.comp {D : OMinimalStructure} {n k m : ℕ}
    {U : Set (Fin n → ℝ)} {V : Set (Fin k → ℝ)}
    {f : (Fin n → ℝ) → (Fin k → ℝ)} {g : (Fin k → ℝ) → (Fin m → ℝ)}
    (hg : D.IsDefinableMap V g) (hf : D.IsDefinableMap U f) (hUV : Set.MapsTo f U V) :
    D.IsDefinableMap U (g ∘ f) := ⟨hf.1, fun j ↦ (hg.2 j).comp_map hf hUV⟩

/-- The set of integers `ℤ ⊆ ℝ` is not definable in any o-minimal structure on `ℝ`. -/
theorem not_isDefinable_intCast (D : OMinimalStructure) :
    ¬ D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)} := fun hZ ↦ by
  have hfin : (Set.range (Int.cast : ℤ → ℝ)).IsFiniteUnionOfPointsAndIntervals := by
    convert hZ.isFiniteUnionOfPointsAndIntervals_fin_one using 1; ext t; simp
  obtain ⟨u, v, huv, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.mp
    (Set.infinite_range_of_injective Int.cast_injective)
  obtain ⟨x, hx⟩ := exists_between huv; obtain ⟨m, hm⟩ := hsub hx
  obtain ⟨y, huy, hyx⟩ := exists_between hx.1; obtain ⟨k, hk⟩ := hsub ⟨huy, hyx.trans hx.2⟩
  have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_lt.mp (by linarith : (k : ℝ) < (m : ℝ)))
  obtain ⟨r, hr⟩ := hsub (⟨by linarith, by linarith⟩ : (k : ℝ) + 1 / 2 ∈ Set.Ioo u v)
  have h2z : 2 * r = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * r : ℝ) = 2 * (k : ℝ) + 1)
  omega

/-- The global sine function `Real.sin` is not definable in any o-minimal structure on `ℝ`. -/
theorem not_isDefinableFun_sin (D : OMinimalStructure) :
    ¬ D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.sin (x 0)) := fun hsin ↦ by
  have hzero : D.IsDefinable {x : Fin 1 → ℝ | Real.sin (x 0) = 0} :=
    (hsin.inter (IsDefinable.poly_zero D (X (Fin.last 1)))).exists_snoc.of_eq <| Set.ext fun x ↦ by
      simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, Fin.init_snoc, Fin.snoc_last,
        eval_X]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2, fun h ↦ ⟨0, h.symm, rfl⟩⟩
  exact Real.not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero <| by
    convert hzero.isFiniteUnionOfPointsAndIntervals_fin_one using 1; ext t; simp

end OMinimalStructure

end Real
