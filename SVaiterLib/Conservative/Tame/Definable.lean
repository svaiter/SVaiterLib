import Mathlib
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.EuclideanDefinable
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import SVaiterLib.Conservative.Basic

/-!
# O-minimal structures and definable set valued maps

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §4.1 (s:tame).

## Main declarations

* `SVaiterLib.Conservative.IsPaperOMinimal O`: the paper's definition of an o-minimal structure on `(ℝ, +, ·)`,
  items (i)–(v) of §4.1.
* `SVaiterLib.Conservative.isPaperOMinimal_iff`: it is equivalent to `Real.IsOMinimalCollection`, the
  definition of the ported PaperLib library, so that `Real.OMinimalStructure` is the type of the paper's
  o-minimal structures (`Real.OMinimalStructure.isPaperOMinimal`, `Real.OMinimalStructure.ofPaper`).
  The semialgebraic sets form one (`isPaperOMinimal_semialgebraic`).
* `SVaiterLib.Conservative.DefSet S s`: a set of tuples `s : Set (α → ℝ)` indexed by a finite type `α` is
  definable in `S` (Mathlib's `Set.Definable` in the language `S.lang`); for `α = Fin n` this is
  `S.IsDefinable` (`defSet_iff_isDefinable`). This is the working notion: variables are indexed by sum types,
  quantifiers are `Set.Definable.exists_of_finite`, substitution of definable functions is
  `Set.Definable.preimage_map`.
* `SVaiterLib.Conservative.IsDefinableIn S A`, `IsDefinableFunIn S f`, `IsDefinableSetValued S D`: definable
  subsets of `ℝ^p = EuclideanSpace ℝ (Fin p)`, definable functions `ℝ^p → ℝ` and definable set valued maps
  `ℝ^p ⇉ ℝ^p` (graph definable in `ℝ^{p+p}`), §4.1. Each is stated in the paper's form, on `Fin n → ℝ`.
* Closure lemmas: `IsDefinableSetValued.critical` (`{x | 0 ∈ D x}`), `isDefinable_criticalValues`
  (`{f x | 0 ∈ D x}`), `IsDefinableSetValued.minNorm` (`x ↦ inf {‖v‖ | v ∈ D x}`), preimages and images.

## Comparison of the definitions

The paper's items (i)–(v) and `Real.IsOMinimalCollection` differ only in presentation:
* the paper asks for `ℝ^p ∈ 𝒪_p` and closure under intersections, PaperLib for `∅ ∈ 𝒪_p` (Boolean algebra
  either way);
* PaperLib asks for the order relations `{x | x i < x j}`; in the paper they come from (iii)–(iv):
  `x i < x j ↔ ∃ t, (x j - x i) t² = 1`;
* item (v) says "finite unions of intervals"; PaperLib says "finite unions of points and open intervals
  (or rays)". We read "interval" as an order-connected subset of `ℝ` (any of the ten interval types, possibly
  degenerate), and (v) as an equivalence ("exactly"): its converse direction holds in any structure with
  (i)–(iv), so it adds nothing.
-/

open Set MvPolynomial
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

/-! ### The paper's definition (§4.1, items (i)–(v)) -/

/-- A subset of `ℝ` is a finite union of intervals (order-connected subsets of `ℝ`, of any of the ten
types, possibly empty or degenerate). -/
def IsFiniteUnionOfIntervals (A : Set ℝ) : Prop :=
  ∃ ℐ : Set (Set ℝ), ℐ.Finite ∧ (∀ I ∈ ℐ, I.OrdConnected) ∧ A = ⋃₀ ℐ

/-- **O-minimal structure on `(ℝ, +, ·)`**, arXiv:1909.10300v4, §4.1, items (i)–(v): a family
`𝒪 = (𝒪_p)_{p ∈ ℕ}`, `𝒪_p` a family of subsets of `ℝ^p` (here `Fin p → ℝ`), such that
(i) `𝒪_p` contains `ℝ^p` and is stable by complementation, finite union and finite intersection;
(ii) `A ∈ 𝒪_p` implies `A × ℝ ∈ 𝒪_{p+1}` and `ℝ × A ∈ 𝒪_{p+1}`;
(iii) the canonical projection `ℝ^{p+1} → ℝ^p` maps `𝒪_{p+1}` into `𝒪_p`;
(iv) `𝒪_p` contains the real algebraic sets `{x | g x = 0}`, `g` polynomial;
(v) the elements of `𝒪_1` are exactly the finite unions of intervals. -/
structure IsPaperOMinimal (O : ∀ n : ℕ, Set (Set (Fin n → ℝ))) : Prop where
  univ_mem : ∀ n, (univ : Set (Fin n → ℝ)) ∈ O n
  compl_mem : ∀ n A, A ∈ O n → Aᶜ ∈ O n
  union_mem : ∀ n A B, A ∈ O n → B ∈ O n → A ∪ B ∈ O n
  inter_mem : ∀ n A B, A ∈ O n → B ∈ O n → A ∩ B ∈ O n
  prod_right_mem : ∀ n A, A ∈ O n → {z : Fin (n + 1) → ℝ | Fin.init z ∈ A} ∈ O (n + 1)
  prod_left_mem : ∀ n A, A ∈ O n → {z : Fin (n + 1) → ℝ | Fin.tail z ∈ A} ∈ O (n + 1)
  proj_mem : ∀ n A, A ∈ O (n + 1) → Fin.init '' A ∈ O n
  algebraic_mem : ∀ n (P : MvPolynomial (Fin n) ℝ), {x : Fin n → ℝ | eval x P = 0} ∈ O n
  one_dim : ∀ A : Set (Fin 1 → ℝ), A ∈ O 1 ↔ IsFiniteUnionOfIntervals {t | ![t] ∈ A}

lemma init_image_eq {n : ℕ} (A : Set (Fin (n + 1) → ℝ)) :
    Fin.init '' A = {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z (Fin.last n), by rwa [Fin.snoc_init_self]⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ht, Fin.init_snoc _ _⟩

/-- An order-connected subset of `ℝ` is a finite union of points and open intervals. -/
lemma _root_.Set.OrdConnected.isFiniteUnionOfPointsAndIntervals {I : Set ℝ} (hI : I.OrdConnected) :
    I.IsFiniteUnionOfPointsAndIntervals := by
  have := (isPreconnected_iff_ordConnected.mpr hI).mem_intervals
  simp only [mem_insert_iff, mem_singleton_iff] at this
  rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  exacts [.Icc _ _, .Ico _ _, .Ioc _ _, .Ioo _ _, .Ici _, .Ioi _, .Iic _, .Iio _, .univ, .empty]

lemma IsFiniteUnionOfIntervals.isFiniteUnionOfPointsAndIntervals {A : Set ℝ}
    (hA : IsFiniteUnionOfIntervals A) : A.IsFiniteUnionOfPointsAndIntervals := by
  obtain ⟨ℐ, hfin, hI, rfl⟩ := hA
  rw [sUnion_eq_biUnion, ← hfin.coe_toFinset]
  simp_rw [Finset.mem_coe]
  exact .biUnion_finset _ fun I hI' ↦ (hI I (hfin.mem_toFinset.mp hI')).isFiniteUnionOfPointsAndIntervals

lemma isFiniteUnionOfIntervals_of_isFiniteUnionOfPointsAndIntervals {A : Set ℝ}
    (hA : A.IsFiniteUnionOfPointsAndIntervals) : IsFiniteUnionOfIntervals A := by
  obtain ⟨P, ℐ, hP, hℐ, hI, rfl⟩ := hA
  refine ⟨(fun a ↦ ({a} : Set ℝ)) '' P ∪ ℐ, (hP.image _).union hℐ, ?_, ?_⟩
  · rintro I (⟨a, -, rfl⟩ | hIℐ)
    · exact ordConnected_singleton
    · rcases hI I hIℐ with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      exacts [ordConnected_empty, ordConnected_univ, ordConnected_Iio, ordConnected_Ioi,
        ordConnected_Ioo]
  · ext t; simp [sUnion_union, sUnion_image]

lemma isFiniteUnionOfIntervals_iff {A : Set ℝ} :
    IsFiniteUnionOfIntervals A ↔ A.IsFiniteUnionOfPointsAndIntervals :=
  ⟨IsFiniteUnionOfIntervals.isFiniteUnionOfPointsAndIntervals,
    isFiniteUnionOfIntervals_of_isFiniteUnionOfPointsAndIntervals⟩

/-- In an o-minimal structure (PaperLib form), every order-connected subset of `ℝ` is definable. -/
lemma _root_.Real.OMinimalStructure.isDefinable_ordConnected (S : Real.OMinimalStructure) {I : Set ℝ}
    (hI : I.OrdConnected) : S.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ I} := by
  open Real.OMinimalStructure.IsDefinable in
  have := (isPreconnected_iff_ordConnected.mpr hI).mem_intervals
  simp only [mem_insert_iff, mem_singleton_iff] at this
  have hle := fun c ↦ const_le_coord S c (0 : Fin 1)
  have hlt := fun c ↦ const_lt_coord S c (0 : Fin 1)
  have hle' := fun c ↦ coord_le_const S (0 : Fin 1) c
  have hlt' := fun c ↦ coord_lt_const S (0 : Fin 1) c
  rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact ((hle (sInf I)).inter (hle' (sSup I))).of_eq (by ext; simp)
  · exact ((hle (sInf I)).inter (hlt' (sSup I))).of_eq (by ext; simp)
  · exact ((hlt (sInf I)).inter (hle' (sSup I))).of_eq (by ext; simp)
  · exact ((hlt (sInf I)).inter (hlt' (sSup I))).of_eq (by ext; simp)
  · exact (hle (sInf I)).of_eq (by ext; simp)
  · exact (hlt (sInf I)).of_eq (by ext; simp)
  · exact (hle' (sSup I)).of_eq (by ext; simp)
  · exact (hlt' (sSup I)).of_eq (by ext; simp)
  · exact (univ S 1).of_eq (by ext; simp)
  · exact (empty S 1).of_eq (by ext; simp)

/-- **The paper's o-minimal structures are PaperLib's** (arXiv:1909.10300v4, §4.1): items (i)–(v) are
equivalent to `Real.IsOMinimalCollection`. -/
theorem isPaperOMinimal_iff {O : ∀ n : ℕ, Set (Set (Fin n → ℝ))} :
    IsPaperOMinimal O ↔ Real.IsOMinimalCollection O := by
  constructor
  · intro h
    have hempty : ∀ n, (∅ : Set (Fin n → ℝ)) ∈ O n := fun n ↦ by
      simpa using h.compl_mem n _ (h.univ_mem n)
    have hproj : ∀ n A, A ∈ O (n + 1) → {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} ∈ O n :=
      fun n A hA ↦ init_image_eq A ▸ h.proj_mem n A hA
    refine ⟨hempty, h.compl_mem, h.union_mem, h.prod_right_mem, h.prod_left_mem, hproj, ?_,
      h.algebraic_mem, fun A hA ↦ ((h.one_dim A).mp hA).isFiniteUnionOfPointsAndIntervals⟩
    intro n i j
    let P : MvPolynomial (Fin (n + 1)) ℝ :=
      (X j.castSucc - X i.castSucc) * X (Fin.last n) ^ 2 - 1
    convert hproj n _ (h.algebraic_mem (n + 1) P) using 1
    ext x
    simp only [mem_ofPred_eq, P, map_sub, map_mul, map_pow, eval_X, map_one, Fin.snoc_castSucc,
      Fin.snoc_last, sub_eq_zero]
    constructor
    · intro hx
      refine ⟨(Real.sqrt (x j - x i))⁻¹, ?_⟩
      rw [inv_pow, Real.sq_sqrt (by linarith)]
      exact mul_inv_cancel₀ (by linarith)
    · rintro ⟨t, ht⟩
      by_contra hle
      have : (x j - x i) * t ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hle]) (sq_nonneg t)
      linarith
  · intro h
    let S : Real.OMinimalStructure := ⟨O, h⟩
    refine ⟨fun n ↦ (Real.OMinimalStructure.IsDefinable.univ S n), fun n A hA ↦ h.2.1 n A hA,
      fun n A B hA hB ↦ h.2.2.1 n A B hA hB,
      fun n A B hA hB ↦ Real.OMinimalStructure.IsDefinable.inter (D := S) hA hB,
      h.2.2.2.1, h.2.2.2.2.1, fun n A hA ↦ (init_image_eq A).symm ▸ h.2.2.2.2.2.1 n A hA,
      h.2.2.2.2.2.2.2.1, fun A ↦ ⟨fun hA ↦ isFiniteUnionOfIntervals_of_isFiniteUnionOfPointsAndIntervals
        (h.2.2.2.2.2.2.2.2 A hA), fun hA ↦ ?_⟩⟩
    obtain ⟨ℐ, hfin, hI, hAeq⟩ := hA
    have hA' : A = {x : Fin 1 → ℝ | x 0 ∈ ⋃₀ ℐ} := by
      ext x
      rw [mem_ofPred_eq, ← hAeq]
      change x ∈ A ↔ ![x 0] ∈ A
      rw [show ![x 0] = x from by ext i; fin_cases i; rfl]
    rw [hA']
    change S.IsDefinable _
    rw [sUnion_eq_biUnion, ← hfin.coe_toFinset]
    convert Real.OMinimalStructure.IsDefinable.biUnion_finset hfin.toFinset
      (F := fun I ↦ {x : Fin 1 → ℝ | x 0 ∈ I})
      (fun I hI' ↦ S.isDefinable_ordConnected (hI I (hfin.mem_toFinset.mp hI'))) using 1
    ext x; simp

/-- An o-minimal structure in PaperLib's sense satisfies the paper's items (i)–(v). -/
theorem _root_.Real.OMinimalStructure.isPaperOMinimal (S : Real.OMinimalStructure) :
    IsPaperOMinimal S.definableSets :=
  isPaperOMinimal_iff.mpr S.2

/-- The o-minimal structure (`Real.OMinimalStructure`) defined by a family satisfying the paper's items
(i)–(v). -/
def _root_.Real.OMinimalStructure.ofPaper (O : ∀ n : ℕ, Set (Set (Fin n → ℝ))) (h : IsPaperOMinimal O) :
    Real.OMinimalStructure :=
  ⟨O, isPaperOMinimal_iff.mp h⟩

/-- The semialgebraic sets form an o-minimal structure in the sense of the paper (§4.1). -/
theorem isPaperOMinimal_semialgebraic :
    IsPaperOMinimal (fun n ↦ {A : Set (Fin n → ℝ) | TauCeti.IsSemialgebraic A}) :=
  isPaperOMinimal_iff.mpr Real.isOMinimalCollection_semialgebraic

/-! ### Definable sets of tuples indexed by a finite type -/

section Tuples

open FirstOrder FirstOrder.Language Real.OMinimalStructure

variable (S : Real.OMinimalStructure)

/-- A set of tuples `s ⊆ (α → ℝ)` is definable in the o-minimal structure `S` (parameters allowed).
For `α = Fin n` this is `S.IsDefinable` (`defSet_iff_isDefinable`). -/
def DefSet {α : Type} (s : Set (α → ℝ)) : Prop := (Set.univ : Set ℝ).Definable S.lang s

/-- A function of tuples is definable in `S`: its graph is definable. -/
def DefFun {α : Type} (g : (α → ℝ) → ℝ) : Prop := (Set.univ : Set ℝ).DefinableFun S.lang g

/-- A map of tuples is definable in `S`: each coordinate is definable. -/
def DefMap {α β : Type} (F : (α → ℝ) → (β → ℝ)) : Prop := ∀ b, DefFun S (fun w ↦ F w b)

variable {S}

theorem defSet_iff_isDefinable {n : ℕ} {A : Set (Fin n → ℝ)} : DefSet S A ↔ S.IsDefinable A :=
  definable_lang_iff

namespace DefSet

variable {α β : Type} {s t : Set (α → ℝ)}

theorem inter (hs : DefSet S s) (ht : DefSet S t) : DefSet S (s ∩ t) := Set.Definable.inter hs ht
theorem union (hs : DefSet S s) (ht : DefSet S t) : DefSet S (s ∪ t) := Set.Definable.union hs ht
theorem compl (hs : DefSet S s) : DefSet S sᶜ := Set.Definable.compl hs
theorem univ : DefSet S (Set.univ : Set (α → ℝ)) := Set.definable_univ
theorem empty : DefSet S (∅ : Set (α → ℝ)) := Set.definable_empty
theorem of_eq (hs : DefSet S s) (h : s = t) : DefSet S t := h ▸ hs
theorem imp (hs : DefSet S s) (ht : DefSet S t) : DefSet S {w | w ∈ s → w ∈ t} :=
  (hs.compl.union ht).of_eq (by ext w; simp [imp_iff_not_or])

/-- Substitution of variables. -/
theorem comp (hs : DefSet S s) (σ : α → β) : DefSet S {w : β → ℝ | w ∘ σ ∈ s} :=
  Set.Definable.preimage_comp σ hs

/-- Substitution of definable functions for the variables. -/
theorem preimage [Finite α] {F : (β → ℝ) → (α → ℝ)} (hs : DefSet S s) (hF : DefMap S F) :
    DefSet S {w | F w ∈ s} :=
  Set.Definable.preimage_map hF hs

/-- Existential quantification over a finite block of variables. -/
theorem exists_ [Finite β] {s : Set (α ⊕ β → ℝ)} (hs : DefSet S s) :
    DefSet S {v : α → ℝ | ∃ u : β → ℝ, Sum.elim v u ∈ s} :=
  Set.Definable.exists_of_finite hs

/-- Universal quantification over a finite block of variables. -/
theorem forall_ [Finite β] {s : Set (α ⊕ β → ℝ)} (hs : DefSet S s) :
    DefSet S {v : α → ℝ | ∀ u : β → ℝ, Sum.elim v u ∈ s} :=
  Set.Definable.forall_of_finite hs

end DefSet

/-- Zero sets of polynomials, in any finite set of variables. -/
theorem defSet_poly_zero {α : Type} [Finite α] (P : MvPolynomial α ℝ) :
    DefSet S {w : α → ℝ | eval w P = 0} := by
  cases nonempty_fintype α
  let e := Fintype.equivFin α
  have h := defSet_iff_isDefinable.mpr (IsDefinable.poly_zero S (rename e P))
  refine (h.comp e.symm).of_eq ?_
  ext w
  simp [eval_rename, Function.comp_def]

namespace DefFun

variable {α β : Type} {f g : (α → ℝ) → ℝ}

theorem of_graph {R : Set (Option α → ℝ)} (hR : DefSet S R)
    (h : ∀ w : Option α → ℝ, w ∈ R ↔ g (w ∘ some) = w none) : DefFun S g :=
  hR.of_eq (by ext w; exact h w)

theorem congr (hf : DefFun S f) (h : ∀ w, f w = g w) : DefFun S g := by
  rwa [show g = f from funext fun w ↦ (h w).symm]

theorem graph (hg : DefFun S g) : DefSet S {w : Option α → ℝ | g (w ∘ some) = w none} := hg

theorem proj (a : α) : DefFun S (fun w : α → ℝ ↦ w a) := Set.DefinableFun.proj S.lang

theorem const (c : ℝ) : DefFun S (fun _ : α → ℝ ↦ c) :=
  FirstOrder.Language.definableFun_const S.lang _ (Set.mem_univ c)

/-- Polynomial functions are definable. -/
theorem eval [Finite α] (P : MvPolynomial α ℝ) : DefFun S (fun w ↦ eval w P) :=
  of_graph (defSet_poly_zero (rename some P - X none)) fun w ↦ by
    simp only [mem_ofPred_eq, map_sub, eval_rename, eval_X, Function.comp_def]
    constructor <;> intro h <;> linarith

/-- Composition with a definable map. -/
theorem comp [Finite β] {h : (β → ℝ) → ℝ} {F : (α → ℝ) → (β → ℝ)} (hh : DefFun S h)
    (hF : DefMap S F) : DefFun S (fun w ↦ h (F w)) :=
  Set.DefinableFun.comp hF hh

theorem comp₂ {h : (Fin 2 → ℝ) → ℝ} (hh : DefFun S h) (hf : DefFun S f) (hg : DefFun S g) :
    DefFun S (fun w ↦ h ![f w, g w]) :=
  hh.comp (F := fun w ↦ ![f w, g w]) fun i ↦ by fin_cases i <;> [exact hf; exact hg]

theorem add (hf : DefFun S f) (hg : DefFun S g) : DefFun S (fun w ↦ f w + g w) :=
  ((eval (S := S) (X 0 + X 1 : MvPolynomial (Fin 2) ℝ)).comp₂ hf hg).congr fun w ↦ by simp

theorem mul (hf : DefFun S f) (hg : DefFun S g) : DefFun S (fun w ↦ f w * g w) :=
  ((eval (S := S) (X 0 * X 1 : MvPolynomial (Fin 2) ℝ)).comp₂ hf hg).congr fun w ↦ by simp

theorem sub (hf : DefFun S f) (hg : DefFun S g) : DefFun S (fun w ↦ f w - g w) :=
  ((eval (S := S) (X 0 - X 1 : MvPolynomial (Fin 2) ℝ)).comp₂ hf hg).congr fun w ↦ by simp

theorem neg (hf : DefFun S f) : DefFun S (fun w ↦ -f w) :=
  ((const (S := S) (α := α) 0).sub hf).congr fun w ↦ by simp

theorem sum {ι : Type} (s : Finset ι) {F : ι → (α → ℝ) → ℝ} (hF : ∀ i ∈ s, DefFun S (F i)) :
    DefFun S (fun w ↦ ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const (S := S) (α := α) 0).congr fun w ↦ by simp
  | insert a s ha ih =>
    exact ((hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr fun w ↦ by
        simp [Finset.sum_insert ha]

end DefFun

namespace DefSet

variable {α : Type} {f g : (α → ℝ) → ℝ}

theorem eq_fun (hf : DefFun S f) (hg : DefFun S g) : DefSet S {w | f w = g w} :=
  Set.DefinableFun.ofPred_eq hf hg

theorem le_fun (hf : DefFun S f) (hg : DefFun S g) : DefSet S {w | f w ≤ g w} := by
  have h := (defSet_iff_isDefinable.mpr (IsDefinable.le_coord S (0 : Fin 2) 1)).preimage
    (F := fun w ↦ ![f w, g w]) fun i ↦ by fin_cases i <;> [exact hf; exact hg]
  exact h.of_eq (by ext w; simp)

theorem lt_fun (hf : DefFun S f) (hg : DefFun S g) : DefSet S {w | f w < g w} :=
  (le_fun hg hf).compl.of_eq (by ext w; simp)

end DefSet

namespace DefFun

variable {α : Type} {f g : (α → ℝ) → ℝ}

theorem ite {p : Set (α → ℝ)} [DecidablePred (· ∈ p)] (hp : DefSet S p) (hf : DefFun S f)
    (hg : DefFun S g) : DefFun S (fun w ↦ if w ∈ p then f w else g w) :=
  Set.DefinableFun.ite (p := (· ∈ p)) hp hf hg

theorem max (hf : DefFun S f) (hg : DefFun S g) : DefFun S (fun w ↦ max (f w) (g w)) := by
  classical
  refine (ite (DefSet.le_fun hg hf) hf hg).congr fun w ↦ ?_
  by_cases h : g w ≤ f w
  · simp [h]
  · simp [h, le_of_lt (not_le.mp h)]

theorem sqrt (hf : DefFun S f) : DefFun S (fun w ↦ Real.sqrt (f w)) := by
  have h0 : DefFun S (fun w : Fin 1 → ℝ ↦ Real.sqrt (w 0)) := by
    refine of_graph ((((DefSet.le_fun (const 0) (proj (some 0))).inter
      ((DefSet.le_fun (const 0) (proj none)).inter
        (DefSet.eq_fun ((proj none).mul (proj none)) (proj (some 0))))).union
      ((DefSet.lt_fun (proj (some 0)) (const 0)).inter
        (DefSet.eq_fun (proj none) (const 0))))) fun w ↦ ?_
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · rw [← h3, ← sq, Real.sqrt_sq h2]
      · rw [h2, Real.sqrt_eq_zero'.mpr h1.le]
    · intro h
      rcases le_or_gt 0 (w (some 0)) with h1 | h1
      · exact Or.inl ⟨h1, h ▸ Real.sqrt_nonneg _, by rw [← h, Real.mul_self_sqrt h1]⟩
      · exact Or.inr ⟨h1, by rw [← h, Real.sqrt_eq_zero'.mpr h1.le]⟩
  exact (h0.comp (F := fun w ↦ ![f w]) fun i ↦ by fin_cases i; exact hf).congr fun _ ↦ rfl

theorem abs (hf : DefFun S f) : DefFun S (fun w ↦ |f w|) :=
  (hf.mul hf).sqrt.congr fun _ ↦ Real.sqrt_mul_self_eq_abs _

end DefFun

namespace DefMap

variable {α β γ : Type} {F G : (α → ℝ) → (β → ℝ)}

theorem var (σ : β → α) : DefMap S (fun w : α → ℝ ↦ w ∘ σ) := fun b ↦ DefFun.proj (σ b)

theorem id : DefMap S (fun w : α → ℝ ↦ w) := fun b ↦ DefFun.proj b

theorem const (c : β → ℝ) : DefMap S (fun _ : α → ℝ ↦ c) := fun b ↦ DefFun.const (c b)

theorem add (hF : DefMap S F) (hG : DefMap S G) : DefMap S (fun w ↦ F w + G w) :=
  fun b ↦ (hF b).add (hG b)

theorem sub (hF : DefMap S F) (hG : DefMap S G) : DefMap S (fun w ↦ F w - G w) :=
  fun b ↦ (hF b).sub (hG b)

theorem smul {c : (α → ℝ) → ℝ} (hc : DefFun S c) (hF : DefMap S F) :
    DefMap S (fun w ↦ c w • F w) := fun b ↦ (hc.mul (hF b)).congr fun _ ↦ rfl

theorem comp [Finite β] {H : (β → ℝ) → (γ → ℝ)} (hH : DefMap S H) (hF : DefMap S F) :
    DefMap S (fun w ↦ H (F w)) := fun c ↦ (hH c).comp hF

theorem sumElim {α' : Type} {F₁ : (α → ℝ) → (β → ℝ)} {F₂ : (α → ℝ) → (α' → ℝ)}
    (h₁ : DefMap S F₁) (h₂ : DefMap S F₂) : DefMap S (fun w ↦ Sum.elim (F₁ w) (F₂ w)) := by
  rintro (b | b)
  · exact h₁ b
  · exact h₂ b

end DefMap

/-- Definable Skolem choice for tuples (from PaperLib's `FirstOrder.Language.exists_definableMap_skolem`). -/
theorem exists_defMap_skolem {α : Type} {n : ℕ} {R : Set (α ⊕ Fin n → ℝ)} (hR : DefSet S R) :
    ∃ s : (α → ℝ) → (Fin n → ℝ), DefMap S s ∧
      ∀ x : α → ℝ, (∃ y : Fin n → ℝ, Sum.elim x y ∈ R) → Sum.elim x (s x) ∈ R := by
  -- `+` is `∅`-definable in `S.lang`: its graph is a relation symbol (cf. PaperLib's private
  -- `definableFun_lang_add`, whose argument we repeat).
  have hadd : (∅ : Set ℝ).DefinableFun S.lang (fun v : Fin 2 → ℝ ↦ v 0 + v 1) := by
    let R₃ : Set (Fin 3 → ℝ) := {z | z 2 = z 0 + z 1}
    have hR₃ : S.IsDefinable R₃ :=
      (IsDefinable.poly_zero S (X 2 - X 0 - X 1)).of_eq (by
        ext z; simp only [R₃, mem_ofPred_eq, map_sub, eval_X]; constructor <;> intro h <;> linarith)
    rw [Set.DefinableFun, Set.empty_definable_iff]
    refine ⟨FirstOrder.Language.Relations.formula (R := (⟨R₃, hR₃⟩ : S.lang.Relations 3))
      ![FirstOrder.Language.Term.var (some (0 : Fin 2)),
        FirstOrder.Language.Term.var (some (1 : Fin 2)),
        FirstOrder.Language.Term.var none], Set.ext fun w ↦ ?_⟩
    simp only [Function.tupleGraph, mem_ofPred_eq, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.Relations.formula, FirstOrder.Language.Relations.boundedFormula,
      FirstOrder.Language.BoundedFormula.Realize]
    change w (some 0) + w (some 1) = w none ↔ w none = w (some 0) + w (some 1)
    exact eq_comm
  have h1 : (1 : ℝ) ∈ S.lang.dcl ℝ Set.univ := by
    rw [FirstOrder.Language.mem_dcl_iff, Set.Definable₁]
    exact definable_lang_iff.mpr ((IsDefinable.coord_eq_const S (0 : Fin 1) 1).of_eq (by ext v; simp))
  exact FirstOrder.Language.exists_definableMap_skolem hadd (fun z ↦ ⟨z / 2, add_halves z⟩)
    ⟨1, h1, one_pos⟩ n hR

/-- Graph bridge: for `g : ℝ^n → ℝ`, PaperLib's `S.IsDefinableFun Set.univ g` (graph in `ℝ^{n+1}`) is
`DefFun S g`. -/
theorem isDefinableFun_univ_iff_defFun {n : ℕ} {g : (Fin n → ℝ) → ℝ} :
    S.IsDefinableFun Set.univ g ↔ DefFun S g := by
  let τ : Option (Fin n) → Fin (n + 1) := fun o ↦ o.elim (Fin.last n) Fin.castSucc
  let σ : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some
  constructor
  · intro h
    refine (DefSet.comp (defSet_iff_isDefinable.mpr h) σ).of_eq ?_
    ext w
    have hi : Fin.init (w ∘ σ) = w ∘ some := by ext i; simp [Fin.init, σ]
    simp only [mem_ofPred_eq, mem_univ, true_and, hi]
    change w (σ (Fin.last n)) = _ ↔ _
    simp [σ, eq_comm, Function.tupleGraph]
  · intro h
    refine defSet_iff_isDefinable.mp ((DefSet.comp h τ).of_eq ?_)
    ext z
    have hi : (z ∘ τ) ∘ some = Fin.init z := by ext i; simp [Fin.init, τ]
    simp only [Function.tupleGraph, mem_ofPred_eq, hi, mem_univ, true_and]
    change _ = z (τ none) ↔ _
    simp [τ, eq_comm]

end Tuples

/-! ### Definable subsets, functions and set valued maps of `ℝ^p` -/

section Euclidean

open Real.OMinimalStructure

variable (S : Real.OMinimalStructure) {p : ℕ}

local notation "𝔼" p => EuclideanSpace ℝ (Fin p)

/-- A subset `A ⊆ ℝ^p` is definable in `S` (arXiv:1909.10300v4, §4.1). -/
def IsDefinableIn (A : Set (𝔼 p)) : Prop := S.IsDefinable {x : Fin p → ℝ | WithLp.toLp 2 x ∈ A}

/-- A function `f : ℝ^p → ℝ` is definable in `S`: its graph is definable in `ℝ^{p+1}`
(arXiv:1909.10300v4, §4.1). -/
def IsDefinableFunIn (f : (𝔼 p) → ℝ) : Prop :=
  S.IsDefinable {z : Fin (p + 1) → ℝ | z (Fin.last p) = f (WithLp.toLp 2 (Fin.init z))}

/-- A set valued map `D : ℝ^p ⇉ ℝ^p` is definable in `S`: its graph `{(x, v) | v ∈ D x}` is definable
in `ℝ^{p+p}` (arXiv:1909.10300v4, §4.1). -/
def IsDefinableSetValued (D : (𝔼 p) → Set (𝔼 p)) : Prop :=
  S.IsDefinable {z : Fin (p + p) → ℝ |
    WithLp.toLp 2 (splitRight z) ∈ D (WithLp.toLp 2 (splitLeft z))}

variable {S}

theorem isDefinableIn_iff {A : Set (𝔼 p)} :
    IsDefinableIn S A ↔ DefSet S {x : Fin p → ℝ | WithLp.toLp 2 x ∈ A} :=
  defSet_iff_isDefinable.symm

theorem isDefinableFunIn_iff {f : (𝔼 p) → ℝ} :
    IsDefinableFunIn S f ↔ DefFun S (fun x : Fin p → ℝ ↦ f (WithLp.toLp 2 x)) := by
  rw [← isDefinableFun_univ_iff_defFun, IsDefinableFunIn, isDefinableFun_iff]
  exact iff_of_eq (congrArg _ (by ext z; simp))

/-- PaperLib's Euclidean definable functions (`IsDefinableEuclideanFun` on `Set.univ`) are the same. -/
theorem isDefinableFunIn_iff_isDefinableEuclideanFun {f : (𝔼 p) → ℝ} :
    IsDefinableFunIn S f ↔ S.IsDefinableEuclideanFun Set.univ f := by
  rw [IsDefinableFunIn, isDefinableEuclideanFun_iff, isDefinableFun_iff]
  exact iff_of_eq (congrArg _ (by ext z; simp))

theorem isDefinableSetValued_iff {D : (𝔼 p) → Set (𝔼 p)} :
    IsDefinableSetValued S D ↔
      DefSet S {w : Fin p ⊕ Fin p → ℝ | WithLp.toLp 2 (w ∘ Sum.inr) ∈ D (WithLp.toLp 2 (w ∘ Sum.inl))} := by
  let e : Fin p ⊕ Fin p ≃ Fin (p + p) := finSumFinEquiv
  rw [IsDefinableSetValued, ← defSet_iff_isDefinable]
  constructor
  · intro h
    refine (h.comp e.symm).of_eq ?_
    ext w
    have hl : splitLeft (w ∘ e.symm) = w ∘ Sum.inl := by ext i; simp [splitLeft, e]
    have hr : splitRight (w ∘ e.symm) = w ∘ Sum.inr := by
      ext i; exact congrArg w (finSumFinEquiv_symm_apply_natAdd i)
    simp [hl, hr]
  · intro h
    refine (h.comp e).of_eq ?_
    ext z
    have hl : z ∘ e ∘ Sum.inl = splitLeft z := by ext i; simp [splitLeft, e]
    have hr : z ∘ e ∘ Sum.inr = splitRight z := by ext i; simp [splitRight, e]
    simp only [mem_ofPred_eq, Function.comp_assoc, hl, hr]

variable {α : Type} {F G : (α → ℝ) → (Fin p → ℝ)}

theorem IsDefinableIn.defSet {A : Set (𝔼 p)} (hA : IsDefinableIn S A) (hF : DefMap S F) :
    DefSet S {w | WithLp.toLp 2 (F w) ∈ A} :=
  (isDefinableIn_iff.mp hA).preimage hF

theorem IsDefinableFunIn.defFun {f : (𝔼 p) → ℝ} (hf : IsDefinableFunIn S f) (hF : DefMap S F) :
    DefFun S (fun w ↦ f (WithLp.toLp 2 (F w))) :=
  (isDefinableFunIn_iff.mp hf).comp hF

theorem IsDefinableSetValued.defSet {D : (𝔼 p) → Set (𝔼 p)} (hD : IsDefinableSetValued S D)
    (hF : DefMap S F) (hG : DefMap S G) :
    DefSet S {w | WithLp.toLp 2 (G w) ∈ D (WithLp.toLp 2 (F w))} :=
  ((isDefinableSetValued_iff.mp hD).preimage (hF.sumElim hG)).of_eq (by ext w; simp [Function.comp_def])

theorem defFun_inner (hF : DefMap S F) (hG : DefMap S G) :
    DefFun S (fun w ↦ ⟪WithLp.toLp 2 (F w), WithLp.toLp 2 (G w)⟫ : (α → ℝ) → ℝ) :=
  (DefFun.sum Finset.univ fun i _ ↦ (hG i).mul (hF i)).congr fun w ↦ by
    simp [PiLp.inner_apply]

theorem defFun_norm (hF : DefMap S F) :
    DefFun S (fun w ↦ ‖(WithLp.toLp 2 (F w) : 𝔼 p)‖) :=
  (defFun_inner hF hF).sqrt.congr fun w ↦ by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- `{x | 0 ∈ D x}` is definable. -/
theorem IsDefinableSetValued.isDefinableIn_critical {D : (𝔼 p) → Set (𝔼 p)}
    (hD : IsDefinableSetValued S D) : IsDefinableIn S {x | (0 : 𝔼 p) ∈ D x} :=
  isDefinableIn_iff.mpr ((hD.defSet (DefMap.id) (DefMap.const 0)).of_eq (by ext w; simp))

/-- Preimage of a definable subset of `ℝ` (as a subset of `Fin 1 → ℝ`) under a definable function. -/
theorem IsDefinableFunIn.isDefinableIn_preimage {f : (𝔼 p) → ℝ} (hf : IsDefinableFunIn S f)
    {B : Set ℝ} (hB : DefSet S {w : Fin 1 → ℝ | w 0 ∈ B}) : IsDefinableIn S (f ⁻¹' B) :=
  isDefinableIn_iff.mpr ((hB.preimage (F := fun x : Fin p → ℝ ↦ ![f (WithLp.toLp 2 x)])
    fun i ↦ by fin_cases i; exact isDefinableFunIn_iff.mp hf).of_eq (by ext; simp))

/-- Image of a definable subset of `ℝ^p` under a definable function, as a subset of `ℝ`. -/
theorem IsDefinableFunIn.defSet_image {f : (𝔼 p) → ℝ} (hf : IsDefinableFunIn S f)
    {A : Set (𝔼 p)} (hA : IsDefinableIn S A) : DefSet S {w : Fin 1 → ℝ | w 0 ∈ f '' A} := by
  have hR : DefSet S {w : Fin 1 ⊕ Fin p → ℝ |
      WithLp.toLp 2 (w ∘ Sum.inr) ∈ A ∧ f (WithLp.toLp 2 (w ∘ Sum.inr)) = w (Sum.inl 0)} :=
    (hA.defSet (DefMap.var Sum.inr)).inter
      (DefSet.eq_fun (hf.defFun (DefMap.var Sum.inr)) (DefFun.proj (Sum.inl 0)))
  refine hR.exists_.of_eq ?_
  ext v
  simp only [mem_ofPred_eq, mem_image, Sum.elim_comp_inr, Sum.elim_inl]
  exact ⟨fun ⟨u, hu, hfu⟩ ↦ ⟨_, hu, hfu⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨x.ofLp, by simpa using hx, by simpa using hfx⟩⟩

/-- The set of `D`-critical values `{f x | 0 ∈ D x}` is definable (as a subset of `ℝ`). -/
theorem defSet_criticalValues {D : (𝔼 p) → Set (𝔼 p)} {f : (𝔼 p) → ℝ}
    (hD : IsDefinableSetValued S D) (hf : IsDefinableFunIn S f) :
    DefSet S {w : Fin 1 → ℝ | w 0 ∈ f '' {x | (0 : 𝔼 p) ∈ D x}} :=
  hf.defSet_image hD.isDefinableIn_critical

/-- `x ↦ inf {‖v‖ | v ∈ D x}` is definable when `D` has nonempty values. -/
theorem IsDefinableSetValued.isDefinableFunIn_minNorm {D : (𝔼 p) → Set (𝔼 p)}
    (hD : IsDefinableSetValued S D) (hne : ∀ x, (D x).Nonempty) :
    IsDefinableFunIn S (fun x ↦ sInf ((‖·‖) '' D x)) := by
  rw [isDefinableFunIn_iff]
  -- variables: `none` is the value `y`, `some i` the point `x`; the quantified block is `v`.
  have hlow : DefSet S {w : Option (Fin p) → ℝ | ∀ u : Fin p → ℝ,
      Sum.elim w u ∈ {z : Option (Fin p) ⊕ Fin p → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inr) ∈ D (WithLp.toLp 2 (z ∘ Sum.inl ∘ some)) →
          z (Sum.inl none) ≤ ‖(WithLp.toLp 2 (z ∘ Sum.inr) : 𝔼 p)‖}} :=
    DefSet.forall_ ((hD.defSet (DefMap.var (Sum.inl ∘ some)) (DefMap.var Sum.inr)).imp
      (DefSet.le_fun (DefFun.proj _) (defFun_norm (DefMap.var Sum.inr))))
  have hup : DefSet S {w : Option (Fin p) → ℝ | ∀ u : Fin 1 → ℝ,
      Sum.elim w u ∈ {z : Option (Fin p) ⊕ Fin 1 → ℝ | z (Sum.inl none) < z (Sum.inr 0) →
        ∃ u' : Fin p → ℝ, Sum.elim z u' ∈ {z' : (Option (Fin p) ⊕ Fin 1) ⊕ Fin p → ℝ |
          WithLp.toLp 2 (z' ∘ Sum.inr) ∈ D (WithLp.toLp 2 (z' ∘ Sum.inl ∘ Sum.inl ∘ some)) ∧
            ‖(WithLp.toLp 2 (z' ∘ Sum.inr) : 𝔼 p)‖ < z' (Sum.inl (Sum.inr 0))}}} :=
    DefSet.forall_ ((DefSet.lt_fun (DefFun.proj _) (DefFun.proj _)).imp
      (DefSet.exists_ ((hD.defSet (DefMap.var (Sum.inl ∘ Sum.inl ∘ some)) (DefMap.var Sum.inr)).inter
        (DefSet.lt_fun (defFun_norm (DefMap.var Sum.inr)) (DefFun.proj _)))))
  refine DefFun.of_graph (hlow.inter hup) fun w ↦ ?_
  simp only [mem_inter_iff, mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  set K := (‖·‖) '' D (WithLp.toLp 2 (fun i ↦ w (some i))) with hK
  have hbdd : BddBelow K := ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg v⟩
  have hne' : K.Nonempty := (hne _).image _
  constructor
  · rintro ⟨hl, hu⟩
    refine le_antisymm ?_ (le_csInf hne' ?_)
    · by_contra hlt
      obtain ⟨u', hu'D, hu'⟩ := hu ![sInf K] (by simpa using hlt)
      exact absurd (csInf_le hbdd ⟨_, hu'D, rfl⟩) (by simpa using hu')
    · rintro _ ⟨v, hv, rfl⟩
      exact hl v.ofLp (by simpa using hv)
  · intro h
    refine ⟨fun u hu ↦ h ▸ csInf_le hbdd ⟨_, hu, rfl⟩, fun u hu ↦ ?_⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd hne').mp (h ▸ hu)
    exact ⟨v.ofLp, by simpa using hv, by simpa using hlt⟩

end Euclidean

/-! ### One variable -/

section OneVariable

open Real.OMinimalStructure

variable {S : Real.OMinimalStructure}

/-- A subset of `ℝ` is definable. -/
def DefSet₁ (S : Real.OMinimalStructure) (A : Set ℝ) : Prop := DefSet S {w : Fin 1 → ℝ | w 0 ∈ A}

/-- A function `ℝ → ℝ` is definable (on all of `ℝ`). -/
def DefFun₁ (S : Real.OMinimalStructure) (g : ℝ → ℝ) : Prop := DefFun S (fun w : Fin 1 → ℝ ↦ g (w 0))

lemma vecCons_zero_eq (w : Fin 1 → ℝ) : ![w 0] = w := by ext i; fin_cases i; rfl

theorem DefSet₁.isFiniteUnionOfPointsAndIntervals {A : Set ℝ} (hA : DefSet₁ S A) :
    A.IsFiniteUnionOfPointsAndIntervals := by
  have := (defSet_iff_isDefinable.mp hA).isFiniteUnionOfPointsAndIntervals_fin_one
  simpa using this

theorem DefSet₁.Ioo (a b : ℝ) : DefSet₁ S (Set.Ioo a b) :=
  ((DefSet.lt_fun (DefFun.const a) (DefFun.proj 0)).inter
    (DefSet.lt_fun (DefFun.proj 0) (DefFun.const b))).of_eq (by ext; simp)

/-- The germ at `u⁺` of a definable subset of `ℝ` is either full or empty. -/
theorem DefSet₁.germ {A : Set ℝ} (hA : DefSet₁ S A) {u v : ℝ} (huv : u < v) :
    ∃ v' ∈ Set.Ioc u v, Set.Ioo u v' ⊆ A ∨ Disjoint (Set.Ioo u v') A :=
  hA.isFiniteUnionOfPointsAndIntervals.exists_Ioc_subset_or_disjoint_Ioo huv

theorem DefFun₁.isDefinableFun {g : ℝ → ℝ} (hg : DefFun₁ S g) {A : Set ℝ} (hA : DefSet₁ S A) :
    S.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ A} (fun x ↦ g (x 0)) :=
  (isDefinableFun_univ_iff_defFun.mpr hg).mono (defSet_iff_isDefinable.mp hA) (subset_univ _)

/-- A definable `g : ℝ → ℝ` is `C¹` at all but finitely many points of an open definable set. -/
theorem DefFun₁.finite_not_contDiffAt {g : ℝ → ℝ} (hg : DefFun₁ S g) {A : Set ℝ} (hA : DefSet₁ S A)
    (hAo : IsOpen A) : {t | t ∈ A ∧ ¬ ContDiffAt ℝ 1 g t}.Finite := by
  have hUo : IsOpen {x : Fin 1 → ℝ | x 0 ∈ A} := hAo.preimage (continuous_apply 0)
  simpa using finite_not_contDiffAt_one_of_isDefinableFun hUo (hg.isDefinableFun hA)

/-- A definable `g : ℝ → ℝ` is continuous at all but finitely many points of an open definable set. -/
theorem DefFun₁.finite_not_continuousAt {g : ℝ → ℝ} (hg : DefFun₁ S g) {A : Set ℝ}
    (hA : DefSet₁ S A) (hAo : IsOpen A) : {t | t ∈ A ∧ ¬ ContinuousAt g t}.Finite :=
  (hg.finite_not_contDiffAt hA hAo).subset fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (h.continuousAt)⟩

/-- The set where a definable `g : ℝ → ℝ` has a nonnegative derivative is definable. -/
theorem DefFun₁.defSet₁_hasDerivAt_nonneg {g : ℝ → ℝ} (hg : DefFun₁ S g) :
    DefSet₁ S {t | ∃ L, 0 ≤ L ∧ HasDerivAt g L t} := by
  have h := IsDefinable.hasPartialDerivAt_graph isOpen_univ
    (isDefinableFun_univ_iff_defFun.mpr hg) (0 : Fin 1)
  let σ : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
  have h2 : DefSet S {w : Fin 1 ⊕ Fin 1 → ℝ | HasDerivAt g (w (Sum.inr 0)) (w (Sum.inl 0))} := by
    refine ((defSet_iff_isDefinable.mpr h).comp σ).of_eq ?_
    ext w
    have hupd : ∀ t : ℝ, Function.update (Fin.init (w ∘ σ)) 0 t 0 = t := fun t ↦ by simp
    simp only [mem_ofPred_eq, mem_univ, true_and, hupd]
    rfl
  refine ((h2.inter (DefSet.le_fun (DefFun.const 0) (DefFun.proj (Sum.inr 0)))).exists_).of_eq ?_
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨u 0, h2, h1⟩, fun ⟨L, h1, h2⟩ ↦ ⟨![L], by simpa using h2, by simpa using h1⟩⟩

theorem DefFun₁.of_defFun {g : (Fin 1 → ℝ) → ℝ} (hg : DefFun S g) : DefFun₁ S (fun t ↦ g ![t]) :=
  hg.congr fun w ↦ by show g w = g ![w 0]; rw [vecCons_zero_eq]

end OneVariable



end SVaiterLib.Conservative
