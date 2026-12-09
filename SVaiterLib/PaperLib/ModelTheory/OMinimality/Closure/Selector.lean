/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/Closure/Selector.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/Closure/Selector.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import SVaiterLib.PaperLib.ModelTheory.Stability.DefinableClosure

import SVaiterLib.PaperLib.ModelTheory.OMinimality.Basic
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Canonical Midpoint-Endpoint Selector and Definable Skolem Functions

The canonical `3`-branch midpoint-endpoint selector `FirstOrder.Language.midpointEndpointSelector`
on `2`-divisible ordered abelian groups, its membership theorem for nonempty unary definable sets
(`FirstOrder.Language.midpointEndpointSelector_mem`), uniform parameter-definability
(`FirstOrder.Language.definableFun_midpointEndpointSelector`), and unary and finite-arity definable
Skolem choice (`FirstOrder.Language.exists_definableFun_skolem`,
`FirstOrder.Language.exists_definableMap_skolem`).

## Main declarations

- `FirstOrder.Language.midpointEndpointSelector`,
  `FirstOrder.Language.midpointEndpointSelector_def`,
  `FirstOrder.Language.midpointEndpointSelector_empty`,
  `FirstOrder.Language.midpointEndpointSelector_of_zero_mem`,
  `FirstOrder.Language.midpointEndpointSelector_mem`.
- `FirstOrder.Language.definableFun_add_of_definableFun`,
  `FirstOrder.Language.definableFun_sub_of_definableFun`.
- `FirstOrder.Language.definableFun_midpointEndpointSelector`,
  `FirstOrder.Language.exists_definableFun_skolem`,
  `FirstOrder.Language.exists_definableMap_skolem`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section DefinableChoice

section SelectorDef

variable {M : Type*} [LinearOrder M] [AddCommGroup M]

/-- Canonical **midpoint-endpoint selector** `midpointEndpointSelector hdiv2 e S` on subsets
`S ⊆ M` of a `2`-divisible linearly ordered abelian group `M` with step parameter `e : M`:
- returns `0` if `0 ∈ S`;
- otherwise, if `S ∩ (0, +∞)` is nonempty and admits a greatest lower bound `a`, returns `a` if
  `a ∈ S`, `a + e` if `a ∉ S` and `(a, +∞) ⊆ S`, or `½(a + b)` when `Sᶜ ∩ (a, +∞)` has `IsGLB` `b`;
- otherwise, if `S ∩ (-∞, 0)` is nonempty and admits a least upper bound `b`, returns `b` if
  `b ∈ S`, `b - e` if `b ∉ S` and `(-∞, b) ⊆ S`, or `½(a + b)` when `Sᶜ ∩ (-∞, b)` has `IsLUB` `a`;
- otherwise returns `0`. -/
noncomputable def midpointEndpointSelector (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    (e : M) (S : Set M) : M :=
  @ite M ((0 : M) ∈ S) (Classical.propDecidable _) 0
    (@ite M (S ∩ Set.Ioi 0).Nonempty (Classical.propDecidable _)
      (@dite M (∃ a : M, IsGLB (S ∩ Set.Ioi 0) a) (Classical.propDecidable _)
        (fun hpos ↦ @ite M (hpos.choose ∈ S) (Classical.propDecidable _) hpos.choose
          (@ite M (Set.Ioi hpos.choose ⊆ S) (Classical.propDecidable _) (hpos.choose + e)
            (@dite M (∃ b : M, IsGLB (Sᶜ ∩ Set.Ioi hpos.choose) b) (Classical.propDecidable _)
              (fun hcomp ↦ (hdiv2 (hpos.choose + hcomp.choose)).choose) (fun _ ↦ 0))))
        (fun _ ↦ 0))
      (@ite M (S ∩ Set.Iio 0).Nonempty (Classical.propDecidable _)
        (@dite M (∃ b : M, IsLUB (S ∩ Set.Iio 0) b) (Classical.propDecidable _)
          (fun hneg ↦ @ite M (hneg.choose ∈ S) (Classical.propDecidable _) hneg.choose
            (@ite M (Set.Iio hneg.choose ⊆ S) (Classical.propDecidable _) (hneg.choose - e)
              (@dite M (∃ a : M, IsLUB (Sᶜ ∩ Set.Iio hneg.choose) a) (Classical.propDecidable _)
                (fun hcomp ↦ (hdiv2 (hcomp.choose + hneg.choose)).choose) (fun _ ↦ 0))))
          (fun _ ↦ 0)) 0))

/-- Definitional equality for `FirstOrder.Language.midpointEndpointSelector`. -/
lemma midpointEndpointSelector_def (hdiv2 : ∀ z : M, ∃ w : M, w + w = z) (e : M) (S : Set M) :
    midpointEndpointSelector hdiv2 e S =
      @ite M ((0 : M) ∈ S) (Classical.propDecidable _) 0
        (@ite M (S ∩ Set.Ioi 0).Nonempty (Classical.propDecidable _)
          (@dite M (∃ a : M, IsGLB (S ∩ Set.Ioi 0) a) (Classical.propDecidable _)
            (fun hpos ↦ @ite M (hpos.choose ∈ S) (Classical.propDecidable _) hpos.choose
              (@ite M (Set.Ioi hpos.choose ⊆ S) (Classical.propDecidable _) (hpos.choose + e)
                (@dite M (∃ b : M, IsGLB (Sᶜ ∩ Set.Ioi hpos.choose) b) (Classical.propDecidable _)
                  (fun hcomp ↦ (hdiv2 (hpos.choose + hcomp.choose)).choose) (fun _ ↦ 0))))
            (fun _ ↦ 0))
          (@ite M (S ∩ Set.Iio 0).Nonempty (Classical.propDecidable _)
            (@dite M (∃ b : M, IsLUB (S ∩ Set.Iio 0) b) (Classical.propDecidable _)
              (fun hneg ↦ @ite M (hneg.choose ∈ S) (Classical.propDecidable _) hneg.choose
                (@ite M (Set.Iio hneg.choose ⊆ S) (Classical.propDecidable _) (hneg.choose - e)
                  (@dite M (∃ a : M, IsLUB (Sᶜ ∩ Set.Iio hneg.choose) a) (Classical.propDecidable _)
                    (fun hcomp ↦ (hdiv2 (hcomp.choose + hneg.choose)).choose) (fun _ ↦ 0))))
              (fun _ ↦ 0)) 0)) := rfl

/-- On the empty set, `midpointEndpointSelector` evaluates to `0`. -/
@[simp, grind =]
theorem midpointEndpointSelector_empty (hdiv2 : ∀ z : M, ∃ w : M, w + w = z) (e : M) :
    midpointEndpointSelector hdiv2 e (∅ : Set M) = 0 := by
  simp [midpointEndpointSelector]

/-- Whenever `0 ∈ S`, `midpointEndpointSelector` evaluates to `0`. -/
@[simp, grind =]
theorem midpointEndpointSelector_of_zero_mem (hdiv2 : ∀ z : M, ∃ w : M, w + w = z) (e : M)
    {S : Set M} (h0 : (0 : M) ∈ S) :
    midpointEndpointSelector hdiv2 e S = 0 := by
  simp [midpointEndpointSelector, h0]

end SelectorDef

section MidpointLemmas

variable {M : Type*} [LinearOrder M] [AddCommGroup M] [IsOrderedAddMonoid M]

private lemma half_unique {w₁ w₂ : M} (h : w₁ + w₁ = w₂ + w₂) : w₁ = w₂ := by
  rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
  · exact False.elim ((add_lt_add hlt hlt).ne h)
  · rfl
  · exact False.elim ((add_lt_add hgt hgt).ne' h)

private lemma half_choose_eq_iff (hdiv2 : ∀ z : M, ∃ w : M, w + w = z) {z w : M} :
    (hdiv2 z).choose = w ↔ w + w = z :=
  ⟨fun h ↦ h ▸ (hdiv2 z).choose_spec, fun h ↦ half_unique ((hdiv2 z).choose_spec.trans h.symm)⟩

private lemma half_choose_mem_Ioo (hdiv2 : ∀ z : M, ∃ w : M, w + w = z) {a b : M} (hab : a < b) :
    (hdiv2 (a + b)).choose ∈ Set.Ioo a b := by
  set m := (hdiv2 (a + b)).choose
  have hm : m + m = a + b := (hdiv2 (a + b)).choose_spec
  refine ⟨by_contra fun hma ↦ ((add_le_add (le_of_not_gt hma) (le_of_not_gt hma)).trans_lt
      (add_lt_add_right hab a)).ne hm,
    by_contra fun hbm ↦ ((add_lt_add_left hab b).trans_le
      (add_le_add (le_of_not_gt hbm) (le_of_not_gt hbm))).ne hm.symm⟩

end MidpointLemmas

section IntervalHelpers

private lemma exists_Ioo_right_of_isGLB_notMem {M : Type*} [LinearOrder M] [DenselyOrdered M]
    {T : Set M} {a : M} (hT : T.IsFiniteUnionOfPointsAndIntervals) (hne : T.Nonempty)
    (hglb : IsGLB T a) (ha : a ∉ T) : ∃ u > a, Set.Ioo a u ⊆ T := by
  let _ : TopologicalSpace M := Preorder.topology M; have _ : OrderTopology M := ⟨rfl⟩
  refine (exists_Ioo_subset_of_mem_closure_sdiff hT ⟨hglb.mem_closure hne, ha⟩).elim
    (fun ⟨u, hua, hu_sub⟩ ↦ let ⟨w, hwu, hwa⟩ := exists_between hua
      False.elim (hwa.not_ge (hglb.1 (hu_sub ⟨hwu, hwa⟩)))) id

private lemma exists_Ioo_left_of_isLUB_notMem {M : Type*} [LinearOrder M] [DenselyOrdered M]
    {T : Set M} {b : M} (hT : T.IsFiniteUnionOfPointsAndIntervals) (hne : T.Nonempty)
    (hlub : IsLUB T b) (hb : b ∉ T) : ∃ u < b, Set.Ioo u b ⊆ T := by
  let _ : TopologicalSpace M := Preorder.topology M; have _ : OrderTopology M := ⟨rfl⟩
  refine (exists_Ioo_subset_of_mem_closure_sdiff hT ⟨hlub.mem_closure hne, hb⟩).elim id
    (fun ⟨v, hvb, hv_sub⟩ ↦ let ⟨w, hbw, hwv⟩ := exists_between hvb
      False.elim (hbw.not_ge (hlub.1 (hv_sub ⟨hbw, hwv⟩))))

private lemma definable₁_Ioi_elem {L : Language} {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] (c : M) :
    (Set.univ : Set M).Definable₁ L (Set.Ioi c) :=
  (L.definableFun_const (Fin 1) (mem_univ c)).definable_lt (Set.DefinableFun.proj L)

private lemma definable₁_Iio_elem {L : Language} {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] (c : M) :
    (Set.univ : Set M).Definable₁ L (Set.Iio c) :=
  (Set.DefinableFun.proj L).definable_lt (L.definableFun_const (Fin 1) (mem_univ c))

end IntervalHelpers

section SelectorMem

variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [AddCommGroup M] [IsOrderedAddMonoid M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- For any positive step `0 < e` and any nonempty unary `M`-definable subset `S ⊆ M`, the
canonical midpoint-endpoint selector chooses an element `midpointEndpointSelector hdiv2 e S ∈ S`. -/
theorem midpointEndpointSelector_mem (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    {e : M} (he : 0 < e) {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S)
    (hne : S.Nonempty) : midpointEndpointSelector hdiv2 e S ∈ S := by
  rw [midpointEndpointSelector_def]
  split_ifs with h0 hS_pos hpos ha_mem hray_pos hcomp_pos hS_neg hneg hb_mem hray_neg hcomp_neg
  · exact h0
  · exact ha_mem
  · exact hray_pos (lt_add_of_pos_right _ he)
  · have hSpos_def : (Set.univ : Set M).Definable₁ L (S ∩ Set.Ioi 0) :=
      hS.inter (definable₁_Ioi_elem 0)
    obtain ⟨u, hua, hu_sub⟩ := exists_Ioo_right_of_isGLB_notMem
      hSpos_def.isFiniteUnionOfPointsAndIntervals hS_pos hpos.choose_spec (fun h ↦ ha_mem h.1)
    have hu_lb : u ∈ lowerBounds (Sᶜ ∩ Set.Ioi hpos.choose) := fun z ⟨hz_notS, hza⟩ ↦
      by_contra fun hzu ↦ hz_notS (hu_sub ⟨hza, lt_of_not_ge hzu⟩).1
    have hmid := half_choose_mem_Ioo hdiv2 (hua.trans_le (hcomp_pos.choose_spec.2 hu_lb))
    exact by_contra fun hz_notS ↦ hmid.2.not_ge (hcomp_pos.choose_spec.1 ⟨hz_notS, hmid.1⟩)
  · obtain ⟨z, hza, hz_not⟩ := not_subset.mp hray_pos
    exact False.elim (hcomp_pos (exists_isGLB_of_definable₁
      (hS.compl.inter (definable₁_Ioi_elem hpos.choose)) ⟨z, hz_not, hza⟩
      ⟨hpos.choose, fun _ hz ↦ hz.2.le⟩))
  · exact False.elim (hpos (exists_isGLB_of_definable₁
      (hS.inter (definable₁_Ioi_elem 0)) hS_pos ⟨0, fun _ hz ↦ hz.2.le⟩))
  · exact hb_mem
  · exact hray_neg (sub_lt_self _ he)
  · have hSneg_def : (Set.univ : Set M).Definable₁ L (S ∩ Set.Iio 0) :=
      hS.inter (definable₁_Iio_elem 0)
    obtain ⟨u, hub, hu_sub⟩ := exists_Ioo_left_of_isLUB_notMem
      hSneg_def.isFiniteUnionOfPointsAndIntervals hS_neg hneg.choose_spec (fun h ↦ hb_mem h.1)
    have hu_ub : u ∈ upperBounds (Sᶜ ∩ Set.Iio hneg.choose) := fun z ⟨hz_notS, hzb⟩ ↦
      by_contra fun huz ↦ hz_notS (hu_sub ⟨lt_of_not_ge huz, hzb⟩).1
    have hmid := half_choose_mem_Ioo hdiv2 ((hcomp_neg.choose_spec.2 hu_ub).trans_lt hub)
    exact by_contra fun hz_notS ↦ hmid.1.not_ge (hcomp_neg.choose_spec.1 ⟨hz_notS, hmid.2⟩)
  · obtain ⟨z, hzb, hz_not⟩ := not_subset.mp hray_neg
    exact False.elim (hcomp_neg (exists_isLUB_of_definable₁
      (hS.compl.inter (definable₁_Iio_elem hneg.choose)) ⟨z, hz_not, hzb⟩
      ⟨hneg.choose, fun _ hz ↦ hz.2.le⟩))
  · exact False.elim (hneg (exists_isLUB_of_definable₁
      (hS.inter (definable₁_Iio_elem 0)) hS_neg ⟨0, fun _ hz ↦ hz.2.le⟩))
  · obtain ⟨x, hx⟩ := hne
    rcases lt_trichotomy x 0 with hx_lt | rfl | hx_gt
    exacts [False.elim (hS_neg ⟨x, hx, hx_lt⟩), False.elim (h0 hx),
      False.elim (hS_pos ⟨x, hx, hx_gt⟩)]

end SelectorMem

section SelectorDefinabilityAndSkolem

section GeneralDefinableFunHelpers

private lemma definableFun_const_of_mem_dcl {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {c : M} (hc : c ∈ L.dcl M A) (α : Type*) :
    A.DefinableFun L (fun _ : α → M ↦ c) := by
  rw [Set.DefinableFun]
  convert hc.preimage_comp (fun _ : Fin 1 ↦ (none : Option α)) using 1
  ext w; simp [Function.tupleGraph, eq_comm]

private lemma definableFun_comp_map {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {α β : Type*} (k : α → β) {f : (α → M) → M}
    (hf : A.DefinableFun L f) : A.DefinableFun L (fun w : β → M ↦ f (w ∘ k)) := by
  rw [Set.DefinableFun]
  convert (hf : A.Definable L f.tupleGraph).preimage_comp (Option.map k) using 1
  ext w; simp only [Function.tupleGraph, mem_ofPred_eq, mem_preimage]
  exact Eq.to_iff (congr_arg₂ (· = ·) (congr_arg f (funext fun _ ↦ rfl)) rfl)

private lemma zero_mem_dcl_empty {L : Language} {M : Type*} [AddCommGroup M] [L.Structure M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1)) :
    (0 : M) ∈ L.dcl M ∅ := by
  have hmap : (∅ : Set M).DefinableMap L (fun v : Fin 1 → M ↦ ![v 0, v 0]) := fun i ↦ by
    fin_cases i <;> exact Set.DefinableFun.proj L
  have heq := (hadd.comp hmap).ofPred_eq (Set.DefinableFun.proj L (i := (0 : Fin 1)))
  rw [mem_dcl_iff, Set.Definable₁]; convert heq using 1; ext v; simp

/-- Pointwise addition of two `A`-definable functions is `A`-definable whenever binary addition is
`∅`-definable. -/
theorem definableFun_add_of_definableFun {L : Language} {M : Type*} [AddCommGroup M]
    [L.Structure M] (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    {A : Set M} {α : Type*} {f g : (α → M) → M}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun v ↦ f v + g v) := by
  have hmap : A.DefinableMap L (fun v : α → M ↦ ![f v, g v]) := fun i ↦ by
    fin_cases i; exacts [hf, hg]
  exact (hadd.mono (empty_subset A)).comp hmap

private lemma definableFun_neg_of_definableFun {L : Language} {M : Type*} [AddCommGroup M]
    [L.Structure M] (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    {A : Set M} {α : Type*} {f : (α → M) → M} (hf : A.DefinableFun L f) :
    A.DefinableFun L (fun v ↦ -f v) := by
  rw [Set.DefinableFun]
  have hsum := definableFun_add_of_definableFun hadd (definableFun_comp_map some hf)
    (Set.DefinableFun.proj L (i := (none : Option α)))
  have h0 := definableFun_const_of_mem_dcl
    ((L.dcl M).monotone (empty_subset A) (zero_mem_dcl_empty hadd)) (Option α)
  convert hsum.ofPred_eq h0 using 1
  ext w; simp only [Function.tupleGraph, mem_ofPred_eq]
  exact ⟨fun h ↦ by rw [← h, add_neg_cancel], fun h ↦ neg_eq_of_add_eq_zero_right h⟩

/-- Pointwise subtraction of two `A`-definable functions is `A`-definable whenever binary addition
is `∅`-definable. -/
theorem definableFun_sub_of_definableFun {L : Language} {M : Type*} [AddCommGroup M]
    [L.Structure M] (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    {A : Set M} {α : Type*} {f g : (α → M) → M}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun v ↦ f v - g v) := by
  simpa only [sub_eq_add_neg] using
    definableFun_add_of_definableFun hadd hf (definableFun_neg_of_definableFun hadd hg)

private lemma definableFun_half_of_definableFun {L : Language} {M : Type*}
    [LinearOrder M] [AddCommGroup M] [IsOrderedAddMonoid M] [L.Structure M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    {A : Set M} {α : Type*} {f : (α → M) → M} (hf : A.DefinableFun L f) :
    A.DefinableFun L (fun v ↦ (hdiv2 (f v)).choose) := by
  rw [Set.DefinableFun]
  have hw_none : A.DefinableFun L (fun w : Option α → M ↦ w none) := Set.DefinableFun.proj L
  convert (definableFun_add_of_definableFun hadd hw_none hw_none).ofPred_eq
    (definableFun_comp_map some hf) using 1
  ext w; simp [Function.tupleGraph, half_choose_eq_iff hdiv2]

/-- Definability of `{w : β ⊕ Fin 1 → M | ∀ z : M, z ∈ T_w → R_ord (w (.inr 0)) z}` for either
`≤` (`dir = true`) or `≥` (`dir = false`). -/
private lemma definable_forall_bound_fiber {L : Language} {M : Type*} [Preorder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    {A : Set M} {β : Type*} {T : Set (β ⊕ Fin 1 → M)} (hT : A.Definable L T) (dir : Bool) :
    A.Definable L {w : β ⊕ Fin 1 → M | ∀ z : M, Sum.elim (w ∘ Sum.inl) ![z] ∈ T →
      if dir then w (.inr 0) ≤ z else z ≤ w (.inr 0)} := by
  let idx₁ : β ⊕ Fin 1 → (β ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 0)
  have hz_mem_T : A.Definable L
      {q : (β ⊕ Fin 1) ⊕ Fin 1 → M | Sum.elim ((q ∘ Sum.inl) ∘ Sum.inl) ![q (.inr 0)] ∈ T} := by
    have hpre₁ := hT.preimage_comp idx₁; convert hpre₁ using 1
    ext q; simp only [mem_ofPred_eq, mem_preimage]
    exact Eq.to_iff (congr_arg (· ∈ T) (funext fun x ↦ match x with
      | .inl _ => rfl | .inr i => by rw [Subsingleton.elim i 0]; rfl))
  cases dir
  · have hle := (Set.DefinableFun.proj L (A := A)
      (i := (Sum.inr 0 : (β ⊕ Fin 1) ⊕ Fin 1))).definable_le
      (Set.DefinableFun.proj L (i := .inl (.inr 0)))
    have himp : A.Definable L {q : (β ⊕ Fin 1) ⊕ Fin 1 → M |
        Sum.elim ((q ∘ Sum.inl) ∘ Sum.inl) ![q (.inr 0)] ∈ T → q (.inr 0) ≤ q (.inl (.inr 0))} := by
      convert hz_mem_T.compl.union hle using 1; ext q; simp [imp_iff_not_or]
    convert himp.forall_of_finite using 1
    ext w; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
      Bool.false_eq_true, ite_false]
    exact ⟨fun h u ↦ h (u 0), fun h z ↦ h ![z]⟩
  · have hle := (Set.DefinableFun.proj L (A := A)
      (i := (.inl (.inr 0) : (β ⊕ Fin 1) ⊕ Fin 1))).definable_le
      (Set.DefinableFun.proj L (i := Sum.inr 0))
    have himp : A.Definable L {q : (β ⊕ Fin 1) ⊕ Fin 1 → M |
        Sum.elim ((q ∘ Sum.inl) ∘ Sum.inl) ![q (.inr 0)] ∈ T → q (.inl (.inr 0)) ≤ q (.inr 0)} := by
      convert hz_mem_T.compl.union hle using 1; ext q; simp [imp_iff_not_or]
    convert himp.forall_of_finite using 1
    ext w; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, ite_true]
    exact ⟨fun h u ↦ h (u 0), fun h z ↦ h ![z]⟩

private lemma definable_isGLB_fiber {L : Language} {M : Type*} [Preorder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    {A : Set M} {β : Type*} {T : Set (β ⊕ Fin 1 → M)} (hT : A.Definable L T) :
    A.Definable L
      {w : β ⊕ Fin 1 → M | IsGLB {z : M | Sum.elim (w ∘ Sum.inl) ![z] ∈ T} (w (.inr 0))} := by
  have hlb := definable_forall_bound_fiber hT true
  convert hlb.inter (definable_forall_bound_fiber hlb false) using 1
  ext w; simp only [IsGLB, IsGreatest, lowerBounds, upperBounds, mem_inter_iff, mem_ofPred_eq,
    ite_true, Bool.false_eq_true, ite_false, Sum.elim_inr, Matrix.cons_val_zero]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr (forall_congr' fun z ↦
    imp_congr (Eq.to_iff (congr_arg (Sum.elim · ![z] ∈ T) (funext fun _ ↦ rfl))) Iff.rfl) Iff.rfl

private lemma definable_isLUB_fiber {L : Language} {M : Type*} [Preorder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    {A : Set M} {β : Type*} {T : Set (β ⊕ Fin 1 → M)} (hT : A.Definable L T) :
    A.Definable L
      {w : β ⊕ Fin 1 → M | IsLUB {z : M | Sum.elim (w ∘ Sum.inl) ![z] ∈ T} (w (.inr 0))} := by
  have hub := definable_forall_bound_fiber hT false
  convert hub.inter (definable_forall_bound_fiber hub true) using 1
  ext w; simp only [IsLUB, IsLeast, lowerBounds, upperBounds, mem_inter_iff, mem_ofPred_eq,
    ite_true, Bool.false_eq_true, ite_false, Sum.elim_inr, Matrix.cons_val_zero]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr (forall_congr' fun z ↦
    imp_congr (Eq.to_iff (congr_arg (Sum.elim · ![z] ∈ T) (funext fun _ ↦ rfl))) Iff.rfl) Iff.rfl

/-- Given a fiberwise functional relation `P : Set M → M → Prop` whose fiber graph is `A`-definable,
selecting `h.choose` if `∃ c, P S c` and `0` otherwise yields an `A`-definable function. -/
private lemma definableFun_uniqueChoiceOrZero {L : Language} {M : Type*} [AddCommGroup M]
    [L.Structure M] (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    {A : Set M} {β : Type*} (P : Set M → M → Prop)
    (huniq : ∀ (S : Set M) {c₁ c₂ : M}, P S c₁ → P S c₂ → c₁ = c₂)
    (S_fam : (β → M) → Set M)
    (hP_def : A.Definable L {w : β ⊕ Fin 1 → M | P (S_fam (w ∘ Sum.inl)) (w (.inr 0))}) :
    A.DefinableFun L (fun x : β → M ↦
      @dite M (∃ c : M, P (S_fam x) c) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0)) := by
  have hex : A.Definable L {x : β → M | ∃ c : M, P (S_fam x) c} := by
    convert hP_def.exists_of_finite using 1
    ext x; simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨![c], hc⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
  rw [Set.DefinableFun]
  have hP_opt : A.Definable L {w : Option β → M | P (S_fam (w ∘ some)) (w none)} := by
    have hpre := hP_def.preimage_comp (Sum.elim some (fun _ ↦ none)); convert hpre using 1
    ext w; simp only [mem_ofPred_eq, mem_preimage]
    exact Eq.to_iff (congr_arg₂ P (congr_arg S_fam (funext fun _ ↦ rfl)) rfl)
  have h0_opt : A.Definable L {w : Option β → M | w none = 0} :=
    (Set.DefinableFun.proj L (i := (none : Option β))).ofPred_eq
      (definableFun_const_of_mem_dcl
        ((L.dcl M).monotone (empty_subset A) (zero_mem_dcl_empty hadd)) (Option β))
  convert hP_opt.union ((hex.preimage_comp some).compl.inter h0_opt) using 1
  ext w; simp only [Function.tupleGraph, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
    mem_preimage]
  by_cases hex_w : ∃ c : M, P (S_fam (w ∘ some)) c
  · rw [dite_eq_left_of_eq_true (eq_true hex_w)]
    simp only [hex_w, not_true_eq_false, false_and, or_false]
    exact ⟨fun h ↦ h ▸ hex_w.choose_spec, fun h ↦ huniq _ hex_w.choose_spec h⟩
  · rw [dite_eq_right_of_eq_false (eq_false hex_w)]
    simp only [hex_w, not_false_eq_true, true_and]
    exact ⟨fun h ↦ Or.inr h.symm, fun h ↦ h.elim (fun hp ↦ False.elim (hex_w ⟨w none, hp⟩)) Eq.symm⟩

private noncomputable def glbOrZero {M : Type*} [Preorder M] [Zero M] (S : Set M) : M :=
  @dite M (∃ a : M, IsGLB S a) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

private noncomputable def lubOrZero {M : Type*} [Preorder M] [Zero M] (S : Set M) : M :=
  @dite M (∃ b : M, IsLUB S b) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

private lemma definableFun_glbOrZero {L : Language} {M : Type*} [LinearOrder M] [AddCommGroup M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    {A : Set M} {β : Type*} {T : Set (β ⊕ Fin 1 → M)} (hT : A.Definable L T) :
    A.DefinableFun L (fun x : β → M ↦ glbOrZero {z : M | Sum.elim x ![z] ∈ T}) :=
  definableFun_uniqueChoiceOrZero hadd IsGLB (fun _ _ _ h₁ h₂ ↦ h₁.unique h₂)
    (fun x ↦ {z : M | Sum.elim x ![z] ∈ T}) (definable_isGLB_fiber hT)

private lemma definableFun_lubOrZero {L : Language} {M : Type*} [LinearOrder M] [AddCommGroup M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    {A : Set M} {β : Type*} {T : Set (β ⊕ Fin 1 → M)} (hT : A.Definable L T) :
    A.DefinableFun L (fun x : β → M ↦ lubOrZero {z : M | Sum.elim x ![z] ∈ T}) :=
  definableFun_uniqueChoiceOrZero hadd IsLUB (fun _ _ _ h₁ h₂ ↦ h₁.unique h₂)
    (fun x ↦ {z : M | Sum.elim x ![z] ∈ T}) (definable_isLUB_fiber hT)

end GeneralDefinableFunHelpers

section SelectorAndSkolemTheorems

private lemma definable_exists_fiber {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {α : Type*} {T : Set (α ⊕ Fin 1 → M)} (hT : A.Definable L T) :
    A.Definable L {x : α → M | ∃ y : M, Sum.elim x ![y] ∈ T} := by
  convert hT.exists_of_finite using 1
  ext x; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨![y], hy⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, by
    have hu_eq : (![u 0] : Fin 1 → M) = u := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    exact hu_eq ▸ hu⟩⟩

/-- Uniform parameter-definability of `FirstOrder.Language.midpointEndpointSelector` across any
`A`-definable relation `R : Set (α ⊕ Fin 1 → M)` with step `e ∈ L.dcl M A`. -/
theorem definableFun_midpointEndpointSelector {L : Language} {M : Type*} [LinearOrder M]
    [AddCommGroup M] [IsOrderedAddMonoid M] [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    {A : Set M} {e : M} (he : e ∈ L.dcl M A) {α : Type*}
    {R : Set (α ⊕ Fin 1 → M)} (hR : A.Definable L R) :
    A.DefinableFun L
      (fun x : α → M ↦ midpointEndpointSelector hdiv2 e {y : M | Sum.elim x ![y] ∈ R}) := by
  classical
  have h0_dcl : (0 : M) ∈ L.dcl M A := (L.dcl M).monotone (empty_subset A) (zero_mem_dcl_empty hadd)
  have h0_α : A.DefinableFun L (fun _ : α → M ↦ (0 : M)) := definableFun_const_of_mem_dcl h0_dcl α
  have h0_α1 : A.DefinableFun L (fun _ : α ⊕ Fin 1 → M ↦ (0 : M)) :=
    definableFun_const_of_mem_dcl h0_dcl (α ⊕ Fin 1)
  have he_fun : A.DefinableFun L (fun _ : α → M ↦ e) := definableFun_const_of_mem_dcl he α
  have hmem_R : ∀ {g : (α → M) → M}, A.DefinableFun L g →
      A.Definable L {x : α → M | Sum.elim x ![g x] ∈ R} := fun {g} hg ↦ by
    have hg_eq : A.Definable L {w : α ⊕ Fin 1 → M | g (w ∘ Sum.inl) = w (.inr 0)} := by
      have hpre := (hg : A.Definable L g.tupleGraph).preimage_comp
        (fun | (none : Option α) => (Sum.inr 0 : α ⊕ Fin 1) | some i => Sum.inl i)
      convert hpre using 1; ext w; simp only [Function.tupleGraph, mem_ofPred_eq, mem_preimage]
      exact Eq.to_iff (congr_arg₂ (· = ·) (congr_arg g (funext fun _ ↦ rfl)) rfl)
    convert (hg_eq.inter hR).exists_of_finite using 1
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun hx ↦ ⟨![g x], rfl, hx⟩, fun ⟨u, hu_eq, huR⟩ ↦
      (funext fun i ↦ by rw [Subsingleton.elim i 0]; simp [hu_eq] : (![g x] : Fin 1 → M) = u) ▸ huR⟩
  have hR_norm : A.Definable L {w : α ⊕ Fin 1 → M | Sum.elim (w ∘ Sum.inl) ![w (.inr 0)] ∈ R} := by
    convert hR using 1; ext w; simp only [mem_ofPred_eq]
    exact Eq.to_iff (congr_arg (· ∈ R) (funext fun p ↦ match p with
      | .inl _ => rfl | .inr i => by rw [Subsingleton.elim i 0]; rfl))
  let y_proj := Set.DefinableFun.proj L (A := A) (i := (Sum.inr 0 : α ⊕ Fin 1))
  let T_pos : Set (α ⊕ Fin 1 → M) :=
    {w | Sum.elim (w ∘ Sum.inl) ![w (.inr 0)] ∈ R} ∩ {w | 0 < w (.inr 0)}
  have hT_pos : A.Definable L T_pos := hR_norm.inter (h0_α1.definable_lt y_proj)
  let a_fn : (α → M) → M := fun x ↦ glbOrZero {y : M | Sum.elim x ![y] ∈ T_pos}
  have ha_fn : A.DefinableFun L a_fn := definableFun_glbOrZero hadd hT_pos
  let C_pos : Set (α ⊕ Fin 1 → M) :=
    {w | Sum.elim (w ∘ Sum.inl) ![w (.inr 0)] ∈ R}ᶜ ∩ {w | a_fn (w ∘ Sum.inl) < w (.inr 0)}
  have hC_pos : A.Definable L C_pos :=
    hR_norm.compl.inter ((definableFun_comp_map Sum.inl ha_fn).definable_lt y_proj)
  let b_pos_fn : (α → M) → M := fun x ↦ glbOrZero {y : M | Sum.elim x ![y] ∈ C_pos}
  have hb_pos_fn : A.DefinableFun L b_pos_fn := definableFun_glbOrZero hadd hC_pos
  let T_neg : Set (α ⊕ Fin 1 → M) :=
    {w | Sum.elim (w ∘ Sum.inl) ![w (.inr 0)] ∈ R} ∩ {w | w (.inr 0) < 0}
  have hT_neg : A.Definable L T_neg := hR_norm.inter (y_proj.definable_lt h0_α1)
  let b_fn : (α → M) → M := fun x ↦ lubOrZero {y : M | Sum.elim x ![y] ∈ T_neg}
  have hb_fn : A.DefinableFun L b_fn := definableFun_lubOrZero hadd hT_neg
  let C_neg : Set (α ⊕ Fin 1 → M) :=
    {w | Sum.elim (w ∘ Sum.inl) ![w (.inr 0)] ∈ R}ᶜ ∩ {w | w (.inr 0) < b_fn (w ∘ Sum.inl)}
  have hC_neg : A.Definable L C_neg :=
    hR_norm.compl.inter (y_proj.definable_lt (definableFun_comp_map Sum.inl hb_fn))
  let a_neg_fn : (α → M) → M := fun x ↦ lubOrZero {y : M | Sum.elim x ![y] ∈ C_neg}
  have ha_neg_fn : A.DefinableFun L a_neg_fn := definableFun_lubOrZero hadd hC_neg
  have hP_pos_ne : A.Definable L
      {x : α → M | ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Ioi 0).Nonempty} :=
    definable_exists_fiber hT_pos
  have hP_pos_glb : A.Definable L
      {x : α → M | ∃ a : M, IsGLB ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Ioi 0) a} :=
    definable_exists_fiber (definable_isGLB_fiber hT_pos)
  have h_empty_fiber : ∀ {C : Set (α ⊕ Fin 1 → M)}, A.Definable L C →
      A.Definable L {x : α → M | ∀ y : M, Sum.elim x ![y] ∉ C} := fun hC ↦ by
    convert (definable_exists_fiber hC).compl using 1; ext x; simp
  have hP_ray_pos : A.Definable L
      {x : α → M | Set.Ioi (a_fn x) ⊆ {y : M | Sum.elim x ![y] ∈ R}} := by
    convert h_empty_fiber hC_pos using 1; ext x
    simp only [C_pos, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Set.subset_def, mem_Ioi,
      Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun h y ⟨hn, hy⟩ ↦ hn (h y hy),
      fun h y hy ↦ Classical.byContradiction fun hn ↦ h y ⟨hn, hy⟩⟩
  have hP_comp_pos : A.Definable L
      {x : α → M | ∃ b : M, IsGLB ({y : M | Sum.elim x ![y] ∈ R}ᶜ ∩ Set.Ioi (a_fn x)) b} :=
    definable_exists_fiber (definable_isGLB_fiber hC_pos)
  have hP_neg_ne : A.Definable L
      {x : α → M | ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Iio 0).Nonempty} :=
    definable_exists_fiber hT_neg
  have hP_neg_lub : A.Definable L
      {x : α → M | ∃ b : M, IsLUB ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Iio 0) b} :=
    definable_exists_fiber (definable_isLUB_fiber hT_neg)
  have hP_ray_neg : A.Definable L
      {x : α → M | Set.Iio (b_fn x) ⊆ {y : M | Sum.elim x ![y] ∈ R}} := by
    convert h_empty_fiber hC_neg using 1; ext x
    simp only [C_neg, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Set.subset_def, mem_Iio,
      Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun h y ⟨hn, hy⟩ ↦ hn (h y hy),
      fun h y hy ↦ Classical.byContradiction fun hn ↦ h y ⟨hn, hy⟩⟩
  have hP_comp_neg : A.Definable L
      {x : α → M | ∃ a : M, IsLUB ({y : M | Sum.elim x ![y] ∈ R}ᶜ ∩ Set.Iio (b_fn x)) a} :=
    definable_exists_fiber (definable_isLUB_fiber hC_neg)
  have hbranch_pos := Set.DefinableFun.ite (hmem_R ha_fn) ha_fn <|
    Set.DefinableFun.ite hP_ray_pos (definableFun_add_of_definableFun hadd ha_fn he_fun) <|
      Set.DefinableFun.ite hP_comp_pos
        (definableFun_half_of_definableFun hadd hdiv2
          (definableFun_add_of_definableFun hadd ha_fn hb_pos_fn)) h0_α
  have hbranch_neg := Set.DefinableFun.ite (hmem_R hb_fn) hb_fn <|
    Set.DefinableFun.ite hP_ray_neg (definableFun_sub_of_definableFun hadd hb_fn he_fun) <|
      Set.DefinableFun.ite hP_comp_neg
        (definableFun_half_of_definableFun hadd hdiv2
          (definableFun_add_of_definableFun hadd ha_neg_fn hb_fn)) h0_α
  have hfull := Set.DefinableFun.ite (hmem_R h0_α) h0_α <|
    Set.DefinableFun.ite hP_pos_ne (Set.DefinableFun.ite hP_pos_glb hbranch_pos h0_α) <|
      Set.DefinableFun.ite hP_neg_ne (Set.DefinableFun.ite hP_neg_lub hbranch_neg h0_α) h0_α
  convert hfull using 1; ext x; rw [midpointEndpointSelector_def]
  have hT_pos_set : {y : M | Sum.elim x ![y] ∈ T_pos} =
      {y : M | Sum.elim x ![y] ∈ R} ∩ Set.Ioi 0 := rfl
  have hT_neg_set : {y : M | Sum.elim x ![y] ∈ T_neg} =
      {y : M | Sum.elim x ![y] ∈ R} ∩ Set.Iio 0 := rfl
  by_cases h0 : Sum.elim x ![0] ∈ R
  · simp [h0]
  · simp only [mem_ofPred_eq, h0, ite_false]
    by_cases hpos_ne : ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Ioi 0).Nonempty
    · simp only [hpos_ne, ite_true]
      by_cases hpos : ∃ a : M, IsGLB ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Ioi 0) a
      · rw [dite_eq_left_of_eq_true (eq_true hpos)]; simp only [hpos, ite_true]
        have ha_eq : a_fn x = hpos.choose := by
          dsimp only [a_fn, glbOrZero]; rw [hT_pos_set, dite_eq_left_of_eq_true (eq_true hpos)]
        have hC_pos_set : {y : M | Sum.elim x ![y] ∈ C_pos} =
            {y : M | Sum.elim x ![y] ∈ R}ᶜ ∩ Set.Ioi hpos.choose := by ext y; simp [C_pos, ha_eq]
        rw [ha_eq]; split_ifs with ha_in hray hcomp
        · rfl
        · rfl
        · have hb_eq : b_pos_fn x = hcomp.choose := by
            dsimp only [b_pos_fn, glbOrZero]
            rw [hC_pos_set, dite_eq_left_of_eq_true (eq_true hcomp)]
          rw [hb_eq]
        · rfl
      · rw [dite_eq_right_of_eq_false (eq_false hpos)]; simp [hpos]
    · simp only [hpos_ne, ite_false]
      by_cases hneg_ne : ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Iio 0).Nonempty
      · simp only [hneg_ne, ite_true]
        by_cases hneg : ∃ b : M, IsLUB ({y : M | Sum.elim x ![y] ∈ R} ∩ Set.Iio 0) b
        · rw [dite_eq_left_of_eq_true (eq_true hneg)]; simp only [hneg, ite_true]
          have hb_eq : b_fn x = hneg.choose := by
            dsimp only [b_fn, lubOrZero]; rw [hT_neg_set, dite_eq_left_of_eq_true (eq_true hneg)]
          have hC_neg_set : {y : M | Sum.elim x ![y] ∈ C_neg} =
              {y : M | Sum.elim x ![y] ∈ R}ᶜ ∩ Set.Iio hneg.choose := by ext y; simp [C_neg, hb_eq]
          rw [hb_eq]; split_ifs with hb_in hray hcomp
          · rfl
          · rfl
          · have ha_eq : a_neg_fn x = hcomp.choose := by
              dsimp only [a_neg_fn, lubOrZero]
              rw [hC_neg_set, dite_eq_left_of_eq_true (eq_true hcomp)]
            rw [ha_eq]
          · rfl
        · rw [dite_eq_right_of_eq_false (eq_false hneg)]; simp [hneg]
      · simp [hneg_ne]

/-- **Unary Definable Skolem Choice**: for any parameter set `A ⊆ M` admitting `e ∈ L.dcl M A` with
`0 < e` and any `A`-definable relation `R : Set (α ⊕ Fin 1 → M)`, there exists an `A`-definable
function `s : (α → M) → M` selecting a witness `Sum.elim x ![s x] ∈ R` whenever the fiber over `x`
is nonempty. -/
theorem exists_definableFun_skolem {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [AddCommGroup M] [IsOrderedAddMonoid M] [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    [L.IsOMinimal M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    {A : Set M} (he_ex : ∃ e ∈ L.dcl M A, 0 < e) {α : Type*}
    {R : Set (α ⊕ Fin 1 → M)} (hR : A.Definable L R) :
    ∃ s : (α → M) → M, A.DefinableFun L s ∧
      ∀ x : α → M, (∃ y : M, Sum.elim x ![y] ∈ R) → Sum.elim x ![s x] ∈ R := by
  obtain ⟨e, he_dcl, he_pos⟩ := he_ex
  refine ⟨fun x ↦ midpointEndpointSelector hdiv2 e {y : M | Sum.elim x ![y] ∈ R},
    definableFun_midpointEndpointSelector hadd hdiv2 he_dcl hR, fun x ⟨y, hy⟩ ↦ ?_⟩
  have hfib_def : (Set.univ : Set M).Definable₁ L {z : M | Sum.elim x ![z] ∈ R} := by
    rw [Set.Definable₁]
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp (hR.mono (subset_univ A))
    let f : ↥(Set.univ : Set M) ⊕ (α ⊕ Fin 1) → ↥(Set.univ : Set M) ⊕ Fin 1 :=
      Sum.elim Sum.inl (Sum.elim (fun i ↦ Sum.inl ⟨x i, trivial⟩) Sum.inr)
    refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel f, Set.ext fun v ↦ ?_⟩
    have hv := (congr_arg (Sum.elim x ![v 0] ∈ ·) hφ).to_iff
    simp only [mem_ofPred_eq, Formula.realize_relabel] at hv ⊢
    exact hv.trans (Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ match p with
      | .inl _ => rfl | .inr (.inl _) => rfl
      | .inr (.inr j) => by rw [Subsingleton.elim j 0]; rfl)))
  exact midpointEndpointSelector_mem hdiv2 he_pos hfib_def ⟨y, hy⟩

/-- **Definable Skolem Functions**: for any parameter set `A ⊆ M` admitting `e ∈ L.dcl M A` with
`0 < e`, any index type `α`, any `n : ℕ`, and any `A`-definable relation `R : Set (α ⊕ Fin n → M)`,
there exists an `A`-definable map `s : (α → M) → (Fin n → M)` such that `Sum.elim x (s x) ∈ R`
whenever `{y : Fin n → M | Sum.elim x y ∈ R}` is nonempty. -/
theorem exists_definableMap_skolem {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [AddCommGroup M] [IsOrderedAddMonoid M] [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]
    [L.IsOMinimal M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    {A : Set M} (he_ex : ∃ e ∈ L.dcl M A, 0 < e) {α : Type*} :
    ∀ (n : ℕ) {R : Set (α ⊕ Fin n → M)}, A.Definable L R →
      ∃ s : (α → M) → (Fin n → M), A.DefinableMap L s ∧
        ∀ x : α → M, (∃ y : Fin n → M, Sum.elim x y ∈ R) → Sum.elim x (s x) ∈ R
  | 0, _, _ =>
    ⟨fun _ ↦ finZeroElim, fun i ↦ Fin.elim0 i, fun _ ⟨y, hy⟩ ↦
      (funext fun i ↦ Fin.elim0 i : finZeroElim = y) ▸ hy⟩
  | n + 1, R, hR => by
    let idxSplit : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1 :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.lastCases (Sum.inr 0) (fun i ↦ Sum.inl (Sum.inr i)))
    have hSplit_elim : ∀ (x : α → M) (y : Fin n → M) (z : M),
        (Sum.elim (Sum.elim x y) ![z] ∘ idxSplit) = Sum.elim x (Fin.snoc y z) := fun x y z ↦ by
      ext p; rcases p with _ | j; · rfl
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [idxSplit]
    let R_split : Set ((α ⊕ Fin n) ⊕ Fin 1 → M) := (fun w ↦ w ∘ idxSplit) ⁻¹' R
    have hR_split : A.Definable L R_split := hR.preimage_comp idxSplit
    obtain ⟨s', hs'_def, hs'_mem⟩ :=
      exists_definableMap_skolem hadd hdiv2 he_ex n (definable_exists_fiber hR_split)
    have hs'_graph : A.Definable L {q : (α ⊕ Fin 1) ⊕ Fin n → M |
        ∀ i : Fin n, s' ((q ∘ Sum.inl) ∘ Sum.inl) i = q (.inr i)} := by
      have hcoord : ∀ i : Fin n, A.Definable L
          {q : (α ⊕ Fin 1) ⊕ Fin n → M | s' ((q ∘ Sum.inl) ∘ Sum.inl) i = q (.inr i)} := fun i ↦ by
        have hpre := (hs'_def i : A.Definable L (fun x ↦ s' x i).tupleGraph).preimage_comp
          (fun | (none : Option α) => (Sum.inr i : (α ⊕ Fin 1) ⊕ Fin n)
               | some a => Sum.inl (Sum.inl a))
        convert hpre using 1; ext q; simp only [Function.tupleGraph, mem_ofPred_eq, mem_preimage]
        exact Eq.to_iff (congr_arg₂ (· = ·) (congr_arg (fun x ↦ s' x i) (funext fun _ ↦ rfl)) rfl)
      convert Set.definable_iInter_of_finite hcoord using 1; ext q; simp
    have hR_swap : A.Definable L {q : (α ⊕ Fin 1) ⊕ Fin n → M |
        Sum.elim (Sum.elim ((q ∘ Sum.inl) ∘ Sum.inl) (q ∘ Sum.inr))
          ![q (.inl (.inr 0))] ∈ R_split} := by
      let k : (α ⊕ Fin n) ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin n :=
        Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (fun _ ↦ Sum.inl (Sum.inr 0))
      have hpre := hR_split.preimage_comp k
      convert hpre using 1; ext q; simp only [mem_ofPred_eq, mem_preimage]
      exact Eq.to_iff (congr_arg (· ∈ R_split) (funext fun p ↦ match p with
        | .inl (.inl _) => rfl | .inl (.inr _) => rfl
        | .inr j => by rw [Subsingleton.elim j 0]; rfl))
    let R_last : Set (α ⊕ Fin 1 → M) :=
      {p | Sum.elim (Sum.elim (p ∘ Sum.inl) (s' (p ∘ Sum.inl))) ![p (.inr 0)] ∈ R_split}
    have hR_last : A.Definable L R_last := by
      convert (hs'_graph.inter hR_swap).exists_of_finite using 1
      ext p; simp only [R_last, mem_ofPred_eq, mem_inter_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨fun hp ↦ ⟨s' (p ∘ Sum.inl), fun _ ↦ rfl, hp⟩,
        fun ⟨u, hu_eq, huR⟩ ↦ (funext hu_eq : s' (p ∘ Sum.inl) = u).symm ▸ huR⟩
    obtain ⟨s_last, hs_last_def, hs_last_mem⟩ :=
      exists_definableFun_skolem hadd hdiv2 he_ex hR_last
    refine ⟨fun x ↦ Fin.snoc (s' x) (s_last x), fun j ↦ ?_, fun x ⟨y, hy⟩ ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using hs_last_def
      · simpa using hs'_def i
    · obtain ⟨z₀, hz₀⟩ := hs'_mem x ⟨Fin.init y, y (Fin.last n), by
        change (Sum.elim (Sum.elim x (Fin.init y)) ![y (Fin.last n)] ∘ idxSplit) ∈ R
        rwa [hSplit_elim, Fin.snoc_init_self]⟩
      have hlast : Sum.elim (Sum.elim x (s' x)) ![s_last x] ∈ R_split := hs_last_mem x ⟨z₀, hz₀⟩
      change (Sum.elim (Sum.elim x (s' x)) ![s_last x] ∘ idxSplit) ∈ R at hlast
      rwa [hSplit_elim] at hlast

end SelectorAndSkolemTheorems

end SelectorDefinabilityAndSkolem

end DefinableChoice

end FirstOrder.Language
