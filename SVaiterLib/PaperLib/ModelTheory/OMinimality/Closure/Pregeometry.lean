/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/Closure/Pregeometry.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/Closure/Pregeometry.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import SVaiterLib.PaperLib.ModelTheory.Stability.DefinableClosure

import SVaiterLib.PaperLib.ModelTheory.OMinimality.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Collapse of Algebraic Closure and the Pillay–Steinhorn Pregeometry Theorem

Coincidence of model-theoretic algebraic and definable closure (`FirstOrder.Language.acl_eq_dcl`)
in linearly ordered structures, the Pillay–Steinhorn Steinitz exchange and finitary pregeometry
theorem (`FirstOrder.Language.hasSteinitzExchange_dcl`, `FirstOrder.Language.isPregeometry_dcl`),
and equicardinality of finite relative `dcl`-bases in densely ordered o-minimal structures.

## Main declarations

- `FirstOrder.Language.definable₁_singleton_of_finite_definable₁`,
  `FirstOrder.Language.mem_acl_iff_mem_dcl`, `FirstOrder.Language.acl_apply_eq_dcl_apply`,
  `FirstOrder.Language.acl_eq_dcl`.
- `FirstOrder.Language.exists_Ioo_subset_of_mem_closure_sdiff`.
- `FirstOrder.Language.hasSteinitzExchange_dcl`, `FirstOrder.Language.isPregeometry_dcl`,
  `FirstOrder.Language.ncard_eq_ncard_of_isBasisOver_dcl`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section OrderedDclPregeometry

section OrderedAclEqDcl

private lemma definable₁_least {L : Language} {M : Type*} [LinearOrder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] {A D : Set M} (hD : A.Definable₁ L D) :
    A.Definable₁ L {y ∈ D | ∀ z ∈ D, y ≤ z} := by
  have hle_0 : (∅ : Set M).Definable L {p : Fin 1 ⊕ Fin 1 → M | p (Sum.inl 0) ≤ p (Sum.inr 0)} :=
    Set.empty_definable_iff.mpr
      ⟨Term.le (α := Fin 1 ⊕ Fin 1) (n := 0) (Term.var (Sum.inl (Sum.inl 0)))
        (Term.var (Sum.inl (Sum.inr 0))), by ext p; simp [Formula.Realize]⟩
  have himp : A.Definable L
      {p : Fin 1 ⊕ Fin 1 → M | p (Sum.inr 0) ∈ D → p (Sum.inl 0) ≤ p (Sum.inr 0)} := by
    convert (hD.preimage_comp Sum.inr).compl.union (hle_0.mono (empty_subset A)) using 1
    ext p; simp [imp_iff_not_or]
  have hall : A.Definable₁ L {y : M | ∀ z ∈ D, y ≤ z} := by
    rw [Set.Definable₁]; convert himp.forall_of_finite using 1
    ext v; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ h (u 0), fun h z ↦ h (fun _ ↦ z)⟩
  exact hD.inter hall

private lemma definable₁_singleton_of_card_eq {L : Language} {M : Type*} [LinearOrder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A : Set M} :
    ∀ (n : ℕ) {D : Set M} (hD_fin : D.Finite), hD_fin.toFinset.card = n →
      A.Definable₁ L D → ∀ {b : M}, b ∈ D → A.Definable₁ L ({b} : Set M)
  | 0, _, hD_fin, hcard, _, b, hb =>
    False.elim (Finset.notMem_empty b (Finset.card_eq_zero.mp hcard ▸ hD_fin.mem_toFinset.mpr hb))
  | n + 1, D, hD_fin, hcard, hD_def, b, hb => by
    classical
    have hne : hD_fin.toFinset.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
    let m : M := hD_fin.toFinset.min' hne
    have hmD : m ∈ D := hD_fin.mem_toFinset.mp (Finset.min'_mem _ hne)
    have hm_le : ∀ z ∈ D, m ≤ z := fun z hz ↦ Finset.min'_le _ z (hD_fin.mem_toFinset.mpr hz)
    have hleast_eq : {y ∈ D | ∀ z ∈ D, y ≤ z} = {m} := Subset.antisymm
      (fun y ⟨hyD, hy⟩ ↦ mem_singleton_iff.mpr (le_antisymm (hy m hmD) (hm_le y hyD)))
      (singleton_subset_iff.mpr ⟨hmD, hm_le⟩)
    have hm_def : A.Definable₁ L ({m} : Set M) := hleast_eq ▸ definable₁_least hD_def
    by_cases hbm : b = m
    · exact hbm ▸ hm_def
    · have hD'_fin : (D \ {m}).Finite := hD_fin.sdiff
      have hD'_toFinset : hD'_fin.toFinset = hD_fin.toFinset.erase m := by ext x; simp [and_comm]
      have hcard' : hD'_fin.toFinset.card = n := by
        rw [hD'_toFinset, Finset.card_erase_of_mem (Finset.min'_mem _ hne), hcard]; rfl
      exact definable₁_singleton_of_card_eq n hD'_fin hcard' (hD_def.sdiff hm_def) ⟨hb, hbm⟩

/-- In a linearly ordered `L`-structure interpreting `≤` as its order, every element of a finite
unary `A`-definable set `D ⊆ M` is individually unary `A`-definable as a singleton. -/
theorem definable₁_singleton_of_finite_definable₁ {L : Language} {M : Type*} [LinearOrder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A D : Set M} (hD_fin : D.Finite)
    (hD_def : A.Definable₁ L D) {b : M} (hb : b ∈ D) : A.Definable₁ L ({b} : Set M) :=
  definable₁_singleton_of_card_eq hD_fin.toFinset.card hD_fin rfl hD_def hb

/-- In a linearly ordered `L`-structure interpreting `≤` as its order, membership in algebraic
closure coincides with membership in definable closure. -/
theorem mem_acl_iff_mem_dcl {L : Language} {M : Type*} [LinearOrder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {x : M} :
    x ∈ L.acl M A ↔ x ∈ L.dcl M A :=
  ⟨fun ⟨_, hD_def, hD_fin, hxD⟩ ↦ definable₁_singleton_of_finite_definable₁ hD_fin hD_def hxD,
   fun hx ↦ dcl_subset_acl A hx⟩

/-- In a linearly ordered `L`-structure interpreting `≤` as its order, `L.acl M A = L.dcl M A` for
every parameter set `A ⊆ M`. -/
theorem acl_apply_eq_dcl_apply (L : Language) (M : Type*) [LinearOrder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] (A : Set M) : L.acl M A = L.dcl M A :=
  Set.ext fun _ ↦ mem_acl_iff_mem_dcl

/-- In a linearly ordered `L`-structure interpreting `≤` as its order, the algebraic closure
operator coincides with the definable closure operator (`L.acl M = L.dcl M`). -/
@[simp, grind =]
theorem acl_eq_dcl (L : Language) (M : Type*) [LinearOrder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] : L.acl M = L.dcl M := by
  ext A x; exact mem_acl_iff_mem_dcl

end OrderedAclEqDcl

section SteinitzExchange

/-- Every boundary point `x₀ ∈ closure S \ S` of a finite union of points and open intervals `S`
in a densely ordered space admits a left or right open interval adjacent to `x₀` contained in
`S`. -/
theorem exists_Ioo_subset_of_mem_closure_sdiff {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [TopologicalSpace M] [OrderTopology M] {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) {x₀ : M} (hx₀ : x₀ ∈ closure S \ S) :
    (∃ u < x₀, Set.Ioo u x₀ ⊆ S) ∨ (∃ v > x₀, Set.Ioo x₀ v ⊆ S) := by
  rcases Set.isFiniteUnionOfPointsAndIntervals_iff.mp hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hcl : closure (P ∪ ⋃₀ ℐ) = P ∪ ⋃ I ∈ ℐ, closure I := by
    rw [closure_union, hP.isClosed.closure_eq, sUnion_eq_biUnion, hℐ.closure_biUnion]
  rcases (hcl ▸ hx₀.1 : x₀ ∈ P ∪ ⋃ I ∈ ℐ, closure I) with hx₀P | hx₀I
  · exact False.elim (hx₀.2 (Or.inl hx₀P))
  · obtain ⟨I, hImem, hx₀_clI⟩ := mem_iUnion₂.mp hx₀I
    have hx₀_notI : x₀ ∉ I := fun hxI ↦ hx₀.2 (Or.inr ⟨I, hImem, hxI⟩)
    have hI_sub : I ⊆ P ∪ ⋃₀ ℐ := (subset_sUnion_of_mem hImem).trans subset_union_right
    rcases Set.isOpenIntervalOrRay_iff.mp (hI I hImem) with
        rfl | rfl | ⟨d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl⟩
    · simp at hx₀_clI
    · exact False.elim (hx₀_notI (mem_univ x₀))
    · by_cases hne : (Set.Iio d).Nonempty
      · have hx₀_le : x₀ ≤ d := by rwa [closure_Iio' hne] at hx₀_clI
        obtain ⟨u, hu⟩ := hne
        exact (le_antisymm hx₀_le (le_of_not_gt hx₀_notI)) ▸
          Or.inl ⟨u, hu, Ioo_subset_Iio_self.trans hI_sub⟩
      · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx₀_clI; cases hx₀_clI
    · by_cases hne : (Set.Ioi c).Nonempty
      · have hc_le : c ≤ x₀ := by rwa [closure_Ioi' hne] at hx₀_clI
        obtain ⟨v, hv⟩ := hne
        exact (le_antisymm (le_of_not_gt hx₀_notI) hc_le) ▸
          Or.inr ⟨v, hv, Ioo_subset_Ioi_self.trans hI_sub⟩
      · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx₀_clI; cases hx₀_clI
    · by_cases hcd : c < d
      · have hx₀_Icc : x₀ ∈ Set.Icc c d := by rwa [closure_Ioo hcd.ne] at hx₀_clI
        rcases eq_or_lt_of_le hx₀_Icc.1 with rfl | hcx₀
        · exact Or.inr ⟨d, hcd, hI_sub⟩
        · rcases eq_or_lt_of_le hx₀_Icc.2 with rfl | hx₀d
          · exact Or.inl ⟨c, hcx₀, hI_sub⟩
          · exact False.elim (hx₀_notI ⟨hcx₀, hx₀d⟩)
      · rw [Set.Ioo_eq_empty hcd, closure_empty] at hx₀_clI; cases hx₀_clI

private lemma definable_eq_coords {L : Language} {M : Type*} [L.Structure M]
    (A : Set M) {α : Type*} (i j : α) :
    A.Definable L {w : α → M | w i = w j} :=
  (Set.empty_definable_iff.mpr
    ⟨(Term.var i).equal (Term.var j), by ext w; simp⟩).mono (empty_subset A)

private lemma definable_pair_mem {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {R : Set (Fin 2 → M)} (hR : A.Definable L R) {α : Type*} (i j : α) :
    A.Definable L {w : α → M | ![w i, w j] ∈ R} := by
  convert hR.preimage_comp ![i, j] using 1
  ext w; simp only [mem_ofPred_eq, mem_preimage]
  exact Eq.to_iff (congr_arg (· ∈ R) (funext fun k ↦ by fin_cases k <;> rfl))

private lemma definable_union_singleton_iff_binary {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {a : M} {D : Set M} :
    (A ∪ {a}).Definable₁ L D ↔
      ∃ R : Set (Fin 2 → M), A.Definable L R ∧ D = {y : M | ![a, y] ∈ R} := by
  constructor
  · intro hD
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hD
    classical
    let g : ↥(A ∪ {a}) ⊕ Fin 1 → ↥A ⊕ Fin 2 := fun p ↦ match p with
      | .inl z => if hz : z.1 ∈ A then .inl ⟨z.1, hz⟩ else .inr 0
      | .inr _ => .inr 1
    let R : Set (Fin 2 → M) := {w | (φ.relabel g).Realize (Sum.elim (Subtype.val : A → M) w)}
    refine ⟨R, Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel g, rfl⟩, Set.ext fun y ↦ ?_⟩
    have hy := (congr_arg (![y] ∈ ·) hφ).to_iff
    simp only [mem_ofPred_eq, Matrix.cons_val_zero] at hy
    refine hy.trans ?_
    simp only [R, mem_ofPred_eq, Formula.realize_relabel]
    refine Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ ?_))
    rcases p with z | i
    · simp only [Function.comp_apply, g]
      split_ifs with hz; · rfl
      exact mem_singleton_iff.mp (z.2.resolve_left hz)
    · rw [Subsingleton.elim i 0]; rfl
  · rintro ⟨R, hR, rfl⟩
    rw [Set.Definable₁]
    have hmap : (A ∪ {a}).DefinableMap L (fun v : Fin 1 → M ↦ ![a, v 0]) := fun i ↦ by
      fin_cases i
      exacts [L.definableFun_const (Fin 1) (Or.inr (mem_singleton a)), Set.DefinableFun.proj L]
    exact (hR.mono subset_union_left).preimage_map hmap

private lemma definable₁_ray_const {L : Language} {M : Type*} [LinearOrder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A : Set M}
    {U₀ : Set M} (hU₀ : A.Definable₁ L U₀) {R : Set (Fin 2 → M)} (hR : A.Definable L R)
    (x₀ : M) (side : Bool) :
    (A ∪ {x₀}).Definable₁ L
      {y : M | ∃ c : M, (if side then x₀ < c else c < x₀) ∧
        (if side then Set.Ioo x₀ c else Set.Ioo c x₀) ⊆ U₀ ∧
        ∀ z ∈ (if side then Set.Ioo x₀ c else Set.Ioo c x₀), ![z, y] ∈ R} := by
  let A' : Set M := A ∪ {x₀}
  let y_i : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := .inl (.inl 0)
  let c_i : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := .inl (.inr 0)
  let z_i : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 := .inr 0
  have hx₀_3 : A'.DefinableFun L (fun _ : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → M ↦ x₀) :=
    L.definableFun_const _ (Or.inr (mem_singleton x₀))
  have hx₀_2 : A'.DefinableFun L (fun _ : Fin 1 ⊕ Fin 1 → M ↦ x₀) :=
    L.definableFun_const _ (Or.inr (mem_singleton x₀))
  have hz_U₀ : A'.Definable L {w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → M | w z_i ∈ U₀} := by
    simpa [Set.Definable₁] using (hU₀.mono subset_union_left).preimage_comp (fun _ : Fin 1 ↦ z_i)
  have hz_R : A'.Definable L {w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → M | ![w z_i, w y_i] ∈ R} :=
    definable_pair_mem (hR.mono subset_union_left) z_i y_i
  cases side
  · have hz_in := (definable_lt_coords A' c_i z_i).inter
      ((Set.DefinableFun.proj L (i := z_i)).definable_lt hx₀_3)
    have himp : A'.Definable L {w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → M |
        (w c_i < w z_i ∧ w z_i < x₀) → (w z_i ∈ U₀ ∧ ![w z_i, w y_i] ∈ R)} := by
      convert hz_in.compl.union (hz_U₀.inter hz_R) using 1; ext w; simp [imp_iff_not_or]
    have hall : A'.Definable L {p : Fin 1 ⊕ Fin 1 → M |
        Set.Ioo (p (.inr 0)) x₀ ⊆ U₀ ∧ ∀ z ∈ Set.Ioo (p (.inr 0)) x₀, ![z, p (.inl 0)] ∈ R} := by
      convert himp.forall_of_finite using 1
      ext p; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, y_i, c_i, z_i]
      exact ⟨fun ⟨hsub, hval⟩ q hq ↦ ⟨hsub hq, hval (q 0) hq⟩,
        fun h ↦ ⟨fun z hz ↦ (h ![z] hz).1, fun z hz ↦ (h ![z] hz).2⟩⟩
    have hc_lt := (Set.DefinableFun.proj L (i := (Sum.inr 0 : Fin 1 ⊕ Fin 1))).definable_lt hx₀_2
    rw [Set.Definable₁]; convert (hc_lt.inter hall).exists_of_finite using 1
    ext q; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
      ite_false]
    exact ⟨fun ⟨u, hu, hsub, hval⟩ ↦ ⟨![u], hu, hsub, hval⟩,
      fun ⟨w, hw, hsub, hval⟩ ↦ ⟨w 0, hw, hsub, hval⟩⟩
  · have hz_in := (hx₀_3.definable_lt (Set.DefinableFun.proj L (i := z_i))).inter
      (definable_lt_coords A' z_i c_i)
    have himp : A'.Definable L {w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → M |
        (x₀ < w z_i ∧ w z_i < w c_i) → (w z_i ∈ U₀ ∧ ![w z_i, w y_i] ∈ R)} := by
      convert hz_in.compl.union (hz_U₀.inter hz_R) using 1; ext w; simp [imp_iff_not_or]
    have hall : A'.Definable L {p : Fin 1 ⊕ Fin 1 → M |
        Set.Ioo x₀ (p (.inr 0)) ⊆ U₀ ∧ ∀ z ∈ Set.Ioo x₀ (p (.inr 0)), ![z, p (.inl 0)] ∈ R} := by
      convert himp.forall_of_finite using 1
      ext p; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, y_i, c_i, z_i]
      exact ⟨fun ⟨hsub, hval⟩ q hq ↦ ⟨hsub hq, hval (q 0) hq⟩,
        fun h ↦ ⟨fun z hz ↦ (h ![z] hz).1, fun z hz ↦ (h ![z] hz).2⟩⟩
    have hc_gt := hx₀_2.definable_lt (Set.DefinableFun.proj L (i := (Sum.inr 0 : Fin 1 ⊕ Fin 1)))
    rw [Set.Definable₁]; convert (hc_gt.inter hall).exists_of_finite using 1
    ext q; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr, ite_true]
    exact ⟨fun ⟨v, hv, hsub, hval⟩ ↦ ⟨![v], hv, hsub, hval⟩,
      fun ⟨w, hw, hsub, hval⟩ ↦ ⟨w 0, hw, hsub, hval⟩⟩

private lemma definable₁_unique_fiber {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {R : Set (Fin 2 → M)} (hR : A.Definable L R) :
    A.Definable₁ L
      {x : M | (∃ y : M, ![x, y] ∈ R) ∧ ∀ y₁ y₂ : M, ![x, y₁] ∈ R → ![x, y₂] ∈ R → y₁ = y₂} := by
  have hex : A.Definable₁ L {x : M | ∃ y : M, ![x, y] ∈ R} := by
    rw [Set.Definable₁]
    convert (definable_pair_mem hR (α := Fin 1 ⊕ Fin 1) (Sum.inl 0) (Sum.inr 0)).exists_of_finite
      using 1
    ext v; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨![y], hy⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
  have huniq : A.Definable₁ L {x : M | ∀ y₁ y₂ : M, ![x, y₁] ∈ R → ![x, y₂] ∈ R → y₁ = y₂} := by
    rw [Set.Definable₁]
    have h1 := definable_pair_mem hR (α := Fin 1 ⊕ Fin 2) (Sum.inl 0) (Sum.inr 0)
    have h2 := definable_pair_mem hR (α := Fin 1 ⊕ Fin 2) (Sum.inl 0) (Sum.inr 1)
    have heq := definable_eq_coords (L := L) A (α := Fin 1 ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1)
    convert ((h1.inter h2).compl.union heq).forall_of_finite using 1
    ext v; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Sum.elim_inl,
      Sum.elim_inr]
    refine ⟨fun h u ↦ ?_, fun h y₁ y₂ hy₁ hy₂ ↦ (h ![y₁, y₂]).resolve_left (not_not.mpr ⟨hy₁, hy₂⟩)⟩
    by_cases hu : ![v 0, u 0] ∈ R ∧ ![v 0, u 1] ∈ R
    · exact Or.inr (h (u 0) (u 1) hu.1 hu.2)
    · exact Or.inl hu
  exact hex.inter huniq

private lemma definable₁_local_const {L : Language} {M : Type*} [LinearOrder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A U₀ : Set M}
    (hU₀_def : A.Definable₁ L U₀) {R : Set (Fin 2 → M)} (hR : A.Definable L R) :
    A.Definable₁ L {x ∈ U₀ | ∃ u v : M, u < x ∧ x < v ∧ Set.Ioo u v ⊆ U₀ ∧
      ∀ z ∈ Set.Ioo u v, ∀ y : M, ![x, y] ∈ R → ![z, y] ∈ R} := by
  let x_idx : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inl 0)
  let u_idx : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inr 0)
  let v_idx : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inr 1)
  let z_idx : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inr 0
  let y_idx : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inr 1
  have hz_in := (definable_lt_coords (L := L) A u_idx z_idx).inter
    (definable_lt_coords (L := L) A z_idx v_idx)
  have hz_U₀ : A.Definable L {w : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 → M | w z_idx ∈ U₀} := by
    simpa [Set.Definable₁] using hU₀_def.preimage_comp (fun _ : Fin 1 ↦ z_idx)
  have himpR : A.Definable L {w : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 → M |
      ![w x_idx, w y_idx] ∈ R → ![w z_idx, w y_idx] ∈ R} := by
    convert (definable_pair_mem hR x_idx y_idx).compl.union
      (definable_pair_mem hR z_idx y_idx) using 1
    ext w; simp [imp_iff_not_or]
  have hall_inner : A.Definable L {w : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 → M |
      (w u_idx < w z_idx ∧ w z_idx < w v_idx) →
        w z_idx ∈ U₀ ∧ (![w x_idx, w y_idx] ∈ R → ![w z_idx, w y_idx] ∈ R)} := by
    convert hz_in.compl.union (hz_U₀.inter himpR) using 1; ext w; simp [imp_iff_not_or]
  have hall_zy : A.Definable L {p : Fin 1 ⊕ Fin 2 → M |
      Set.Ioo (p (Sum.inr 0)) (p (Sum.inr 1)) ⊆ U₀ ∧
        ∀ z ∈ Set.Ioo (p (Sum.inr 0)) (p (Sum.inr 1)),
          ∀ y : M, ![p (Sum.inl 0), y] ∈ R → ![z, y] ∈ R} := by
    convert hall_inner.forall_of_finite using 1
    ext p; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, x_idx, u_idx, v_idx, z_idx, y_idx]
    exact ⟨fun ⟨hsub, hval⟩ q hq ↦ ⟨hsub hq, hval (q 0) hq (q 1)⟩,
      fun h ↦ ⟨fun z hz ↦ (h ![z, p (Sum.inl 0)] hz).1, fun z hz y ↦ (h ![z, y] hz).2⟩⟩
  have hlt_uxv := (definable_lt_coords (L := L) A (Sum.inr (0 : Fin 2)) (Sum.inl (0 : Fin 1))).inter
    (definable_lt_coords (L := L) A (Sum.inl (0 : Fin 1)) (Sum.inr (1 : Fin 2)))
  have hex_uv : A.Definable₁ L {x : M | ∃ u v : M, u < x ∧ x < v ∧ Set.Ioo u v ⊆ U₀ ∧
      ∀ z ∈ Set.Ioo u v, ∀ y : M, ![x, y] ∈ R → ![z, y] ∈ R} := by
    rw [Set.Definable₁]; convert (hlt_uxv.inter hall_zy).exists_of_finite using 1
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨u, v, hux, hxv, hsub, hval⟩ ↦ ⟨![u, v], ⟨hux, hxv⟩, hsub, hval⟩,
      fun ⟨q, ⟨hq0, hq1⟩, hsub, hval⟩ ↦ ⟨q 0, q 1, hq0, hq1, hsub, hval⟩⟩
  exact hU₀_def.inter hex_uv

/-- **Pillay–Steinhorn Steinitz Exchange**: in a densely ordered o-minimal `L`-structure
interpreting `≤` as its order, model-theoretic definable closure `L.dcl M` satisfies the Steinitz
exchange property. -/
theorem hasSteinitzExchange_dcl {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] :
    (L.dcl M).HasSteinitzExchange := by
  let _ : TopologicalSpace M := Preorder.topology M
  have _ : OrderTopology M := ⟨rfl⟩
  rw [ClosureOperator.hasSteinitzExchange_iff]
  rintro A b a ⟨hb_mem, hb_not⟩
  obtain ⟨R, hR, hb_eq⟩ := definable_union_singleton_iff_binary.mp hb_mem
  have hab_R : ∀ y : M, ![a, y] ∈ R ↔ y = b := fun y ↦ by
    simpa only [mem_singleton_iff, mem_ofPred_eq] using (congr_arg (y ∈ ·) hb_eq).to_iff.symm
  let U₀ : Set M :=
    {x : M | (∃ y : M, ![x, y] ∈ R) ∧ ∀ y₁ y₂ : M, ![x, y₁] ∈ R → ![x, y₂] ∈ R → y₁ = y₂}
  have hU₀_def : A.Definable₁ L U₀ := definable₁_unique_fiber hR
  have ha_U₀ : a ∈ U₀ := ⟨⟨b, (hab_R b).mpr rfl⟩,
    fun y₁ y₂ hy₁ hy₂ ↦ ((hab_R y₁).mp hy₁).trans ((hab_R y₂).mp hy₂).symm⟩
  let F : Set M := {x ∈ U₀ | ![x, b] ∈ R}
  have hF_def : (A ∪ {b}).Definable₁ L F := by
    have hRb : (A ∪ {b}).Definable₁ L {x : M | ![x, b] ∈ R} := by
      rw [Set.Definable₁]
      have hmap : (A ∪ {b}).DefinableMap L (fun v : Fin 1 → M ↦ ![v 0, b]) := fun i ↦ by
        fin_cases i
        exacts [Set.DefinableFun.proj L, L.definableFun_const (Fin 1) (Or.inr (mem_singleton b))]
      exact (hR.mono subset_union_left).preimage_map hmap
    exact (hU₀_def.mono subset_union_left).inter hRb
  have ha_F : a ∈ F := ⟨ha_U₀, (hab_R b).mpr rfl⟩
  let Cf : Set M := {x ∈ U₀ | ∃ u v : M, u < x ∧ x < v ∧ Set.Ioo u v ⊆ U₀ ∧
    ∀ z ∈ Set.Ioo u v, ∀ y : M, ![x, y] ∈ R → ![z, y] ∈ R}
  have hCf_def : A.Definable₁ L Cf := definable₁_local_const hU₀_def hR
  have hCf_open_fiber : ∀ {y₀ : M}, IsOpen {x ∈ Cf | ![x, y₀] ∈ R} := fun {y₀} ↦ by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨⟨hxU₀, u, v, hux, hxv, huv_sub, huv_val⟩, hxy₀⟩
    refine Filter.mem_of_superset (Ioo_mem_nhds hux hxv) fun z hz ↦ ⟨⟨huv_sub hz, u, v, hz.1, hz.2,
      huv_sub, fun w hw y hzy ↦ ?_⟩, huv_val z hz y₀ hxy₀⟩
    obtain ⟨y_x, hy_x⟩ := hxU₀.1
    exact ((huv_sub hz).2 y y_x hzy (huv_val z hz y_x hy_x)) ▸ huv_val w hw y_x hy_x
  by_cases ha_Cf : a ∈ Cf
  · exfalso
    let Fb : Set M := Cf ∩ F
    have hFb_eq : Fb = {x ∈ Cf | ![x, b] ∈ R} := Set.ext fun x ↦
      ⟨fun ⟨hxCf, hxF⟩ ↦ ⟨hxCf, hxF.2⟩, fun ⟨hxCf, hxb⟩ ↦ ⟨hxCf, hxCf.1, hxb⟩⟩
    have hFb_def : (A ∪ {b}).Definable₁ L Fb := (hCf_def.mono subset_union_left).inter hF_def
    have hFb_open : IsOpen Fb := hFb_eq ▸ hCf_open_fiber
    have hCf_sdiff_open : IsOpen (Cf \ Fb) := by
      rw [isOpen_iff_mem_nhds]; rintro x ⟨hxCf, hx_not⟩
      obtain ⟨y₀, hy₀⟩ := hxCf.1.1
      have hy₀_ne : y₀ ≠ b := fun h_eq ↦ hx_not ⟨hxCf, hxCf.1, h_eq ▸ hy₀⟩
      exact Filter.mem_of_superset (hCf_open_fiber.mem_nhds ⟨hxCf, hy₀⟩) fun z ⟨hzCf, hzy₀⟩ ↦
        ⟨hzCf, fun ⟨_, _, hzb⟩ ↦ hy₀_ne (hzCf.1.2 y₀ b hzy₀ hzb)⟩
    by_cases hcl : (closure Fb \ Fb).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hcl
      have hx₀_not_Cf : x₀ ∉ Cf := fun hx₀_Cf ↦ by
        obtain ⟨_, hx'_sdiff, hx'_Fb⟩ :=
          mem_closure_iff.mp hx₀.1 (Cf \ Fb) hCf_sdiff_open ⟨hx₀_Cf, hx₀.2⟩
        exact hx'_sdiff.2 hx'_Fb
      have hx₀_dcl : x₀ ∈ L.dcl M A := mem_acl_iff_mem_dcl.mp
        ⟨closure Cf \ Cf, (definable₁_closure hCf_def).sdiff hCf_def,
          hCf_def.finite_closure_sdiff, closure_mono inter_subset_left hx₀.1, hx₀_not_Cf⟩
      have hb_from_x₀ : b ∈ L.dcl M (A ∪ {x₀}) := by
        rcases exists_Ioo_subset_of_mem_closure_sdiff hFb_def.isFiniteUnionOfPointsAndIntervals hx₀
          with ⟨u, hux₀, hu_sub⟩ | ⟨v, hvx₀, hv_sub⟩
        · have hS_eq : {y : M | ∃ u < x₀, Set.Ioo u x₀ ⊆ U₀ ∧ ∀ z ∈ Set.Ioo u x₀, ![z, y] ∈ R} =
              {b} := Subset.antisymm
            (fun y ⟨u', hu'x₀, _, hy_all⟩ ↦ by
              obtain ⟨z, hzu, hzx₀⟩ := exists_between (max_lt hux₀ hu'x₀)
              have hzb : z ∈ Fb := hu_sub ⟨(le_max_left _ _).trans_lt hzu, hzx₀⟩
              exact mem_singleton_iff.mpr
                (hzb.2.1.2 y b (hy_all z ⟨(le_max_right _ _).trans_lt hzu, hzx₀⟩) hzb.2.2))
            (singleton_subset_iff.mpr
              ⟨u, hux₀, fun z hz ↦ (hu_sub hz).2.1, fun z hz ↦ (hu_sub hz).2.2⟩)
          rw [mem_dcl_iff, ← hS_eq]; simpa using definable₁_ray_const hU₀_def hR x₀ false
        · have hS_eq : {y : M | ∃ v > x₀, Set.Ioo x₀ v ⊆ U₀ ∧ ∀ z ∈ Set.Ioo x₀ v, ![z, y] ∈ R} =
              {b} := Subset.antisymm
            (fun y ⟨v', hv'x₀, _, hy_all⟩ ↦ by
              obtain ⟨z, hzx₀, hzv⟩ := exists_between (lt_min hvx₀ hv'x₀)
              have hzb : z ∈ Fb := hv_sub ⟨hzx₀, hzv.trans_le (min_le_left _ _)⟩
              exact mem_singleton_iff.mpr
                (hzb.2.1.2 y b (hy_all z ⟨hzx₀, hzv.trans_le (min_le_right _ _)⟩) hzb.2.2))
            (singleton_subset_iff.mpr
              ⟨v, hvx₀, fun z hz ↦ (hv_sub hz).2.1, fun z hz ↦ (hv_sub hz).2.2⟩)
          rw [mem_dcl_iff, ← hS_eq]; simpa using definable₁_ray_const hU₀_def hR x₀ true
      exact hb_not (((L.dcl M).idempotent A).subset ((L.dcl M).monotone
        (union_subset ((L.dcl M).le_closure A) (singleton_subset_iff.mpr hx₀_dcl)) hb_from_x₀))
    · have hFb_closed : IsClosed Fb :=
        isClosed_of_closure_subset (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hcl))
      have hFb_univ : Fb = Set.univ := by
        by_contra hne_univ
        exact not_exists_definable₁_open_partition_univ (L := L) (M := M)
          ⟨Fb, Fbᶜ, hFb_def.mono (subset_univ _), (hFb_def.mono (subset_univ _)).compl,
            hFb_open, hFb_closed.isOpen_compl, ⟨a, ha_Cf, ha_F⟩, nonempty_compl.mpr hne_univ,
            disjoint_compl_right, (union_compl_self Fb).symm⟩
      have hall_R : {y : M | ∀ x : M, ![x, y] ∈ R} = {b} := Subset.antisymm
        (fun y hy ↦ mem_singleton_iff.mpr ((hab_R y).mp (hy a)))
        (singleton_subset_iff.mpr fun x ↦ ((hFb_univ.symm ▸ mem_univ x : x ∈ Fb)).2.2)
      have hall_def : A.Definable₁ L {y : M | ∀ x : M, ![x, y] ∈ R} := by
        rw [Set.Definable₁]
        have hp := definable_pair_mem hR (α := Fin 1 ⊕ Fin 1) (Sum.inr 0) (Sum.inl 0)
        convert hp.forall_of_finite using 1
        ext v; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
        exact ⟨fun h u ↦ h (u 0), fun h x ↦ h ![x]⟩
      exact hb_not (by rw [mem_dcl_iff, ← hall_R]; exact hall_def)
  · let Ends : Set M := {x : M | ∀ z : M, x ≤ z} ∪ {x : M | ∀ z : M, z ≤ x}
    have hEnds_fin : Ends.Finite :=
      (show ({x : M | ∀ z : M, x ≤ z} : Set M).Subsingleton from
        fun _ hx _ hy ↦ le_antisymm (hx _) (hy _)).finite.union
      (show ({x : M | ∀ z : M, z ≤ x} : Set M).Subsingleton from
        fun _ hx _ hy ↦ le_antisymm (hy _) (hx _)).finite
    have hF_sdiff_Cf_sub : F \ Cf ⊆ (F \ interior F) ∪ Ends := by
      rintro x ⟨hxF, hx_not_Cf⟩
      by_cases hx_int : x ∈ interior F
      · right; by_contra hx_not_end
        simp only [Ends, mem_union, mem_ofPred_eq, not_or, not_forall, not_le] at hx_not_end
        obtain ⟨⟨l, hlx⟩, ⟨r, hxr⟩⟩ := hx_not_end
        obtain ⟨u, v, ⟨hux, hxv⟩, huv_sub⟩ :=
          (mem_nhds_iff_exists_Ioo_subset' ⟨l, hlx⟩ ⟨r, hxr⟩).mp (isOpen_interior.mem_nhds hx_int)
        have huv_F : Set.Ioo u v ⊆ F := huv_sub.trans interior_subset
        exact hx_not_Cf ⟨hxF.1, u, v, hux, hxv, fun z hz ↦ (huv_F hz).1, fun z hz y hxy ↦
          (hxF.1.2 y b hxy hxF.2) ▸ (huv_F hz).2⟩
      · exact Or.inl ⟨hxF, hx_int⟩
    exact mem_acl_iff_mem_dcl.mp ⟨F \ Cf, hF_def.sdiff (hCf_def.mono subset_union_left),
      (hF_def.finite_sdiff_interior.union hEnds_fin).subset hF_sdiff_Cf_sub, ha_F, ha_Cf⟩

/-- **Pillay–Steinhorn Pregeometry Theorem**: in a densely ordered o-minimal `L`-structure
interpreting `≤` as its order, model-theoretic definable closure `L.dcl M` is a finitary
pregeometry on `M`. -/
theorem isPregeometry_dcl {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] :
    (L.dcl M).IsPregeometry :=
  ⟨isFinitary_dcl, hasSteinitzExchange_dcl⟩

/-- **Equicardinality of Finite `dcl`-Bases**: in a densely ordered o-minimal `L`-structure
interpreting `≤` as its order, any two finite `L.dcl M`-bases `I₁, I₂` of `X` over `A` have equal
cardinality (`I₁.ncard = I₂.ncard`). -/
theorem ncard_eq_ncard_of_isBasisOver_dcl {L : Language} {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    {A X I₁ I₂ : Set M} (h₁_fin : I₁.Finite) (h₂_fin : I₂.Finite)
    (h₁ : (L.dcl M).IsBasisOver A X I₁) (h₂ : (L.dcl M).IsBasisOver A X I₂) :
    I₁.ncard = I₂.ncard :=
  hasSteinitzExchange_dcl.ncard_eq_ncard_of_isBasisOver h₁_fin h₂_fin h₁ h₂

end SteinitzExchange

end OrderedDclPregeometry

end FirstOrder.Language
