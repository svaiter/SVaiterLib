/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/Basic.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/Basic.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import Mathlib.Data.Set.Card

import Mathlib.Topology.Instances.Rat

/-!
# Topological Boundary Finiteness, Uniform Finiteness, and Strong O-Minimality

Topological boundary finiteness, language variance, first-order compactness, uniform finiteness,
and strong o-minimality over linear orders.

## Main declarations

- `Set.IsOpenIntervalOrRay.ordConnected`, `Set.DefinableFun.definable_le`,
  `Set.DefinableFun.definable_lt`, `FirstOrder.Language.definable_lt_coords`,
  `FirstOrder.Language.definable₁_Icc_of_mem`.
- `Set.IsFiniteUnionOfPointsAndIntervals.finite_sdiff_interior`, `finite_closure_sdiff`,
  `finite_frontier`, `finite_isolatedPoints`; `FirstOrder.Language.definable₁_interior`,
  `definable₁_closure`, `definable₁_frontier`, `LHom.isOMinimal_of_isExpansionOn`,
  `isOMinimal_withConstants_iff`, `Equiv.isOMinimal_iff_of_orderIso`, `Equiv.isOMinimal_iff`.
- `Set.HasIntervalComplexityLe`, `FirstOrder.Language.Formula.HasUniformIntervalComplexityIn`,
  `Formula.HasUniformFiniteFibersIn`, `Formula.HasUniformIsolatedFibersIn`, `HasUniformFiniteness`,
  `Theory.IsStronglyOMinimal`, `IsStronglyOMinimal`, `intervalComplexityLeFormula`,
  `isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn`.
-/

@[expose] public section

namespace Set

section BoundaryAndComplexity
private lemma encard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) (c : ℕ)
    (hf : ∀ i ∈ s, (f i).encard ≤ c) : (⋃ i ∈ s, f i).encard ≤ (s.card * c : ℕ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem has]
    refine (encard_union_le _ _).trans ((add_le_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans ?_)
    exact_mod_cast le_of_eq (by ring : c + s.card * c = (s.card + 1) * c)

/-- Every open interval or ray in a linear order is order-connected. -/
theorem IsOpenIntervalOrRay.ordConnected {M : Type*} [LinearOrder M] {I : Set M}
    (hI : I.IsOpenIntervalOrRay) : I.OrdConnected := by
  rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [ordConnected_empty, ordConnected_univ, ordConnected_Iio, ordConnected_Ioi,
    ordConnected_Ioo]
section OrderTopology
variable {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
/-- Every open interval or ray in a linear order is open in the order topology. -/
theorem IsOpenIntervalOrRay.isOpen {I : Set M} (hI : I.IsOpenIntervalOrRay) : IsOpen I := by
  rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]

/-- Characterization of `interior S` in the order topology via open intervals and rays. -/
theorem mem_interior_iff_exists_isOpenIntervalOrRay {S : Set M} {x : M} :
    x ∈ interior S ↔ ∃ I : Set M, I.IsOpenIntervalOrRay ∧ x ∈ I ∧ I ⊆ S := by
  rw [mem_interior]
  refine ⟨fun ⟨U, hUS, hUopen, hxU⟩ ↦ ?_, fun ⟨I, hI, hxI, hIS⟩ ↦ ⟨I, hIS, hI.isOpen, hxI⟩⟩
  have hnhds := hUopen.mem_nhds hxU
  by_cases hlow : ∃ l : M, l < x
  · by_cases hhigh : ∃ u : M, x < u
    · obtain ⟨a, b, hxab, habU⟩ := (mem_nhds_iff_exists_Ioo_subset' hlow hhigh).mp hnhds
      exact ⟨Set.Ioo a b, .Ioo a b, hxab, habU.trans hUS⟩
    · push Not at hhigh
      obtain ⟨a, hax, haU⟩ := exists_Ioc_subset_of_mem_nhds hnhds hlow
      have hIoi : Set.Ioi a = Set.Ioc a x := Set.ext fun y ↦ ⟨fun h ↦ ⟨h, hhigh y⟩, fun h ↦ h.1⟩
      exact ⟨Set.Ioi a, .Ioi a, hax, hIoi ▸ haU.trans hUS⟩
  · push Not at hlow
    by_cases hhigh : ∃ u : M, x < u
    · obtain ⟨b, hxb, hbU⟩ := exists_Ico_subset_of_mem_nhds hnhds hhigh
      have hIio : Set.Iio b = Set.Ico x b := Set.ext fun y ↦ ⟨fun h ↦ ⟨hlow y, h⟩, fun h ↦ h.2⟩
      exact ⟨Set.Iio b, .Iio b, hxb, hIio ▸ hbU.trans hUS⟩
    · push Not at hhigh
      exact ⟨Set.univ, .univ, trivial, fun y _ ↦ le_antisymm (hhigh y) (hlow y) ▸ hUS hxU⟩

/-- In the order topology, `S \ interior S` is finite for `IsFiniteUnionOfPointsAndIntervals S`. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_sdiff_interior {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : (S \ interior S).Finite := by
  rcases isFiniteUnionOfPointsAndIntervals_iff.mp hS with ⟨P, ℐ, hP, _, hI, rfl⟩
  exact hP.subset fun x ⟨hxU, hxInt⟩ ↦ hxU.elim id fun ⟨I, hImem, hxI⟩ ↦
    False.elim (hxInt (interior_maximal ((subset_sUnion_of_mem hImem).trans subset_union_right)
      (hI I hImem).isOpen hxI))

/-- In the order topology, `closure S \ S` is finite for `IsFiniteUnionOfPointsAndIntervals S`. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_closure_sdiff {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : (closure S \ S).Finite := by
  have heq : closure S \ S = Sᶜ \ interior Sᶜ := by
    ext x; simp only [mem_sdiff, mem_compl_iff, interior_compl, not_not]; exact and_comm
  exact heq ▸ hS.compl.finite_sdiff_interior

/-- In the order topology, `frontier S` is finite for `IsFiniteUnionOfPointsAndIntervals S`. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_frontier {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : (frontier S).Finite :=
  (hS.finite_closure_sdiff.union hS.finite_sdiff_interior).subset fun x hx ↦
    (em (x ∈ S)).elim (fun hxS ↦ Or.inr ⟨hxS, hx.2⟩) fun hxS ↦ Or.inl ⟨hx.1, hxS⟩

private lemma not_mem_open_of_isolated [DenselyOrdered M] [Nontrivial M] {S U W : Set M} {x : M}
    (hU : IsOpen U) (hW : IsOpen W) (hWS : W ⊆ S) (hUS : U ∩ S = {x}) (hxW : x ∈ W) : False := by
  obtain ⟨a, b, hab, habV⟩ := (hU.inter hW).exists_Ioo_subset
    ⟨x, (hUS.symm ▸ mem_singleton x : x ∈ U ∩ S).1, hxW⟩
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, huv, hvb⟩ := exists_between hub
  have hu : u = x := mem_singleton_iff.mp (hUS ▸ ⟨(habV ⟨hau, hub⟩).1, hWS (habV ⟨hau, hub⟩).2⟩)
  have hv : v = x :=
    mem_singleton_iff.mp (hUS ▸ ⟨(habV ⟨hau.trans huv, hvb⟩).1, hWS (habV ⟨hau.trans huv, hvb⟩).2⟩)
  exact huv.ne (hu.trans hv.symm)

/-- In a dense linear order, the isolated-point set of `IsFiniteUnionOfPointsAndIntervals S` is
finite. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_isolatedPoints [DenselyOrdered M] {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    {x ∈ S | ∃ U : Set M, IsOpen U ∧ U ∩ S = {x}}.Finite := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Set.toFinite _
  · exact hS.finite_sdiff_interior.subset fun x ⟨hxS, U, hU, hUS⟩ ↦
      ⟨hxS, not_mem_open_of_isolated hU isOpen_interior interior_subset hUS⟩
end OrderTopology
section IntervalComplexity
variable {M N : Type*} [LinearOrder M] [LinearOrder N]
/-- `S ⊆ M` has *interval complexity at most `k`* if `S = P ∪ ⋃₀ ℐ` with `P.encard ≤ k` and at
most `k` open intervals or rays `ℐ`. -/
def HasIntervalComplexityLe (S : Set M) (k : ℕ) : Prop :=
  ∃ (P : Set M) (ℐ : Set (Set M)),
    P.encard ≤ k ∧ ℐ.encard ≤ k ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ

/-- Definitional equality for `Set.HasIntervalComplexityLe`. -/
lemma hasIntervalComplexityLe_def (S : Set M) (k : ℕ) :
    S.HasIntervalComplexityLe k = ∃ (P : Set M) (ℐ : Set (Set M)),
      P.encard ≤ k ∧ ℐ.encard ≤ k ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ := rfl

/-- Characterization of `Set.HasIntervalComplexityLe` as a union of at most `k` points and at most
`k` open intervals or rays. -/
lemma hasIntervalComplexityLe_iff {S : Set M} {k : ℕ} :
    S.HasIntervalComplexityLe k ↔ ∃ (P : Set M) (ℐ : Set (Set M)),
      P.encard ≤ k ∧ ℐ.encard ≤ k ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ := Iff.rfl

/-- A subset of a linear order has interval complexity at most `0` iff it is empty. -/
@[simp, grind =] theorem hasIntervalComplexityLe_zero_iff {S : Set M} :
    S.HasIntervalComplexityLe 0 ↔ S = ∅ :=
  ⟨fun ⟨P, ℐ, hP, hℐ, _, hS⟩ ↦ by
    simp [hS, encard_eq_zero.mp (le_bot_iff.mp hP), encard_eq_zero.mp (le_bot_iff.mp hℐ)],
   fun h ↦ ⟨∅, ∅, by simp, by simp, by simp, by simp [h]⟩⟩

/-- Monotonicity of `Set.HasIntervalComplexityLe` in the bound `k`. -/
theorem HasIntervalComplexityLe.mono {S : Set M} {k k' : ℕ} (h : S.HasIntervalComplexityLe k)
    (hk : k ≤ k') : S.HasIntervalComplexityLe k' :=
  let ⟨P, ℐ, hP, hℐ, hI, hS⟩ := h
  ⟨P, ℐ, hP.trans (Nat.cast_le.mpr hk), hℐ.trans (Nat.cast_le.mpr hk), hI, hS⟩

/-- Every set of bounded interval complexity is a finite union of points and open intervals. -/
theorem HasIntervalComplexityLe.isFiniteUnionOfPointsAndIntervals {S : Set M} {k : ℕ}
    (h : S.HasIntervalComplexityLe k) : S.IsFiniteUnionOfPointsAndIntervals :=
  let ⟨P, ℐ, hP, hℐ, hI, hS⟩ := h
  isFiniteUnionOfPointsAndIntervals_iff.mpr
    ⟨P, ℐ, finite_of_encard_le_coe hP, finite_of_encard_le_coe hℐ, hI, hS⟩

/-- `IsFiniteUnionOfPointsAndIntervals S` holds iff `S` has bounded interval complexity. -/
theorem exists_hasIntervalComplexityLe_iff_isFiniteUnionOfPointsAndIntervals {S : Set M} :
    (∃ k : ℕ, S.HasIntervalComplexityLe k) ↔ S.IsFiniteUnionOfPointsAndIntervals := by
  refine ⟨fun ⟨_, hk⟩ ↦ hk.isFiniteUnionOfPointsAndIntervals, fun hS ↦ ?_⟩
  rcases isFiniteUnionOfPointsAndIntervals_iff.mp hS with ⟨P, ℐ, hP, hℐ, hI, hSeq⟩
  refine ⟨max hP.toFinset.card hℐ.toFinset.card, P, ℐ, ?_, ?_, hI, hSeq⟩
  · rw [hP.encard_eq_coe_toFinset_card]; exact Nat.cast_le.mpr (le_max_left _ _)
  · rw [hℐ.encard_eq_coe_toFinset_card]; exact Nat.cast_le.mpr (le_max_right _ _)

/-- Forward image of a set of interval complexity `≤ k` along an order isomorphism. -/
theorem _root_.OrderIso.hasIntervalComplexityLe_image (e : M ≃o N) {S : Set M} {k : ℕ}
    (hS : S.HasIntervalComplexityLe k) : (e '' S).HasIntervalComplexityLe k := by
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  refine ⟨e '' P, (fun I : Set M ↦ e '' I) '' ℐ, (encard_image_le e P).trans hP,
    (encard_image_le _ ℐ).trans hℐ,
    fun J ⟨I, hImem, hJ⟩ ↦ hJ ▸ e.isOpenIntervalOrRay_image (hI I hImem), ?_⟩
  ext y; simp only [mem_image, mem_union, mem_sUnion]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hx.elim (fun hxP ↦ Or.inl ⟨x, hxP, hy⟩)
      fun ⟨I, hImem, hxI⟩ ↦ Or.inr ⟨e '' I, ⟨I, hImem, rfl⟩, x, hxI, hy⟩,
    fun h ↦ h.elim (fun ⟨x, hxP, hy⟩ ↦ ⟨x, Or.inl hxP, hy⟩)
      fun ⟨_, ⟨I, hImem, rfl⟩, x, hxI, hy⟩ ↦ ⟨x, Or.inr ⟨I, hImem, hxI⟩, hy⟩⟩

/-- Order isomorphisms preserve `Set.HasIntervalComplexityLe` under direct images. -/
theorem _root_.OrderIso.hasIntervalComplexityLe_image_iff (e : M ≃o N) {S : Set M} {k : ℕ} :
    (e '' S).HasIntervalComplexityLe k ↔ S.HasIntervalComplexityLe k := by
  refine ⟨fun h ↦ ?_, e.hasIntervalComplexityLe_image⟩
  have h' := e.symm.hasIntervalComplexityLe_image h
  have himg : e.symm '' (e '' S) = S := image_image e.symm e S |>.trans (by simp)
  rwa [himg] at h'

private lemma eq_empty_of_isOpenIntervalOrRay_of_finite [DenselyOrdered M] [Nontrivial M]
    {I : Set M} (hI : I.IsOpenIntervalOrRay) (hfin : I.Finite) : I = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hIU : I.IsFiniteUnionOfPointsAndIntervals := .of_isOpenIntervalOrRay hI
  refine hIU.infinite_iff_exists_Ioo_subset.mpr ?_ hfin
  rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · cases hx
  · obtain ⟨u, v, huv⟩ := exists_pair_ne M
    exact (lt_or_gt_of_ne huv).elim (fun h ↦ ⟨u, v, h, subset_univ _⟩)
      fun h ↦ ⟨v, u, h, subset_univ _⟩
  · exact ⟨x, b, hx, Ioo_subset_Iio_self⟩
  · exact ⟨a, x, hx, Ioo_subset_Ioi_self⟩
  · exact ⟨a, b, hx.1.trans hx.2, Subset.rfl⟩

/-- In a nontrivial dense linear order, a finite set of interval complexity `≤ k` has size `≤ k`. -/
theorem HasIntervalComplexityLe.encard_le_of_finite [DenselyOrdered M] [Nontrivial M] {S : Set M}
    {k : ℕ} (hS : S.HasIntervalComplexityLe k) (hfin : S.Finite) : S.encard ≤ k := by
  rcases hS with ⟨P, ℐ, hP, _, hI, rfl⟩
  have hempty : ⋃₀ ℐ = ∅ := sUnion_eq_empty.mpr fun I hImem ↦
    eq_empty_of_isOpenIntervalOrRay_of_finite (hI I hImem)
      (hfin.subset ((subset_sUnion_of_mem hImem).trans subset_union_right))
  simpa [hempty] using hP

/-- In any dense linear order, a finite set of interval complexity `≤ k` has size `≤ max k 1`. -/
theorem HasIntervalComplexityLe.encard_le_max_of_finite [DenselyOrdered M] {S : Set M} {k : ℕ}
    (hS : S.HasIntervalComplexityLe k) (hfin : S.Finite) : S.encard ≤ max k 1 := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact (encard_le_one_iff_subsingleton.mpr subsingleton_of_subsingleton).trans
      (by exact_mod_cast le_max_right k 1)
  · exact (hS.encard_le_of_finite hfin).trans (Nat.cast_le.mpr (le_max_left k 1))

private lemma frontier_openIntervalOrRay_encard_le [TopologicalSpace M] [OrderTopology M]
    {I : Set M} (hI : I.IsOpenIntervalOrRay) : (frontier I).encard ≤ 2 := by
  have hray : ∀ a : M, frontier (Set.Iio a) ⊆ {a} ∧ frontier (Set.Ioi a) ⊆ {a} := fun a ↦
    ⟨by rw [frontier_eq_closure_inter_closure, compl_Iio]
        refine (inter_subset_inter (closure_minimal Iio_subset_Iic_self isClosed_Iic)
          isClosed_Ici.closure_subset).trans fun _ hx ↦ ?_
        exact mem_singleton_iff.mpr (le_antisymm hx.1 hx.2),
     by rw [frontier_eq_closure_inter_closure, compl_Ioi]
        refine (inter_subset_inter (closure_minimal Ioi_subset_Ici_self isClosed_Ici)
          isClosed_Iic.closure_subset).trans fun _ hx ↦ ?_
        exact mem_singleton_iff.mpr (le_antisymm hx.2 hx.1)⟩
  rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · simp
  · simp
  · exact (encard_le_encard (hray b).1).trans (by simp)
  · exact (encard_le_encard (hray a).2).trans (by simp)
  · rw [← Ioi_inter_Iio]
    exact (encard_le_encard (frontier_inter_subset _ _)).trans
      (((encard_union_le _ _).trans (add_le_add
        (encard_le_encard (inter_subset_left.trans (hray a).2))
        (encard_le_encard (inter_subset_right.trans (hray b).1)))).trans (by simp; norm_num))

/-- Any set `S` of interval complexity `≤ k` has frontier of cardinality at most `3 * k`. -/
theorem HasIntervalComplexityLe.encard_frontier_le [TopologicalSpace M] [OrderTopology M]
    {S : Set M} {k : ℕ} (hS : S.HasIntervalComplexityLe k) : (frontier S).encard ≤ (3 * k : ℕ) := by
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hPfin : P.Finite := finite_of_encard_le_coe hP
  have hℐfin : ℐ.Finite := finite_of_encard_le_coe hℐ
  have hsU : ⋃₀ ℐ = ⋃ I ∈ hℐfin.toFinset, I := by ext x; simp
  have hsub : frontier (P ∪ ⋃₀ ℐ) ⊆ P ∪ ⋃ I ∈ hℐfin.toFinset, frontier I := by
    rw [hsU]
    exact (frontier_union_subset _ _).trans (union_subset_union
      (inter_subset_left.trans (frontier_subset_iff_isClosed.mpr hPfin.isClosed))
      (inter_subset_right.trans (Finset.frontier_biUnion_subset hℐfin.toFinset id)))
  have hcardℐ : hℐfin.toFinset.card ≤ k := by exact_mod_cast hℐfin.encard_eq_coe_toFinset_card ▸ hℐ
  have hboundℐ : (⋃ I ∈ hℐfin.toFinset, frontier I).encard ≤ (2 * k : ℕ) :=
    (encard_biUnion_finset_le hℐfin.toFinset frontier 2 fun I hImem ↦
      frontier_openIntervalOrRay_encard_le (hI I (hℐfin.mem_toFinset.mp hImem))).trans
      (by exact_mod_cast (Nat.mul_le_mul_right 2 hcardℐ).trans (by omega))
  exact (encard_le_encard hsub).trans ((encard_union_le _ _).trans
    ((add_le_add hP hboundℐ).trans (by exact_mod_cast (by omega : k + 2 * k ≤ 3 * k))))

/-- In a dense linear order, `S` of interval complexity `≤ k` has `≤ max k 1` isolated points. -/
theorem HasIntervalComplexityLe.encard_isolatedPoints_le [TopologicalSpace M] [OrderTopology M]
    [DenselyOrdered M] {S : Set M} {k : ℕ} (hS : S.HasIntervalComplexityLe k) :
    {x ∈ S | ∃ U : Set M, IsOpen U ∧ U ∩ S = {x}}.encard ≤ max k 1 := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact (encard_le_one_iff_subsingleton.mpr subsingleton_of_subsingleton).trans
      (by exact_mod_cast le_max_right k 1)
  · rcases hS with ⟨P, ℐ, hP, _, hI, rfl⟩
    refine (encard_le_encard fun x hx ↦ ?_).trans (hP.trans (Nat.cast_le.mpr (le_max_left k 1)))
    rcases hx with ⟨hxU, U, hU, hUS⟩
    exact hxU.elim id fun ⟨I, hImem, hxI⟩ ↦ False.elim
      (not_mem_open_of_isolated hU (hI I hImem).isOpen
        ((subset_sUnion_of_mem hImem).trans subset_union_right) hUS hxI)

/-- Nontrivial positive witness for `Set.HasIntervalComplexityLe` on `ℚ`. -/
theorem exists_nontrivial_hasIntervalComplexityLe :
    ∃ (M : Type) (_ : LinearOrder M) (S : Set M), Nontrivial M ∧ S.HasIntervalComplexityLe 1 :=
  ⟨ℚ, inferInstance, Set.Ioo 0 1, inferInstance, ∅, {Set.Ioo 0 1}, by simp, by simp,
    fun _ h ↦ h.symm ▸ .Ioo 0 1, by simp⟩

/-- Nontrivial negative witness for `Set.HasIntervalComplexityLe` on `ℚ`. -/
theorem exists_nontrivial_not_hasIntervalComplexityLe :
    ∃ (M : Type) (_ : LinearOrder M) (S : Set M), Nontrivial M ∧
      ∀ k : ℕ, ¬ S.HasIntervalComplexityLe k :=
  ⟨ℚ, inferInstance, Set.range (Int.cast : ℤ → ℚ), inferInstance, fun _ hk ↦
    FirstOrder.Language.not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat
      hk.isFiniteUnionOfPointsAndIntervals⟩
end IntervalComplexity
end BoundaryAndComplexity
end Set

namespace FirstOrder.Language
open FirstOrder Structure Set

section BoundaryAndVariance
/-- In an ordered `L`-structure on a preorder, `{v | f v ≤ g v}` is `A`-definable whenever `f`
and `g` are `A`-definable functions. -/
theorem _root_.Set.DefinableFun.definable_le {L : Language} {M : Type*} [Preorder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {α : Type*}
    {f g : (α → M) → M} (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {v : α → M | f v ≤ g v} := by
  have hle : (∅ : Set M).Definable L {p : Fin 2 → M | p 0 ≤ p 1} :=
    Set.empty_definable_iff.mpr
      ⟨Term.le (α := Fin 2) (n := 0) (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)),
        by ext p; simp [Formula.Realize]⟩
  have hmap : A.DefinableMap L (fun v : α → M ↦ ![f v, g v]) := fun i ↦ by
    fin_cases i; exacts [hf, hg]
  exact (hle.mono (empty_subset A)).preimage_map hmap

/-- In an ordered `L`-structure on a preorder, `{v | f v < g v}` is `A`-definable whenever `f`
and `g` are `A`-definable functions. -/
theorem _root_.Set.DefinableFun.definable_lt {L : Language} {M : Type*} [Preorder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {α : Type*}
    {f g : (α → M) → M} (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {v : α → M | f v < g v} := by
  have hlt : (∅ : Set M).Definable L {p : Fin 2 → M | p 0 < p 1} :=
    Set.empty_definable_iff.mpr
      ⟨Term.lt (α := Fin 2) (n := 0) (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)),
        by ext p; simp [Formula.Realize]⟩
  have hmap : A.DefinableMap L (fun v : α → M ↦ ![f v, g v]) := fun i ↦ by
    fin_cases i; exacts [hf, hg]
  exact (hlt.mono (empty_subset A)).preimage_map hmap

/-- In an ordered `L`-structure on a preorder, the strict coordinate-comparison locus
`{w | w i < w j}` is `A`-definable. -/
theorem definable_lt_coords {L : Language} {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] (A : Set M) {α : Type*} (i j : α) :
    A.Definable L {w : α → M | w i < w j} :=
  (Set.DefinableFun.proj L (i := i)).definable_lt (Set.DefinableFun.proj L (i := j))

/-- In an ordered `L`-structure on a preorder, the closed interval `Set.Icc a b` is `A`-definable
whenever `a, b ∈ A`. -/
theorem definable₁_Icc_of_mem (L : Language) {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {a b : M} (ha : a ∈ A) (hb : b ∈ A) :
    A.Definable₁ L (Set.Icc a b) :=
  ((L.definableFun_const (Fin 1) ha).definable_le (Set.DefinableFun.proj L (i := 0))).inter
    ((Set.DefinableFun.proj L (i := 0)).definable_le (L.definableFun_const (Fin 1) hb))

private lemma definable_forall_mem_of_pred {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {S : Set M} (hS : A.Definable₁ L S) {α : Type*}
    (P : (α ⊕ Fin 1 → M) → Prop) (hP : A.Definable L {p : α ⊕ Fin 1 → M | P p}) :
    A.Definable L {w : α → M | ∀ z : M, P (Sum.elim w (fun _ ↦ z)) → z ∈ S} := by
  have hzS : A.Definable L {p : α ⊕ Fin 1 → M | p (Sum.inr 0) ∈ S} := by
    simpa [Set.Definable₁] using hS.preimage_comp (fun _ : Fin 1 ↦ Sum.inr 0)
  have himp : A.Definable L {p : α ⊕ Fin 1 → M | P p → p (Sum.inr 0) ∈ S} := by
    convert hP.compl.union hzS using 1; ext p; simp [imp_iff_not_or]
  convert himp.forall_of_finite using 1
  ext w; simp only [mem_ofPred_eq]
  refine ⟨fun h u ↦ ?_, fun h z ↦ h (fun _ ↦ z)⟩
  have hu : (fun _ : Fin 1 ↦ u 0) = u := funext fun j ↦ by rw [Subsingleton.elim j 0]
  simpa [hu] using h (u 0)

private lemma definable₁_exists_ray {L : Language} {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {S : Set M} (hS : A.Definable₁ L S)
    (i₀ i₁ : Fin 1 ⊕ Fin 1) (j₀ j₁ : (Fin 1 ⊕ Fin 1) ⊕ Fin 1) :
    A.Definable L {v : Fin 1 → M | ∃ c : M,
      Sum.elim v (fun _ : Fin 1 ↦ c) i₀ < Sum.elim v (fun _ : Fin 1 ↦ c) i₁ ∧
      ∀ z : M, Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ c)) (fun _ : Fin 1 ↦ z) j₀ <
        Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ c)) (fun _ : Fin 1 ↦ z) j₁ → z ∈ S} := by
  have hall := definable_forall_mem_of_pred (α := Fin 1 ⊕ Fin 1) hS
    (fun p ↦ p j₀ < p j₁) (definable_lt_coords A j₀ j₁)
  convert ((definable_lt_coords A i₀ i₁).inter hall).exists_of_finite using 1
  ext v; simp only [mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun ⟨c, hvc, hc⟩ ↦ ⟨fun _ ↦ c, hvc, hc⟩, fun ⟨u, hvu, hu⟩ ↦ by
    have hu_eq : (fun _ : Fin 1 ↦ u 0) = u := funext fun j ↦ by rw [Subsingleton.elim j 0]
    exact ⟨u 0, hu_eq.symm ▸ hvu, fun z hz ↦ hu z (hu_eq ▸ hz)⟩⟩
section DefinableBoundary
variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M]
section OMinimalBoundary
variable [L.IsOMinimal M]
/-- In an o-minimal structure, `S \ interior S` is finite for unary definable `S`. -/
theorem _root_.Set.Definable₁.finite_sdiff_interior {A S : Set M} (hS : A.Definable₁ L S) :
    (S \ interior S).Finite := hS.isFiniteUnionOfPointsAndIntervals.finite_sdiff_interior

/-- In an o-minimal structure, `closure S \ S` is finite for unary definable `S`. -/
theorem _root_.Set.Definable₁.finite_closure_sdiff {A S : Set M} (hS : A.Definable₁ L S) :
    (closure S \ S).Finite := hS.isFiniteUnionOfPointsAndIntervals.finite_closure_sdiff

/-- In an o-minimal structure, `frontier S` is finite for unary definable `S`. -/
theorem _root_.Set.Definable₁.finite_frontier {A S : Set M} (hS : A.Definable₁ L S) :
    (frontier S).Finite := hS.isFiniteUnionOfPointsAndIntervals.finite_frontier

/-- In a densely ordered o-minimal structure, unary definable `S` has finitely many isolated
points. -/
theorem _root_.Set.Definable₁.finite_isolatedPoints [DenselyOrdered M] {A : Set M} {S : Set M}
    (hS : A.Definable₁ L S) : {x ∈ S | ∃ U : Set M, IsOpen U ∧ U ∩ S = {x}}.Finite :=
  hS.isFiniteUnionOfPointsAndIntervals.finite_isolatedPoints
end OMinimalBoundary
section OrderedDefinableTopology
variable [L.IsOrdered] [L.OrderedStructure M]
/-- In an ordered `L`-structure with its order topology, `interior S` preserves `A`-definability. -/
theorem definable₁_interior {A : Set M} {S : Set M} (hS : A.Definable₁ L S) :
    A.Definable₁ L (interior S) := by
  have h0 : A.Definable L {v : Fin 1 → M | ∀ z : M, z ∈ S} := by
    simpa using definable_forall_mem_of_pred hS (fun _ ↦ True) definable_univ
  have h1 := definable₁_exists_ray hS (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inl (Sum.inr 0))
  have h2 := definable₁_exists_ray hS (Sum.inr 0) (Sum.inl 0) (Sum.inl (Sum.inr 0)) (Sum.inr 0)
  have h3 : A.Definable L
      {v : Fin 1 → M | ∃ a b : M, a < v 0 ∧ v 0 < b ∧ ∀ z : M, a < z ∧ z < b → z ∈ S} := by
    have hall := definable_forall_mem_of_pred (α := Fin 1 ⊕ Fin 2) hS
      (fun p ↦ p (Sum.inl (Sum.inr 0)) < p (Sum.inr 0) ∧ p (Sum.inr 0) < p (Sum.inl (Sum.inr 1)))
      ((definable_lt_coords A (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
        (definable_lt_coords A (Sum.inr 0) (Sum.inl (Sum.inr 1))))
    have hlt2 := (definable_lt_coords (L := L) A (α := Fin 1 ⊕ Fin 2) (Sum.inr 0) (Sum.inl 0)).inter
      (definable_lt_coords A (Sum.inl 0) (Sum.inr 1))
    convert (hlt2.inter hall).exists_of_finite using 1
    ext v; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨a, b, hav, hvb, hab⟩ ↦ ⟨![a, b], ⟨hav, hvb⟩, hab⟩,
      fun ⟨u, ⟨huv0, huv1⟩, hu⟩ ↦ ⟨u 0, u 1, huv0, huv1, hu⟩⟩
  rw [Set.Definable₁]
  convert ((h0.union h1).union h2).union h3 using 1
  ext v; simp only [mem_ofPred_eq, mem_union, mem_interior_iff_exists_isOpenIntervalOrRay,
    Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨I, hI, hvI, hIS⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · cases hvI
    · exact Or.inl (Or.inl (Or.inl fun z ↦ hIS trivial))
    · exact Or.inl (Or.inl (Or.inr ⟨b, hvI, fun z hz ↦ hIS hz⟩))
    · exact Or.inl (Or.inr ⟨a, hvI, fun z hz ↦ hIS hz⟩)
    · exact Or.inr ⟨a, b, hvI.1, hvI.2, fun z hz ↦ hIS hz⟩
  · rcases h with ((hall | ⟨b, hvb, hb⟩) | ⟨a, hav, ha⟩) | ⟨a, b, hav, hvb, hab⟩
    exacts [⟨Set.univ, .univ, trivial, fun z _ ↦ hall z⟩, ⟨Set.Iio b, .Iio b, hvb, hb⟩,
      ⟨Set.Ioi a, .Ioi a, hav, ha⟩, ⟨Set.Ioo a b, .Ioo a b, ⟨hav, hvb⟩, hab⟩]

/-- In an ordered `L`-structure with its order topology, `closure S` preserves `A`-definability. -/
theorem definable₁_closure {A : Set M} {S : Set M} (hS : A.Definable₁ L S) :
    A.Definable₁ L (closure S) := by
  have heq : closure S = (interior Sᶜ)ᶜ := by rw [interior_compl, compl_compl]
  rw [heq]; exact (definable₁_interior (S := Sᶜ) hS.compl).compl

/-- In an ordered `L`-structure with its order topology, `frontier S` preserves `A`-definability. -/
theorem definable₁_frontier {A S : Set M} (hS : A.Definable₁ L S) : A.Definable₁ L (frontier S) :=
  (definable₁_closure hS).sdiff (definable₁_interior hS)
end OrderedDefinableTopology
end DefinableBoundary
section LanguageReduct
variable {L : Language} {M : Type*} [LinearOrder M] [L.Structure M]
/-- Reduct transfer of o-minimality along a language expansion `ϕ : L →ᴸ L'` on `M`. -/
theorem LHom.isOMinimal_of_isExpansionOn {L' : Language} [Language.Structure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] [L'.IsOMinimal M] : L.IsOMinimal M where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ _ hs :=
    Set.Definable₁.isFiniteUnionOfPointsAndIntervals (L := L') (hs.map_expansion ϕ)

/-- Naming constants from `A ⊆ M` preserves and reflects o-minimality on `M`. -/
theorem isOMinimal_withConstants_iff (A : Set M) : (L[[A]]).IsOMinimal M ↔ L.IsOMinimal M := by
  rw [isOMinimal_iff, isOMinimal_iff]
  refine ⟨fun h s hs ↦ h (hs.map_expansion (L.lhomWithConstants A)), fun h s hs ↦ h ?_⟩
  rw [Set.Definable₁] at hs ⊢
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp
    (Set.definable_iff_empty_definable_with_params.mpr (Set.empty_definable_iff.mpr ⟨φ, rfl⟩))
  let f : ↥A ⊕ (↥(Set.univ : Set M) ⊕ Fin 1) → ↥(Set.univ : Set M) ⊕ Fin 1 :=
    Sum.elim (fun a ↦ Sum.inl ⟨a.1, trivial⟩) id
  refine Set.definable_iff_exists_formula_sum.mpr ⟨ψ.relabel f, hφ.trans (Set.ext fun v ↦ ?_)⟩
  have hv := congr_arg (Sum.elim (Subtype.val : ↥(Set.univ : Set M) → M) v ∈ ·) hψ
  simp only [mem_ofPred_eq, Formula.realize_relabel] at hv ⊢
  exact hv.to_iff.trans (Eq.to_iff (congr_arg ψ.Realize (funext fun x ↦ by
    rcases x with _ | (_ | _) <;> rfl)))
end LanguageReduct
section IsoVariance
private lemma definable₁_image_of_equiv {L : Language} {M N : Type*} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    (Set.univ : Set N).Definable₁ L (e '' S) := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hS
  let f : ↥(Set.univ : Set M) ⊕ Fin 1 → ↥(Set.univ : Set N) ⊕ Fin 1 :=
    Sum.map (fun a ↦ ⟨e a.1, trivial⟩) id
  refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel f, Set.ext fun v ↦ ?_⟩
  simp only [mem_ofPred_eq, Formula.realize_relabel, mem_image]
  have h1 : φ.Realize (Sum.elim (Subtype.val : ↥(Set.univ : Set N) → N) v ∘ f) ↔
      φ.Realize (e ∘ Sum.elim (Subtype.val : ↥(Set.univ : Set M) → M) (e.symm ∘ v)) :=
    Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ by rcases x with _ | _ <;> simp [f]))
  rw [h1, StrongHomClass.realize_formula e]
  have h2 := congr_arg (e.symm ∘ v ∈ ·) hφ
  simp only [mem_ofPred_eq, Function.comp_apply] at h2; rw [← h2]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦ (e.symm_apply_eq.mpr hxv.symm) ▸ hx,
    fun hx ↦ ⟨e.symm (v 0), hx, e.apply_symm_apply (v 0)⟩⟩

/-- Simultaneous `L`-isomorphism and order-isomorphism transfer of o-minimality. -/
theorem Equiv.isOMinimal_iff_of_orderIso {L : Language} {M N : Type*} [LinearOrder M]
    [LinearOrder N] [L.Structure M] [L.Structure N] (e : M ≃[L] N) (eo : M ≃o N)
    (he : ∀ x : M, e x = eo x) : L.IsOMinimal M ↔ L.IsOMinimal N := by
  have he_img : ∀ S : Set M, e '' S = eo '' S := fun S ↦ by ext y; simp [he]
  have he_symm : ∀ y : N, e.symm y = eo.symm y := fun y ↦
    e.symm_apply_eq.mpr ((he (eo.symm y)).trans (eo.apply_symm_apply y)).symm
  have he_symm_img : ∀ T : Set N, e.symm '' T = eo.symm '' T := fun T ↦ by ext x; simp [he_symm]
  rw [isOMinimal_iff, isOMinimal_iff]
  refine ⟨fun hM T hT ↦ ?_, fun hN S hS ↦ ?_⟩
  · rw [← eo.symm.isFiniteUnionOfPointsAndIntervals_image_iff, ← he_symm_img T]
    exact hM (definable₁_image_of_equiv e.symm hT)
  · rw [← eo.isFiniteUnionOfPointsAndIntervals_image_iff, ← he_img S]
    exact hN (definable₁_image_of_equiv e hS)

/-- Isomorphism invariance of o-minimality for ordered `L`-structures. -/
theorem Equiv.isOMinimal_iff {L : Language} [L.IsOrdered] {M N : Type*} [LinearOrder M]
    [LinearOrder N] [L.Structure M] [L.Structure N] [L.OrderedStructure M] [L.OrderedStructure N]
    (e : M ≃[L] N) : L.IsOMinimal M ↔ L.IsOMinimal N := by
  let := StrongHomClass.toOrderIsoClass L M N (M ≃[L] N)
  exact e.isOMinimal_iff_of_orderIso (OrderIso.ofClass e) (fun _ ↦ rfl)
end IsoVariance
end BoundaryAndVariance

section UniformAndStrongOMinimality
universe u v w w'

namespace Formula
/-- A partitioned formula `φ : L.Formula (β ⊕ Fin 1)` has *uniformly bounded interval complexity*
in `M` if some `k : ℕ` bounds the interval complexity of every unary fiber `{y : M | φ(a, y)}`. -/
def HasUniformIntervalComplexityIn {L : Language.{u, v}} {β : Type*}
    (φ : L.Formula (β ⊕ Fin 1)) (M : Type w) [LinearOrder M] [L.Structure M] : Prop :=
  ∃ k : ℕ, ∀ a : β → M, {y : M | φ.Realize (Sum.elim a ![y])}.HasIntervalComplexityLe k

/-- Definitional equality for `Formula.HasUniformIntervalComplexityIn`. -/
lemma hasUniformIntervalComplexityIn_def {L : Language.{u, v}} {β : Type*}
    (φ : L.Formula (β ⊕ Fin 1)) (M : Type w) [LinearOrder M] [L.Structure M] :
    φ.HasUniformIntervalComplexityIn M =
      ∃ k : ℕ, ∀ a : β → M, {y : M | φ.Realize (Sum.elim a ![y])}.HasIntervalComplexityLe k := rfl

/-- Characterization of `Formula.HasUniformIntervalComplexityIn` as an existential uniform bound
on the interval complexity of every unary fiber. -/
lemma hasUniformIntervalComplexityIn_iff {L : Language.{u, v}} {β : Type*}
    {φ : L.Formula (β ⊕ Fin 1)} {M : Type w} [LinearOrder M] [L.Structure M] :
    φ.HasUniformIntervalComplexityIn M ↔ ∃ k : ℕ, ∀ a : β → M,
      {y : M | φ.Realize (Sum.elim a ![y])}.HasIntervalComplexityLe k := Iff.rfl

/-- A partitioned formula `φ : L.Formula (β ⊕ Fin 1)` has *uniformly bounded finite fibers* in `M`
if some `k : ℕ` bounds the size of every finite fiber `{y : M | φ(a, y)}`. -/
def HasUniformFiniteFibersIn {L : Language.{u, v}} {β : Type*}
    (φ : L.Formula (β ⊕ Fin 1)) (M : Type w) [L.Structure M] : Prop :=
  ∃ k : ℕ, ∀ a : β → M, {y : M | φ.Realize (Sum.elim a ![y])}.Finite →
    {y : M | φ.Realize (Sum.elim a ![y])}.encard ≤ k

/-- Definitional equality for `Formula.HasUniformFiniteFibersIn`. -/
lemma hasUniformFiniteFibersIn_def {L : Language.{u, v}} {β : Type*}
    (φ : L.Formula (β ⊕ Fin 1)) (M : Type w) [L.Structure M] :
    φ.HasUniformFiniteFibersIn M = ∃ k : ℕ, ∀ a : β → M,
      {y : M | φ.Realize (Sum.elim a ![y])}.Finite →
        {y : M | φ.Realize (Sum.elim a ![y])}.encard ≤ k := rfl

/-- Characterization of `Formula.HasUniformFiniteFibersIn` as a uniform cardinality bound across all
finite unary fibers. -/
lemma hasUniformFiniteFibersIn_iff {L : Language.{u, v}} {β : Type*}
    {φ : L.Formula (β ⊕ Fin 1)} {M : Type w} [L.Structure M] :
    φ.HasUniformFiniteFibersIn M ↔ ∃ k : ℕ, ∀ a : β → M,
      {y : M | φ.Realize (Sum.elim a ![y])}.Finite →
        {y : M | φ.Realize (Sum.elim a ![y])}.encard ≤ k := Iff.rfl

/-- A partitioned formula `φ : L.Formula (β ⊕ Fin 1)` has *uniformly bounded isolated fibers* in `M`
if some `k : ℕ` bounds the number of subspace-isolated points of `{y : M | φ(a, y)}` uniformly. -/
def HasUniformIsolatedFibersIn {L : Language.{u, v}} {β : Type*}
    (φ : L.Formula (β ⊕ Fin 1)) (M : Type w) [TopologicalSpace M] [L.Structure M] : Prop :=
  ∃ k : ℕ, ∀ a : β → M,
    {y : M | φ.Realize (Sum.elim a ![y]) ∧
      ∃ U : Set M, IsOpen U ∧ U ∩ {z : M | φ.Realize (Sum.elim a ![z])} = {y}}.encard ≤ k

/-- Definitional equality for `Formula.HasUniformIsolatedFibersIn`. -/
lemma hasUniformIsolatedFibersIn_def {L : Language.{u, v}} {β : Type*}
    (φ : L.Formula (β ⊕ Fin 1)) (M : Type w) [TopologicalSpace M] [L.Structure M] :
    φ.HasUniformIsolatedFibersIn M = ∃ k : ℕ, ∀ a : β → M,
      {y : M | φ.Realize (Sum.elim a ![y]) ∧
        ∃ U : Set M, IsOpen U ∧ U ∩ {z : M | φ.Realize (Sum.elim a ![z])} = {y}}.encard ≤ k := rfl

/-- Characterization of `Formula.HasUniformIsolatedFibersIn` as a uniform bound on the isolated
points of every unary fiber. -/
lemma hasUniformIsolatedFibersIn_iff {L : Language.{u, v}} {β : Type*}
    {φ : L.Formula (β ⊕ Fin 1)} {M : Type w} [TopologicalSpace M] [L.Structure M] :
    φ.HasUniformIsolatedFibersIn M ↔ ∃ k : ℕ, ∀ a : β → M, {y : M | φ.Realize (Sum.elim a ![y]) ∧
      ∃ U : Set M, IsOpen U ∧ U ∩ {z : M | φ.Realize (Sum.elim a ![z])} = {y}}.encard ≤ k := Iff.rfl
end Formula
/-- An `L`-structure `M` satisfies *uniform finiteness* (`FirstOrder.Language.HasUniformFiniteness`)
if every `φ : L.Formula (Fin n ⊕ Fin 1)` has uniformly bounded finite fibers in `M`. -/
class HasUniformFiniteness (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop where
  /-- Every finite-parameter unary `L`-formula has uniformly bounded finite fibers in `M`. -/
  hasUniformFiniteFibersIn : ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)),
    φ.HasUniformFiniteFibersIn M

/-- Equivalence between `FirstOrder.Language.HasUniformFiniteness` and uniform finite-fiber bounds
for all finite-parameter unary `L`-formulas. -/
theorem hasUniformFiniteness_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : L.HasUniformFiniteness M ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), φ.HasUniformFiniteFibersIn M :=
  ⟨fun h ↦ h.hasUniformFiniteFibersIn, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `FirstOrder.Language.HasUniformFiniteness`. -/
lemma hasUniformFiniteness_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.HasUniformFiniteness M =
      (∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), φ.HasUniformFiniteFibersIn M) :=
  propext hasUniformFiniteness_iff

/-- An `L`-theory `T` in an ordered language `L` is *strongly o-minimal* if every linearly ordered
model `N : Type (max u v w)` of `T` interpreting `≤` as its order is o-minimal. -/
def Theory.IsStronglyOMinimal {L : Language.{u, v}} [L.IsOrdered] (T : L.Theory) : Prop :=
  ∀ (N : Type (max u v w)) [LinearOrder N] [L.Structure N] [L.OrderedStructure N],
    N ⊨ T → L.IsOMinimal N

/-- Definitional equality for `FirstOrder.Language.Theory.IsStronglyOMinimal`. -/
lemma Theory.isStronglyOMinimal_def {L : Language.{u, v}} [L.IsOrdered] (T : L.Theory) :
    Theory.IsStronglyOMinimal.{u, v, w} T =
      (∀ (N : Type (max u v w)) [LinearOrder N] [L.Structure N] [L.OrderedStructure N],
        N ⊨ T → L.IsOMinimal N) := rfl

/-- Characterization of `FirstOrder.Language.Theory.IsStronglyOMinimal` as o-minimality of all
linearly ordered models of `T` in `Type (max u v w)`. -/
theorem Theory.isStronglyOMinimal_iff {L : Language.{u, v}} [L.IsOrdered]
    {T : L.Theory} : Theory.IsStronglyOMinimal.{u, v, w} T ↔
      ∀ (N : Type (max u v w)) [LinearOrder N] [L.Structure N] [L.OrderedStructure N],
        N ⊨ T → L.IsOMinimal N := Iff.rfl

/-- A linearly ordered `L`-structure `M : Type w` interpreting `≤` as its order is *strongly
o-minimal* if its complete theory `L.completeTheory M` is strongly o-minimal across models in
`Type (max u v w)`. -/
class IsStronglyOMinimal (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
    [LinearOrder M] [L.Structure M] [L.OrderedStructure M] : Prop where
  /-- Every linearly ordered model of `L.completeTheory M` in `Type (max u v w)` is o-minimal. -/
  isStronglyOMinimal_completeTheory : Theory.IsStronglyOMinimal.{u, v, w} (L.completeTheory M)

/-- Equivalence between `FirstOrder.Language.IsStronglyOMinimal M` and strong o-minimality of the
complete theory `L.completeTheory M`. -/
theorem isStronglyOMinimal_iff {L : Language.{u, v}} [L.IsOrdered] {M : Type w}
    [LinearOrder M] [L.Structure M] [L.OrderedStructure M] :
    L.IsStronglyOMinimal M ↔ Theory.IsStronglyOMinimal.{u, v, w} (L.completeTheory M) :=
  ⟨fun h ↦ h.isStronglyOMinimal_completeTheory, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `FirstOrder.Language.IsStronglyOMinimal`. -/
lemma isStronglyOMinimal_def (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
    [LinearOrder M] [L.Structure M] [L.OrderedStructure M] :
    L.IsStronglyOMinimal M = Theory.IsStronglyOMinimal.{u, v, w} (L.completeTheory M) :=
  propext isStronglyOMinimal_iff
section Compactness
variable {L : Language.{u, v}} [L.IsOrdered]
/-- Five-way interval-code atomic formula expressing membership of `t` in `∅`, `univ`, `(-∞, d)`,
`(c, +∞)`, or `(c, d)`. -/
def intervalCodeMemFormula {γ : Type*} (t c d : L.Term γ) : Fin 5 → L.Formula γ
  | 0 => ⊥ | 1 => ⊤
  | 2 => Term.lt (n := 0) (t.relabel Sum.inl) (d.relabel Sum.inl)
  | 3 => Term.lt (n := 0) (c.relabel Sum.inl) (t.relabel Sum.inl)
  | 4 => Term.lt (n := 0) (c.relabel Sum.inl) (t.relabel Sum.inl) ⊓
      Term.lt (n := 0) (t.relabel Sum.inl) (d.relabel Sum.inl)

private def intervalCodeSet {M : Type*} [LinearOrder M] (c d : M) : Fin 5 → Set M
  | 0 => ∅ | 1 => Set.univ | 2 => Set.Iio d | 3 => Set.Ioi c | 4 => Set.Ioo c d

private lemma isOpenIntervalOrRay_intervalCodeSet {M : Type*} [LinearOrder M]
    (c d : M) (code : Fin 5) : (intervalCodeSet c d code).IsOpenIntervalOrRay := by
  fin_cases code; exacts [.empty, .univ, .Iio d, .Ioi c, .Ioo c d]

private lemma exists_intervalCodeSet_eq {M : Type*} [LinearOrder M] [Nonempty M] {I : Set M}
    (hI : I.IsOpenIntervalOrRay) : ∃ (code : Fin 5) (c d : M), I = intervalCodeSet c d code := by
  let m₀ : M := Classical.arbitrary M
  rcases Set.isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [⟨0, m₀, m₀, rfl⟩, ⟨1, m₀, m₀, rfl⟩, ⟨2, m₀, b, rfl⟩, ⟨3, a, m₀, rfl⟩, ⟨4, a, b, rfl⟩]

private lemma realize_intervalCodeMemFormula {M : Type*} [LinearOrder M] [L.Structure M]
    [L.OrderedStructure M] {γ : Type*} (t c d : L.Term γ) (code : Fin 5) (v : γ → M) :
    (intervalCodeMemFormula t c d code).Realize v ↔
      t.realize v ∈ intervalCodeSet (c.realize v) (d.realize v) code := by
  fin_cases code <;>
    simp [intervalCodeMemFormula, intervalCodeSet, Formula.Realize, Term.realize_relabel]

/-- Given `φ : L.Formula (β ⊕ Fin 1)` in an ordered language `L` and `k : ℕ`,
`intervalComplexityLeFormula φ k` is the first-order `L`-formula on `β` expressing in every nonempty
linearly ordered `L`-structure that `{y | φ(a, y)}` has interval complexity at most `k`. -/
noncomputable def intervalComplexityLeFormula {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    L.Formula β :=
  Formula.iSup fun cfg : Fin (k + 1) × (Fin k → Fin 5) ↦
    Formula.iExs (Fin cfg.1.1 ⊕ (Fin k ⊕ Fin k)) <| Formula.iAlls (Fin 1) <|
      (φ.relabel (Sum.map Sum.inl id)).iff <|
        (Formula.iSup fun i : Fin cfg.1.1 ↦
          (Term.var (Sum.inr 0)).equal (Term.var (Sum.inl (Sum.inr (Sum.inl i))))) ⊔
        (Formula.iSup fun j : Fin k ↦ intervalCodeMemFormula (Term.var (Sum.inr 0))
          (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))))
          (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) (cfg.2 j))

/-- Definitional equality for `FirstOrder.Language.intervalComplexityLeFormula`. -/
lemma intervalComplexityLeFormula_def {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    intervalComplexityLeFormula φ k = Formula.iSup fun cfg : Fin (k + 1) × (Fin k → Fin 5) ↦
      Formula.iExs (Fin cfg.1.1 ⊕ (Fin k ⊕ Fin k)) <| Formula.iAlls (Fin 1) <|
        (φ.relabel (Sum.map Sum.inl id)).iff <|
          (Formula.iSup fun i : Fin cfg.1.1 ↦
            (Term.var (Sum.inr 0)).equal (Term.var (Sum.inl (Sum.inr (Sum.inl i))))) ⊔
          (Formula.iSup fun j : Fin k ↦ intervalCodeMemFormula (Term.var (Sum.inr 0))
            (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))))
            (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) (cfg.2 j)) := rfl

private lemma encard_range_fin_le {α : Type*} {m k : ℕ} (hm : m ≤ k) (f : Fin m → α) :
    (range f).encard ≤ k := by
  rw [← image_univ]; refine (encard_image_le f Set.univ).trans ?_
  rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact Nat.cast_le.mpr hm

/-- Realization characterization of `FirstOrder.Language.intervalComplexityLeFormula` in any
nonempty linearly ordered `L`-structure `M` interpreting `≤` as its order. -/
@[simp, grind =] theorem realize_intervalComplexityLeFormula_iff {M : Type*} [LinearOrder M]
    [Nonempty M] [L.Structure M] [L.OrderedStructure M] {β : Type*} (φ : L.Formula (β ⊕ Fin 1))
    (k : ℕ) (a : β → M) :
    (intervalComplexityLeFormula φ k).Realize a ↔
      {y : M | φ.Realize (Sum.elim a ![y])}.HasIntervalComplexityLe k := by
  classical
  simp only [intervalComplexityLeFormula, Formula.realize_iSup, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_iff, Formula.realize_sup, Formula.realize_equal,
    Formula.realize_relabel, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Prod.exists]
  constructor
  · rintro ⟨r, τ, w, hw⟩
    let p : Fin r.1 → M := w ∘ Sum.inl
    let c : Fin k → M := w ∘ Sum.inr ∘ Sum.inl
    let d : Fin k → M := w ∘ Sum.inr ∘ Sum.inr
    refine ⟨range p, range fun j : Fin k ↦ intervalCodeSet (c j) (d j) (τ j),
      encard_range_fin_le (Nat.lt_succ_iff.mp r.2) p, encard_range_fin_le le_rfl _,
      fun _ ⟨j, hj⟩ ↦ hj ▸ isOpenIntervalOrRay_intervalCodeSet (c j) (d j) (τ j), ?_⟩
    ext y
    have hy := hw ![y]
    have hrel : (Sum.elim (Sum.elim a w) ![y] ∘ Sum.map Sum.inl id) = Sum.elim a ![y] := by
      ext x; rcases x with _ | z
      · rfl
      · rw [Subsingleton.elim z 0]; rfl
    rw [hrel] at hy
    have hy' : φ.Realize (Sum.elim a ![y]) ↔
        (∃ i : Fin r.1, y = p i) ∨ ∃ j : Fin k, y ∈ intervalCodeSet (c j) (d j) (τ j) :=
      hy.trans (or_congr (by simp [p]) (exists_congr fun j ↦ by
        simpa [c, d] using realize_intervalCodeMemFormula (Term.var (Sum.inr 0))
          (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))))
          (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) (τ j)
          (Sum.elim (Sum.elim a w) ![y])))
    simp only [mem_ofPred_eq, hy', mem_union, mem_range, mem_sUnion]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, hi.symm⟩)
        fun ⟨j, hj⟩ ↦ Or.inr ⟨_, ⟨j, rfl⟩, hj⟩,
      fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, hi.symm⟩)
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ Or.inr ⟨j, hj⟩⟩
  · rintro ⟨P, ℐ, hP, hℐ, hI, hSeq⟩
    have hPfin : P.Finite := finite_of_encard_le_coe hP
    have hℐfin : ℐ.Finite := finite_of_encard_le_coe hℐ
    let sP := hPfin.toFinset; let sℐ := hℐfin.toFinset
    have hPcard : sP.card ≤ k := by exact_mod_cast hPfin.encard_eq_coe_toFinset_card ▸ hP
    have hℐcard : sℐ.card ≤ k := by exact_mod_cast hℐfin.encard_eq_coe_toFinset_card ▸ hℐ
    let eP : Fin sP.card ≃ ↥sP := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let eℐ : Fin sℐ.card ≃ ↥sℐ := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    choose codeI cI dI hcodeI using fun s : ↥sℐ ↦
      exists_intervalCodeSet_eq (hI s.1 (hℐfin.mem_toFinset.mp s.2))
    let m₀ : M := Classical.arbitrary M
    let τ : Fin k → Fin 5 := fun j ↦ if hj : j.1 < sℐ.card then codeI (eℐ ⟨j.1, hj⟩) else 0
    let c : Fin k → M := fun j ↦ if hj : j.1 < sℐ.card then cI (eℐ ⟨j.1, hj⟩) else m₀
    let d : Fin k → M := fun j ↦ if hj : j.1 < sℐ.card then dI (eℐ ⟨j.1, hj⟩) else m₀
    let p : Fin sP.card → M := fun i ↦ (eP i).1
    refine ⟨⟨sP.card, Nat.lt_succ_of_le hPcard⟩, τ, Sum.elim p (Sum.elim c d), fun u ↦ ?_⟩
    have hrel : (Sum.elim (Sum.elim a (Sum.elim p (Sum.elim c d))) u ∘ Sum.map Sum.inl id) =
        Sum.elim a ![u 0] := by
      ext x; rcases x with _ | z
      · rfl
      · rw [Subsingleton.elim z 0]; rfl
    have hcode_u : ∀ j : Fin k,
        (intervalCodeMemFormula (Term.var (Sum.inr 0))
          (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))))
          (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) (τ j)).Realize
            (Sum.elim (Sum.elim a (Sum.elim p (Sum.elim c d))) u) ↔
          u 0 ∈ intervalCodeSet (c j) (d j) (τ j) := fun j ↦ by
      simpa using realize_intervalCodeMemFormula (L := L) (M := M) (Term.var (Sum.inr 0))
        (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))))
        (Term.var (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) (τ j)
        (Sum.elim (Sum.elim a (Sum.elim p (Sum.elim c d))) u)
    have hu_mem : φ.Realize (Sum.elim a ![u 0]) ↔ u 0 ∈ P ∪ ⋃₀ ℐ :=
      (congr_arg (u 0 ∈ ·) hSeq).to_iff
    rw [hrel, hu_mem]
    refine Iff.trans ?_ (or_congr Iff.rfl (exists_congr fun j ↦ (hcode_u j).symm))
    constructor
    · rintro (huP | ⟨I, hImem, huI⟩)
      · obtain ⟨i, hi⟩ := eP.surjective ⟨u 0, hPfin.mem_toFinset.mpr huP⟩
        exact Or.inl ⟨i, (congr_arg Subtype.val hi).symm⟩
      · obtain ⟨j₀, hj₀⟩ := eℐ.surjective ⟨I, hℐfin.mem_toFinset.mpr hImem⟩
        have hjlt : j₀.1 < k := j₀.2.trans_le hℐcard
        refine Or.inr ⟨⟨j₀.1, hjlt⟩, ?_⟩
        let j' : Fin k := ⟨j₀.1, hjlt⟩
        have hjc : j'.1 < sℐ.card := j₀.2
        have hfeq : (⟨j'.1, hjc⟩ : Fin sℐ.card) = j₀ := Fin.ext rfl
        have hc_eq : c j' = cI (eℐ j₀) := (dite_eq_left hjc).trans (congr_arg _ (congr_arg _ hfeq))
        have hd_eq : d j' = dI (eℐ j₀) := (dite_eq_left hjc).trans (congr_arg _ (congr_arg _ hfeq))
        have hτ_eq : τ j' = codeI (eℐ j₀) :=
          (dite_eq_left hjc).trans (congr_arg _ (congr_arg _ hfeq))
        rwa [hc_eq, hd_eq, hτ_eq, ← hcodeI (eℐ j₀), hj₀]
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact Or.inl (hi ▸ hPfin.mem_toFinset.mp (eP i).2)
      · by_cases hj_lt : j.1 < sℐ.card
        · have hc_eq : c j = cI (eℐ ⟨j.1, hj_lt⟩) := dite_eq_left hj_lt
          have hd_eq : d j = dI (eℐ ⟨j.1, hj_lt⟩) := dite_eq_left hj_lt
          have hτ_eq : τ j = codeI (eℐ ⟨j.1, hj_lt⟩) := dite_eq_left hj_lt
          rw [hc_eq, hd_eq, hτ_eq, ← hcodeI (eℐ ⟨j.1, hj_lt⟩)] at hj
          exact Or.inr ⟨(eℐ ⟨j.1, hj_lt⟩).1, hℐfin.mem_toFinset.mp (eℐ ⟨j.1, hj_lt⟩).2, hj⟩
        · rw [show τ j = 0 from dite_eq_right hj_lt] at hj; cases hj

private lemma realize_iAlls_intervalComplexityLeFormula {K : Type*} [LinearOrder K] [Nonempty K]
    [L.Structure K] [L.OrderedStructure K] {n k : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) :
    K ⊨ Formula.iAlls (Fin n) ((intervalComplexityLeFormula φ k).relabel Sum.inr) ↔
      ∀ a : Fin n → K, {y : K | φ.Realize (Sum.elim a ![y])}.HasIntervalComplexityLe k := by
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    realize_intervalComplexityLeFormula_iff, Sum.elim_comp_inr]

private lemma isOMinimal_of_forall_hasUniformIntervalComplexityIn {M : Type w} [LinearOrder M]
    [Nonempty M] [L.Structure M] [L.OrderedStructure M]
    (hunif : ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), φ.HasUniformIntervalComplexityIn M)
    {K : Type w'} [LinearOrder K] [L.Structure K] [L.OrderedStructure K] (hee : M ≅[L] K) :
    L.IsOMinimal K := by
  have : Nonempty K := hee.nonempty
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨A₀, -, hs₀⟩ := Set.definable_iff_finitely_definable.mp hs
  obtain ⟨φ₀, hφ₀⟩ := Set.definable_iff_exists_formula_sum.mp hs₀
  let e : ↥(A₀ : Set K) ≃ Fin A₀.card := A₀.equivFin
  let ψ : L.Formula (Fin A₀.card ⊕ Fin 1) := φ₀.relabel (Sum.map ⇑e id)
  obtain ⟨k, hk⟩ := hunif A₀.card ψ
  have hM : M ⊨ Formula.iAlls (Fin A₀.card) ((intervalComplexityLeFormula ψ k).relabel Sum.inr) :=
    (realize_iAlls_intervalComplexityLeFormula ψ).mpr hk
  have hK := (realize_iAlls_intervalComplexityLeFormula ψ).mp ((hee.realize_sentence _).mp hM)
  let a : Fin A₀.card → K := fun i ↦ (e.symm i).1
  have h_eq : s = {y : K | ψ.Realize (Sum.elim a ![y])} := by
    ext y
    have hy := congr_arg (![y] ∈ ·) hφ₀
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, ψ, Formula.realize_relabel] at hy ⊢
    refine hy.to_iff.trans (Eq.to_iff (congr_arg φ₀.Realize (funext fun x ↦ ?_)))
    rcases x with c | i; · simp [a]
    rw [Subsingleton.elim i 0]; rfl
  exact h_eq ▸ (hK a).isFiniteUnionOfPointsAndIntervals

/-- **Compactness characterization of strong o-minimality.** A nonempty linearly ordered
`L`-structure `M : Type w` interpreting `≤` as its order is strongly o-minimal if and only if every
partitioned `L`-formula `φ : L.Formula (Fin n ⊕ Fin 1)` with finitely many parameter variables has
uniformly bounded interval complexity in `M`. -/
theorem isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn {M : Type w} [LinearOrder M]
    [Nonempty M] [L.Structure M] [L.OrderedStructure M] :
    L.IsStronglyOMinimal M ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), φ.HasUniformIntervalComplexityIn M := by
  refine ⟨fun hstrong n φ ↦ ?_, fun hunif ↦ ⟨fun N _ _ _ _ ↦
    isOMinimal_of_forall_hasUniformIntervalComplexityIn hunif
      (elementarilyEquivalent_iff.mpr fun σ ↦ (L.realize_iff_of_model_completeTheory M N σ).symm)⟩⟩
  by_contra hnot_unif
  rw [Formula.hasUniformIntervalComplexityIn_iff] at hnot_unif; push Not at hnot_unif
  let CType : Type w := ULift.{w} (Fin n)
  let L' : Language.{max u w, v} := L.sum (Language.constantsOn CType)
  let ι : L →ᴸ L' := LHom.sumInl
  let cTerm : Fin n → L'.Term Empty := fun i ↦ Constants.term (Sum.inr (ULift.up i))
  let σ : ℕ → L'.Sentence := fun k ↦
    ((ι.onFormula (intervalComplexityLeFormula φ k)).subst cTerm).not
  have hfsat : (ι.onTheory (L.completeTheory M) ∪ range σ).IsFinitelySatisfiable := fun T₀ hT ↦ by
    classical
    let idx : L'.Sentence → ℕ := fun s ↦ if hs : ∃ k, σ k = s then hs.choose else 0
    obtain ⟨a, ha⟩ := hnot_unif (T₀.sup idx)
    let : (Language.constantsOn CType).Structure M := constantsOn.structure (fun c ↦ a c.down)
    let : L'.Structure M := L.sumStructure (Language.constantsOn CType) M
    have : ι.IsExpansionOn M := LHom.sumInl_isExpansionOn M
    have hsubstM (ψ : L.Formula (Fin n)) : M ⊨ (ι.onFormula ψ).subst cTerm ↔ ψ.Realize a := by
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        LHom.realize_onFormula]; rfl
    have : M ⊨ (T₀ : L'.Theory) := ⟨fun ψ hψ ↦ by
      rcases hT hψ with ⟨τ, hτ, rfl⟩ | hrange
      · exact (ι.realize_onSentence M τ).mpr hτ
      · obtain ⟨k, rfl⟩ := mem_range.mp hrange
        have hex : ∃ m, σ m = σ k := ⟨k, rfl⟩
        have hk_eq : σ (idx (σ k)) = σ k := by
          simpa only [idx, hex, ↓reduceDIte] using hex.choose_spec
        rw [← hk_eq, Sentence.realize_not, hsubstM, realize_intervalComplexityLeFormula_iff]
        exact fun hle ↦ ha (hle.mono (Finset.le_sup (f := idx) hψ))⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨N'⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfsat
  let : L.Structure N' := ι.reduct N'
  have : ι.IsExpansionOn N' := ι.isExpansionOn_reduct N'
  have hN'_model : (N' : Type (max u v w)) ⊨ L.completeTheory M :=
    (ι.onTheory_model (L.completeTheory M)).mp (N'.is_model.mono subset_union_left)
  have hee : M ≅[L] (N' : Type (max u v w)) :=
    elementarilyEquivalent_iff.mpr fun τ ↦ (L.realize_iff_of_model_completeTheory M N' τ).symm
  have : (N' : Type (max u v w)) ⊨ L.linearOrderTheory :=
    (Theory.model_iff _).mpr fun τ hτ ↦
      (hee.realize_sentence τ).mp (Theory.realize_sentence_of_mem L.linearOrderTheory hτ)
  classical
  let : LinearOrder N' := L.linearOrderOfModels N'
  have : L.OrderedStructure N' := ⟨fun x ↦ Eq.to_iff <| congr_arg
    (Structure.RelMap (leSymb : L.Relations 2)) (funext fun i ↦ by fin_cases i <;> rfl)⟩
  have : L.IsOMinimal N' := hstrong.isStronglyOMinimal_completeTheory N' hN'_model
  let aN : Fin n → N' := fun i ↦ (cTerm i).realize default
  have hsubstN (ψ : L.Formula (Fin n)) : N' ⊨ (ι.onFormula ψ).subst cTerm ↔ ψ.Realize aN := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
      LHom.realize_onFormula]
  have hdefS : (Set.univ : Set N').Definable₁ L {y : N' | φ.Realize (Sum.elim aN ![y])} := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.map (fun i ↦ ⟨aN i, trivial⟩) id), Set.ext fun v ↦ ?_⟩
    have hv : ![v 0] = v := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
    simp only [mem_ofPred_eq, Formula.realize_relabel, hv]
    exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ by rcases x with _ | _ <;> rfl))
  obtain ⟨k, hk⟩ := Set.exists_hasIntervalComplexityLe_iff_isFiniteUnionOfPointsAndIntervals.mpr
    hdefS.isFiniteUnionOfPointsAndIntervals
  exact N'.is_model.realize_of_mem (σ k) (Or.inr ⟨k, rfl⟩)
    ((hsubstN _).mpr ((realize_intervalComplexityLeFormula_iff φ k aN).mpr hk))

/-- Every linearly ordered `K ≅[L] M` over a strongly o-minimal `M` is o-minimal. -/
theorem IsStronglyOMinimal.isOMinimal_of_elementarilyEquivalent {M : Type w} [LinearOrder M]
    [L.Structure M] [L.OrderedStructure M] (hM : L.IsStronglyOMinimal M)
    {K : Type w'} [LinearOrder K] [L.Structure K] [L.OrderedStructure K] (hee : M ≅[L] K) :
    L.IsOMinimal K := by
  rcases isEmpty_or_nonempty M with _ | _
  · have : IsEmpty K := not_nonempty_iff.mp (mt hee.nonempty_iff.mpr (not_nonempty_iff.mpr ‹_›))
    exact ⟨fun s _ ↦ (eq_empty_of_isEmpty s) ▸ .empty⟩
  · exact isOMinimal_of_forall_hasUniformIntervalComplexityIn
      (isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn.mp hM) hee

/-- Every strongly o-minimal structure is o-minimal. -/
theorem IsStronglyOMinimal.isOMinimal {M : Type w} [LinearOrder M] [L.Structure M]
    [L.OrderedStructure M] (hM : L.IsStronglyOMinimal M) : L.IsOMinimal M :=
  hM.isOMinimal_of_elementarilyEquivalent rfl

/-- Elementary-equivalence invariance of strong o-minimality across arbitrary universes. -/
theorem ElementarilyEquivalent.isStronglyOMinimal_iff {M : Type w} {K : Type w'}
    [LinearOrder M] [LinearOrder K] [L.Structure M] [L.Structure K]
    [L.OrderedStructure M] [L.OrderedStructure K] (hee : M ≅[L] K) :
    L.IsStronglyOMinimal M ↔ L.IsStronglyOMinimal K :=
  ⟨fun hM ↦ ⟨fun N _ _ _ _ ↦ hM.isOMinimal_of_elementarilyEquivalent
      (hee.trans (elementarilyEquivalent_iff.mpr fun σ ↦
        (L.realize_iff_of_model_completeTheory K N σ).symm))⟩,
   fun hK ↦ ⟨fun N _ _ _ _ ↦ hK.isOMinimal_of_elementarilyEquivalent
      (hee.symm.trans (elementarilyEquivalent_iff.mpr fun σ ↦
        (L.realize_iff_of_model_completeTheory M N σ).symm))⟩⟩

/-- Canonical `IsOrdered` instance on a constant expansion `L[[α]]` of an ordered language `L`. -/
instance instIsOrderedWithConstants {α : Type*} : (L[[α]]).IsOrdered :=
  ⟨(L.lhomWithConstants α).onRelation leSymb⟩

/-- Compatibility of `≤` on the constant expansion `L[[A]]` of an ordered structure `M`. -/
theorem orderedStructure_withConstants {M : Type*} [LE M] [L.Structure M]
    [L.OrderedStructure M] (A : Set M) : (L[[A]]).OrderedStructure M :=
  ⟨fun x ↦ (LHom.IsExpansionOn.map_onRelation
    (ϕ := L.lhomWithConstants A) (M := M) leSymb x).to_iff.trans (relMap_leSymb x)⟩

private lemma isOMinimal_of_isEmpty_completeTheory {L₀ : Language} {M₀ : Type*} [IsEmpty M₀]
    [L₀.Structure M₀] (N : Type*) [LinearOrder N] [L₀.Structure N] [N ⊨ L₀.completeTheory M₀] :
    L₀.IsOMinimal N := by
  have hee : M₀ ≅[L₀] N :=
    elementarilyEquivalent_iff.mpr fun σ ↦ (L₀.realize_iff_of_model_completeTheory M₀ N σ).symm
  have : IsEmpty N := not_nonempty_iff.mp (mt hee.nonempty_iff.mpr (not_nonempty_iff.mpr ‹_›))
  exact ⟨fun s _ ↦ (eq_empty_of_isEmpty s) ▸ .empty⟩

/-- Naming an arbitrary subset `A ⊆ M` of constants preserves strong o-minimality. -/
theorem IsStronglyOMinimal.withConstants {M : Type w} [LinearOrder M] [L.Structure M]
    [L.OrderedStructure M] (hM : L.IsStronglyOMinimal M) (A : Set M) :
    @IsStronglyOMinimal (L[[A]]) _ M _ _ (orderedStructure_withConstants A) := by
  have : (L[[A]]).OrderedStructure M := orderedStructure_withConstants A
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨fun N _ _ _ _ ↦ isOMinimal_of_isEmpty_completeTheory (M₀ := M) N⟩
  · rw [isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn] at hM ⊢
    intro n φ
    have hdef : A.Definable L {w : Fin n ⊕ Fin 1 → M | φ.Realize w} :=
      Set.definable_iff_empty_definable_with_params.mpr (Set.empty_definable_iff.mpr ⟨φ, rfl⟩)
    obtain ⟨A₀, -, hdef₀⟩ := Set.definable_iff_finitely_definable.mp hdef
    obtain ⟨ψ₀, hψ₀⟩ := Set.definable_iff_exists_formula_sum.mp hdef₀
    let eA : ↥(A₀ : Set M) ≃ Fin A₀.card := A₀.equivFin
    let eVar : ↥(A₀ : Set M) ⊕ (Fin n ⊕ Fin 1) ≃ Fin (A₀.card + n) ⊕ Fin 1 :=
      (_root_.Equiv.sumAssoc _ _ _).symm.trans
        (_root_.Equiv.sumCongr ((_root_.Equiv.sumCongr eA (_root_.Equiv.refl _)).trans
          finSumFinEquiv) (_root_.Equiv.refl _))
    obtain ⟨k, hk⟩ := hM (A₀.card + n) (ψ₀.relabel ⇑eVar)
    refine ⟨k, fun u ↦ ?_⟩
    let u' : Fin (A₀.card + n) → M := Sum.elim (fun i ↦ (eA.symm i).1) u ∘ ⇑finSumFinEquiv.symm
    have h_eq : {y : M | φ.Realize (Sum.elim u ![y])} =
        {y : M | (ψ₀.relabel ⇑eVar).Realize (Sum.elim u' ![y])} := by
      ext y
      have hy := congr_arg (Sum.elim u ![y] ∈ ·) hψ₀
      simp only [mem_ofPred_eq, Formula.realize_relabel] at hy ⊢
      refine hy.to_iff.trans (Eq.to_iff (congr_arg ψ₀.Realize ?_))
      ext (a | p); · simp [eVar, u']
      rcases p with _ | _ <;> simp [eVar, u']
    exact h_eq ▸ hk u'

/-- Naming constants from `A ⊆ M` preserves and reflects strong o-minimality. -/
theorem isStronglyOMinimal_withConstants_iff {M : Type w} [LinearOrder M] [L.Structure M]
    [L.OrderedStructure M] (A : Set M) :
    @IsStronglyOMinimal (L[[A]]) _ M _ _ (orderedStructure_withConstants A) ↔
      L.IsStronglyOMinimal M := by
  have : (L[[A]]).OrderedStructure M := orderedStructure_withConstants A
  refine ⟨fun hA ↦ ?_, fun hM ↦ hM.withConstants A⟩
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨fun N _ _ _ _ ↦ isOMinimal_of_isEmpty_completeTheory (M₀ := M) N⟩
  · rw [isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn] at hA ⊢
    intro n φ
    obtain ⟨k, hk⟩ := hA n ((L.lhomWithConstants A).onFormula φ)
    exact ⟨k, fun a ↦ by simpa [LHom.realize_onFormula] using hk a⟩

/-- Every strongly o-minimal densely ordered `L`-structure satisfies uniform finiteness. -/
theorem IsStronglyOMinimal.hasUniformFiniteness {M : Type w} [LinearOrder M] [DenselyOrdered M]
    [L.Structure M] [L.OrderedStructure M] (hM : L.IsStronglyOMinimal M) :
    L.HasUniformFiniteness M := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨fun _ _ ↦ ⟨0, fun _ _ ↦ by simp [eq_empty_of_isEmpty]⟩⟩
  · refine ⟨fun n φ ↦ ?_⟩
    obtain ⟨k, hk⟩ := (isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn.mp hM) n φ
    exact ⟨max k 1, fun a hfin ↦ (hk a).encard_le_max_of_finite hfin⟩

/-- Strongly o-minimal structures have uniformly bounded frontier size on parameter families. -/
theorem IsStronglyOMinimal.exists_frontier_encard_le {M : Type w} [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hM : L.IsStronglyOMinimal M) (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)) :
    ∃ B : ℕ, ∀ a : Fin n → M, (frontier {y : M | φ.Realize (Sum.elim a ![y])}).encard ≤ B := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨0, fun _ ↦ by simp [eq_empty_of_isEmpty]⟩
  · obtain ⟨k, hk⟩ := (isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn.mp hM) n φ
    exact ⟨3 * k, fun a ↦ (hk a).encard_frontier_le⟩

/-- Strongly o-minimal dense structures have uniformly bounded isolated fibers. -/
theorem IsStronglyOMinimal.hasUniformIsolatedFibersIn {M : Type w} [LinearOrder M]
    [DenselyOrdered M] [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hM : L.IsStronglyOMinimal M) (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)) :
    φ.HasUniformIsolatedFibersIn M := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨0, fun _ ↦ by simp [eq_empty_of_isEmpty]⟩
  · obtain ⟨k, hk⟩ := (isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn.mp hM) n φ
    exact ⟨max k 1, fun a ↦ (hk a).encard_isolatedPoints_le⟩
end Compactness
section DLOStrongOMinimalityAndWitnesses
/-- `Language.order.dlo` is strongly o-minimal in every universe. -/
theorem isStronglyOMinimal_dlo : Theory.IsStronglyOMinimal.{0, 0, w} Language.order.dlo := by
  intro N _ _ _ _
  rcases isEmpty_or_nonempty N with _ | _
  · exact ⟨fun s _ ↦ (eq_empty_of_isEmpty s) ▸ .empty⟩
  · have : DenselyOrdered N := Language.order.denselyOrdered_of_dlo N
    have : NoTopOrder N := Language.order.noTopOrder_of_dlo N
    have : NoBotOrder N := Language.order.noBotOrder_of_dlo N
    infer_instance

/-- Every dense linear order without endpoints is strongly o-minimal in `Language.order`. -/
instance instIsStronglyOMinimalOrder (M : Type w) [LinearOrder M] [DenselyOrdered M]
    [NoTopOrder M] [NoBotOrder M]
    [Language.order.Structure M] [Language.order.OrderedStructure M] :
    Language.order.IsStronglyOMinimal M where
  isStronglyOMinimal_completeTheory N _ _ _ _ := by
    have hee : M ≅[Language.order] N := elementarilyEquivalent_iff.mpr fun σ ↦
      (Language.order.realize_iff_of_model_completeTheory M N σ).symm
    exact isStronglyOMinimal_dlo N ((Theory.model_iff _).mpr fun σ hσ ↦
      (hee.realize_sentence σ).mp (Theory.realize_sentence_of_mem Language.order.dlo hσ))

/-- `(ℚ, ≤)` equipped with its canonical `Language.order`-structure is strongly o-minimal. -/
theorem isStronglyOMinimal_rat_order : @IsStronglyOMinimal Language.order _ ℚ _
    (orderStructure ℚ) (orderedStructure_orderStructure ℚ) := by
  let := orderStructure ℚ; infer_instance

private def ratPredSymb : orderWithUnaryPred.Relations 1 :=
  cast (congr_arg (fun L : Language ↦ L.Relations 1) orderWithUnaryPred_def.symm)
    OrderUnaryPredRel.pred

private def ratIntIntervalFormula : orderWithUnaryPred.Formula (Fin 2 ⊕ Fin 1) :=
  Relations.formula₁ ratPredSymb (Term.var (Sum.inr 0)) ⊓
    Term.le (n := 0) (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0))) ⊓
    Term.le (n := 0) (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inl 1)))

private lemma realize_ratIntIntervalFormula_fiber (k : ℕ) :
    let := ratOrderIntPredStructure
    {y : ℚ | ratIntIntervalFormula.Realize (Sum.elim ![(0 : ℚ), (k : ℚ)] ![y])} =
      (Nat.cast : ℕ → ℚ) '' (Finset.range (k + 1) : Set ℕ) := by
  let := ratOrderIntPredStructure
  have := orderedStructure_ratOrderIntPredStructure
  ext y
  have hpred : (Relations.formula₁ ratPredSymb (Term.var (Sum.inr 0))).Realize
      (Sum.elim ![(0 : ℚ), (k : ℚ)] ![y]) ↔ ∃ z : ℤ, (z : ℚ) = y := Formula.realize_rel₁
  have hreal : ratIntIntervalFormula.Realize (Sum.elim ![(0 : ℚ), (k : ℚ)] ![y]) ↔
      ((∃ z : ℤ, (z : ℚ) = y) ∧ (0 : ℚ) ≤ y) ∧ y ≤ (k : ℚ) := by
    rw [ratIntIntervalFormula, Formula.realize_inf, Formula.realize_inf, hpred,
      Formula.Realize, Formula.Realize, Term.realize_le, Term.realize_le]; rfl
  rw [mem_ofPred_eq, hreal, mem_image]
  refine ⟨fun ⟨⟨⟨z, hz⟩, h0⟩, hk⟩ ↦ ?_, fun ⟨n, hn, hny⟩ ↦ ?_⟩
  · subst hz
    have hz0 : 0 ≤ z := by exact_mod_cast h0
    have hzk : z ≤ k := by exact_mod_cast hk
    exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
      by exact_mod_cast Int.toNat_of_nonneg hz0⟩
  · subst hny
    exact ⟨⟨⟨n, by simp⟩, by positivity⟩,
      by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_coe.mp hn))⟩

private lemma encard_natCast_range_succ_not_le (k : ℕ) :
    ¬ ((Nat.cast : ℕ → ℚ) '' (Finset.range (k + 1) : Set ℕ)).encard ≤ k := by
  rw [Set.InjOn.encard_image Nat.cast_injective.injOn, encard_coe_eq_coe_finsetCard,
    Finset.card_range]
  exact not_le_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self k))

private lemma not_hasUniformFiniteFibersIn_ratIntIntervalFormula :
    ¬ @Formula.HasUniformFiniteFibersIn orderWithUnaryPred (Fin 2) ratIntIntervalFormula ℚ
      ratOrderIntPredStructure := by
  let := ratOrderIntPredStructure
  rintro ⟨k, hk⟩
  have hle := hk ![(0 : ℚ), (k : ℚ)]
  rw [realize_ratIntIntervalFormula_fiber k] at hle
  exact encard_natCast_range_succ_not_le k (hle ((Finset.finite_toSet _).image _))

/-- Nontrivial positive witness for `Formula.HasUniformIntervalComplexityIn` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_hasUniformIntervalComplexityIn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : L.Structure M)
      (φ : L.Formula (Fin 1 ⊕ Fin 1)), Nontrivial M ∧ φ.HasUniformIntervalComplexityIn M := by
  let := orderStructure ℚ
  exact ⟨Language.order, ℚ, inferInstance, orderStructure ℚ, ⊤, inferInstance,
    (isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn.mp
      isStronglyOMinimal_rat_order) 1 ⊤⟩

/-- Nontrivial negative witness for `Formula.HasUniformIntervalComplexityIn` on `(ℚ, ≤, ℤ)`. -/
theorem exists_nontrivial_not_hasUniformIntervalComplexityIn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : L.Structure M)
      (φ : L.Formula (Fin 0 ⊕ Fin 1)), Nontrivial M ∧ ¬ φ.HasUniformIntervalComplexityIn M := by
  let := ratOrderIntPredStructure
  let φ : orderWithUnaryPred.Formula (Fin 0 ⊕ Fin 1) :=
    Relations.formula₁ ratPredSymb (Term.var (Sum.inr 0))
  refine ⟨orderWithUnaryPred, ℚ, inferInstance, ratOrderIntPredStructure, φ, inferInstance,
    fun ⟨k, hk⟩ ↦ not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat ?_⟩
  have h_eq : {y : ℚ | φ.Realize (Sum.elim finZeroElim ![y])} = Set.range (Int.cast : ℤ → ℚ) :=
    Set.ext fun _ ↦ Formula.realize_rel₁
  exact h_eq ▸ (hk finZeroElim).isFiniteUnionOfPointsAndIntervals

/-- Nontrivial positive witness for `Formula.HasUniformFiniteFibersIn` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_hasUniformFiniteFibersIn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (φ : L.Formula (Fin 1 ⊕ Fin 1)),
      Nontrivial M ∧ φ.HasUniformFiniteFibersIn M := by
  let := orderStructure ℚ
  exact ⟨Language.order, ℚ, orderStructure ℚ, ⊤, inferInstance,
    isStronglyOMinimal_rat_order.hasUniformFiniteness.hasUniformFiniteFibersIn 1 ⊤⟩

/-- Nontrivial negative witness for `Formula.HasUniformFiniteFibersIn` on `(ℚ, ≤, ℤ)`. -/
theorem exists_nontrivial_not_hasUniformFiniteFibersIn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (φ : L.Formula (Fin 2 ⊕ Fin 1)),
      Nontrivial M ∧ ¬ φ.HasUniformFiniteFibersIn M :=
  ⟨orderWithUnaryPred, ℚ, ratOrderIntPredStructure, ratIntIntervalFormula, inferInstance,
    not_hasUniformFiniteFibersIn_ratIntIntervalFormula⟩

/-- Nontrivial positive witness for `Formula.HasUniformIsolatedFibersIn` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_hasUniformIsolatedFibersIn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : TopologicalSpace M) (_ : L.Structure M)
      (φ : L.Formula (Fin 1 ⊕ Fin 1)), Nontrivial M ∧ φ.HasUniformIsolatedFibersIn M := by
  let := orderStructure ℚ
  exact ⟨Language.order, ℚ, inferInstance, orderStructure ℚ, ⊤, inferInstance,
    isStronglyOMinimal_rat_order.hasUniformIsolatedFibersIn 1 ⊤⟩

/-- Nontrivial negative witness for `Formula.HasUniformIsolatedFibersIn` on `(ℚ, ≤, ℤ)`. -/
theorem exists_nontrivial_not_hasUniformIsolatedFibersIn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : TopologicalSpace M) (_ : L.Structure M)
      (φ : L.Formula (Fin 2 ⊕ Fin 1)), Nontrivial M ∧ ¬ φ.HasUniformIsolatedFibersIn M := by
  let := ratOrderIntPredStructure
  refine ⟨orderWithUnaryPred, ℚ, inferInstance, ratOrderIntPredStructure, ratIntIntervalFormula,
    inferInstance, fun ⟨k, hk⟩ ↦ ?_⟩
  have hle := hk ![(0 : ℚ), (k : ℚ)]
  have h_eq := realize_ratIntIntervalFormula_fiber k
  have hsub : ((Nat.cast : ℕ → ℚ) '' (Finset.range (k + 1) : Set ℕ)) ⊆
      {y : ℚ | ratIntIntervalFormula.Realize (Sum.elim ![(0 : ℚ), (k : ℚ)] ![y]) ∧
        ∃ U : Set ℚ, IsOpen U ∧
          U ∩ {z : ℚ | ratIntIntervalFormula.Realize
            (Sum.elim ![(0 : ℚ), (k : ℚ)] ![z])} = {y}} := by
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨(congr_arg ((n : ℚ) ∈ ·) h_eq).mpr ⟨n, hn, rfl⟩,
      Set.Ioo ((n : ℚ) - 1) ((n : ℚ) + 1), isOpen_Ioo, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨⟨hlow, hhigh⟩, hz⟩
      rw [h_eq] at hz; rcases hz with ⟨m, _, rfl⟩
      have hmn : (n : ℤ) - 1 < (m : ℤ) ∧ (m : ℤ) < (n : ℤ) + 1 :=
        ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
      simp [show m = n by omega]
    · rw [singleton_subset_iff, mem_inter_iff, h_eq]
      exact ⟨⟨by linarith, by linarith⟩, n, hn, rfl⟩
  exact encard_natCast_range_succ_not_le k ((encard_le_encard hsub).trans hle)

/-- Nontrivial positive witness for `FirstOrder.Language.HasUniformFiniteness` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_hasUniformFiniteness :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M),
      Nontrivial M ∧ L.HasUniformFiniteness M :=
  let := orderStructure ℚ
  ⟨Language.order, ℚ, orderStructure ℚ, inferInstance,
    isStronglyOMinimal_rat_order.hasUniformFiniteness⟩

/-- Nontrivial negative witness for `FirstOrder.Language.HasUniformFiniteness` on `(ℚ, ≤, ℤ)`. -/
theorem exists_nontrivial_not_hasUniformFiniteness :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M),
      Nontrivial M ∧ ¬ L.HasUniformFiniteness M :=
  ⟨orderWithUnaryPred, ℚ, ratOrderIntPredStructure, inferInstance, fun h ↦
    not_hasUniformFiniteFibersIn_ratIntIntervalFormula
      (@HasUniformFiniteness.hasUniformFiniteFibersIn _ ℚ ratOrderIntPredStructure h 2 _)⟩

/-- Nontrivial positive witness for `FirstOrder.Language.Theory.IsStronglyOMinimal`. -/
theorem Theory.exists_nontrivial_isStronglyOMinimal :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (T : L.Theory) (M : Type) (_ : LinearOrder M)
      (_ : L.Structure M) (_ : L.OrderedStructure M),
      Nontrivial M ∧ M ⊨ T ∧ Theory.IsStronglyOMinimal.{0, 0, 0} T :=
  let := orderStructure ℚ
  ⟨Language.order, inferInstance, Language.order.dlo, ℚ, inferInstance,
    orderStructure ℚ, inferInstance, inferInstance, inferInstance, isStronglyOMinimal_dlo⟩

/-- Nontrivial negative witness for `FirstOrder.Language.Theory.IsStronglyOMinimal`. -/
theorem Theory.exists_nontrivial_not_isStronglyOMinimal :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (T : L.Theory) (M : Type) (_ : LinearOrder M)
      (_ : L.Structure M) (_ : L.OrderedStructure M),
      Nontrivial M ∧ M ⊨ T ∧ ¬ Theory.IsStronglyOMinimal.{0, 0, 0} T :=
  let := ratOrderIntPredStructure
  ⟨orderWithUnaryPred, inferInstance, orderWithUnaryPred.completeTheory ℚ, ℚ, inferInstance,
    ratOrderIntPredStructure, orderedStructure_ratOrderIntPredStructure, inferInstance,
    inferInstance, fun h ↦ not_isOMinimal_ratOrderIntPred
      (@h ℚ _ ratOrderIntPredStructure orderedStructure_ratOrderIntPredStructure inferInstance)⟩

/-- Nontrivial positive witness for `FirstOrder.Language.IsStronglyOMinimal` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_isStronglyOMinimal :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (M : Type) (_ : LinearOrder M)
      (_ : L.Structure M) (_ : L.OrderedStructure M), Nontrivial M ∧ L.IsStronglyOMinimal M :=
  ⟨Language.order, inferInstance, ℚ, inferInstance, orderStructure ℚ,
    orderedStructure_orderStructure ℚ, inferInstance, isStronglyOMinimal_rat_order⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsStronglyOMinimal` on `(ℚ, ≤, ℤ)`. -/
theorem exists_nontrivial_not_isStronglyOMinimal :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (M : Type) (_ : LinearOrder M)
      (_ : L.Structure M) (_ : L.OrderedStructure M), Nontrivial M ∧ ¬ L.IsStronglyOMinimal M :=
  ⟨orderWithUnaryPred, inferInstance, ℚ, inferInstance, ratOrderIntPredStructure,
    orderedStructure_ratOrderIntPredStructure, inferInstance, fun h ↦
      not_isOMinimal_ratOrderIntPred (@IsStronglyOMinimal.isOMinimal _ _ ℚ _
        ratOrderIntPredStructure orderedStructure_ratOrderIntPredStructure h)⟩
end DLOStrongOMinimalityAndWitnesses
end UniformAndStrongOMinimality
end FirstOrder.Language
