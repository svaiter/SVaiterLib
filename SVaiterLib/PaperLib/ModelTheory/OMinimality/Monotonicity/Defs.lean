/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/Monotonicity/Defs.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/Monotonicity/Defs.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra

import SVaiterLib.PaperLib.ModelTheory.OMinimality.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Monotonicity Partition Predicates and Order-Definability Bridges

Core definitions and basic API for piecewise constant or strictly monotone regimes
(`Set.IsConstOrStrictMonoOn`), finite monotonicity partitions (`Set.IsMonotonicityPartition`), and
continuous monotonicity partitions (`Set.IsContinuousMonotonicityPartition`), together with
non-vacuity witnesses and shared unary definability, dual-order supremum/infimum, and
frontier-disjointness bridges for o-minimal structures.

## Main declarations

- `Set.IsConstOrStrictMonoOn`, `Set.IsMonotonicityPartition`,
  `Set.IsContinuousMonotonicityPartition` and their `_def`/`_iff`, projection, and witness lemmas.
- `FirstOrder.Language.definable₂_graph_iff_definableFun`, `FirstOrder.Language.definable₁_image`,
  `FirstOrder.Language.definable₁_isOpenIntervalOrRay`.
- `FirstOrder.Language.dual_bridge_img_intervals`, `FirstOrder.Language.dual_bridge_lub`,
  `FirstOrder.Language.dual_bridge_glb`,
  `FirstOrder.Language.subset_or_disjoint_of_disjoint_frontier`.
-/

@[expose] public section

namespace Set

section Preorder
variable {M N : Type*} [Preorder M] [Preorder N]

/-- `f : M → N` is *constant or strictly monotone on `I`* if it is constant, strictly increasing,
or strictly decreasing on `I`. -/
def IsConstOrStrictMonoOn (f : M → N) (I : Set M) : Prop :=
  (∃ c : N, ∀ x ∈ I, f x = c) ∨ StrictMonoOn f I ∨ StrictAntiOn f I

/-- Definitional equality for `Set.IsConstOrStrictMonoOn`. -/
lemma isConstOrStrictMonoOn_def (f : M → N) (I : Set M) :
    Set.IsConstOrStrictMonoOn f I =
      ((∃ c : N, ∀ x ∈ I, f x = c) ∨ StrictMonoOn f I ∨ StrictAntiOn f I) := rfl

/-- Characterization of `Set.IsConstOrStrictMonoOn f I` as constant, strictly increasing, or
strictly decreasing on `I`. -/
@[simp, grind =] lemma isConstOrStrictMonoOn_iff {f : M → N} {I : Set M} :
    Set.IsConstOrStrictMonoOn f I ↔
      (∃ c : N, ∀ x ∈ I, f x = c) ∨ StrictMonoOn f I ∨ StrictAntiOn f I := Iff.rfl

/-- A function taking a constant value on `I` satisfies `Set.IsConstOrStrictMonoOn`. -/
theorem IsConstOrStrictMonoOn.const {f : M → N} {I : Set M} {c : N} (h : ∀ x ∈ I, f x = c) :
    Set.IsConstOrStrictMonoOn f I := Or.inl ⟨c, h⟩

/-- A function strictly increasing on `I` satisfies `Set.IsConstOrStrictMonoOn`. -/
theorem IsConstOrStrictMonoOn.strictMonoOn {f : M → N} {I : Set M} (h : StrictMonoOn f I) :
    Set.IsConstOrStrictMonoOn f I := Or.inr (Or.inl h)

/-- A function strictly decreasing on `I` satisfies `Set.IsConstOrStrictMonoOn`. -/
theorem IsConstOrStrictMonoOn.strictAntiOn {f : M → N} {I : Set M} (h : StrictAntiOn f I) :
    Set.IsConstOrStrictMonoOn f I := Or.inr (Or.inr h)

/-- Restriction of `Set.IsConstOrStrictMonoOn` to a subset `J ⊆ I`. -/
theorem IsConstOrStrictMonoOn.mono {f : M → N} {I J : Set M} (h : Set.IsConstOrStrictMonoOn f I)
    (hJI : J ⊆ I) : Set.IsConstOrStrictMonoOn f J := by
  rcases isConstOrStrictMonoOn_iff.mp h with ⟨c, hc⟩ | hmono | hanti
  exacts [.const fun x hx ↦ hc x (hJI hx), .strictMonoOn (hmono.mono hJI),
    .strictAntiOn (hanti.mono hJI)]

end Preorder

section PartialOrder
variable {M N : Type*} [PartialOrder M] [Preorder N]

/-- Any function satisfying `Set.IsConstOrStrictMonoOn f I` is monotone or antitone on `I`. -/
theorem IsConstOrStrictMonoOn.monotoneOn_or_antitoneOn {f : M → N} {I : Set M}
    (h : Set.IsConstOrStrictMonoOn f I) : MonotoneOn f I ∨ AntitoneOn f I := by
  rcases isConstOrStrictMonoOn_iff.mp h with ⟨c, hc⟩ | hmono | hanti
  exacts [Or.inl fun x hx y hy _ ↦ by rw [hc x hx, hc y hy], Or.inl hmono.monotoneOn,
    Or.inr hanti.antitoneOn]

end PartialOrder

section LinearOrder
variable {M N : Type*} [LinearOrder M] [Preorder N]

/-- A *monotonicity partition* of `U ⊆ M` for `f : M → N` consists of finite `P ⊆ U` and a finite
pairwise disjoint family `𝒥` of nonempty open intervals or rays in `U \ P` covering `U` on each of
which `f` is constant or strictly monotone. -/
def IsMonotonicityPartition (f : M → N) (U P : Set M) (𝒥 : Set (Set M)) : Prop :=
  P ⊆ U ∧ P.Finite ∧ 𝒥.Finite ∧ 𝒥.PairwiseDisjoint id ∧
    (∀ J ∈ 𝒥, J.Nonempty ∧ J.IsOpenIntervalOrRay ∧ Disjoint J P) ∧
    U = P ∪ ⋃₀ 𝒥 ∧ ∀ J ∈ 𝒥, Set.IsConstOrStrictMonoOn f J

/-- Definitional equality for `Set.IsMonotonicityPartition`. -/
lemma isMonotonicityPartition_def (f : M → N) (U P : Set M) (𝒥 : Set (Set M)) :
    Set.IsMonotonicityPartition f U P 𝒥 =
      (P ⊆ U ∧ P.Finite ∧ 𝒥.Finite ∧ 𝒥.PairwiseDisjoint id ∧
        (∀ J ∈ 𝒥, J.Nonempty ∧ J.IsOpenIntervalOrRay ∧ Disjoint J P) ∧
        U = P ∪ ⋃₀ 𝒥 ∧ ∀ J ∈ 𝒥, Set.IsConstOrStrictMonoOn f J) := rfl

/-- Expanded conjunction characterizing `Set.IsMonotonicityPartition f U P 𝒥`. -/
lemma isMonotonicityPartition_iff {f : M → N} {U P : Set M} {𝒥 : Set (Set M)} :
    Set.IsMonotonicityPartition f U P 𝒥 ↔
      P ⊆ U ∧ P.Finite ∧ 𝒥.Finite ∧ 𝒥.PairwiseDisjoint id ∧
        (∀ J ∈ 𝒥, J.Nonempty ∧ J.IsOpenIntervalOrRay ∧ Disjoint J P) ∧
        U = P ∪ ⋃₀ 𝒥 ∧ ∀ J ∈ 𝒥, Set.IsConstOrStrictMonoOn f J := Iff.rfl

/-- The finite exceptional set `P` of a monotonicity partition lies in `U`. -/
theorem IsMonotonicityPartition.subset {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) : P ⊆ U := h.1

/-- The exceptional point set `P` of a monotonicity partition is finite. -/
theorem IsMonotonicityPartition.finite_points {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) : P.Finite := h.2.1

/-- The interval family `𝒥` of a monotonicity partition is finite. -/
theorem IsMonotonicityPartition.finite_intervals {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) : 𝒥.Finite := h.2.2.1

/-- Distinct pieces in `𝒥` of a monotonicity partition are disjoint. -/
theorem IsMonotonicityPartition.pairwiseDisjoint {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) : 𝒥.PairwiseDisjoint id := h.2.2.2.1

/-- Every interval `J ∈ 𝒥` of a monotonicity partition is nonempty. -/
theorem IsMonotonicityPartition.nonempty_of_mem {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) {J : Set M} (hJ : J ∈ 𝒥) : J.Nonempty :=
  (h.2.2.2.2.1 J hJ).1

/-- Every piece `J ∈ 𝒥` of a monotonicity partition is an open interval or ray. -/
theorem IsMonotonicityPartition.isOpenIntervalOrRay_of_mem {f : M → N} {U P : Set M}
    {𝒥 : Set (Set M)} (h : Set.IsMonotonicityPartition f U P 𝒥) {J : Set M} (hJ : J ∈ 𝒥) :
    J.IsOpenIntervalOrRay := (h.2.2.2.2.1 J hJ).2.1

/-- Every piece `J ∈ 𝒥` of a monotonicity partition is disjoint from `P`. -/
theorem IsMonotonicityPartition.disjoint_of_mem {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) {J : Set M} (hJ : J ∈ 𝒥) : Disjoint J P :=
  (h.2.2.2.2.1 J hJ).2.2

/-- Union decomposition `U = P ∪ ⋃₀ 𝒥` of a monotonicity partition. -/
theorem IsMonotonicityPartition.eq_union {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) : U = P ∪ ⋃₀ 𝒥 := h.2.2.2.2.2.1

/-- Every piece `J ∈ 𝒥` of a monotonicity partition is contained in `U`. -/
theorem IsMonotonicityPartition.subset_of_mem {f : M → N} {U P : Set M} {𝒥 : Set (Set M)}
    (h : Set.IsMonotonicityPartition f U P 𝒥) {J : Set M} (hJ : J ∈ 𝒥) : J ⊆ U :=
  h.eq_union ▸ (subset_sUnion_of_mem hJ).trans subset_union_right

/-- On every piece `J ∈ 𝒥` of a monotonicity partition, `f` is constant or strictly monotone. -/
theorem IsMonotonicityPartition.isConstOrStrictMonoOn_of_mem {f : M → N} {U P : Set M}
    {𝒥 : Set (Set M)} (h : Set.IsMonotonicityPartition f U P 𝒥) {J : Set M} (hJ : J ∈ 𝒥) :
    Set.IsConstOrStrictMonoOn f J := h.2.2.2.2.2.2 J hJ

end LinearOrder

section ContinuousPartition
variable {M N : Type*} [LinearOrder M] [TopologicalSpace M] [Preorder N] [TopologicalSpace N]

/-- A *continuous monotonicity partition* of `U ⊆ M` for `f : M → N` is a monotonicity partition
`(P, 𝒥)` such that `f` is continuous on every piece `J ∈ 𝒥`. -/
def IsContinuousMonotonicityPartition (f : M → N) (U P : Set M) (𝒥 : Set (Set M)) : Prop :=
  Set.IsMonotonicityPartition f U P 𝒥 ∧ ∀ J ∈ 𝒥, ContinuousOn f J

/-- Definitional equality for `Set.IsContinuousMonotonicityPartition`. -/
lemma isContinuousMonotonicityPartition_def (f : M → N) (U P : Set M) (𝒥 : Set (Set M)) :
    Set.IsContinuousMonotonicityPartition f U P 𝒥 =
      (Set.IsMonotonicityPartition f U P 𝒥 ∧ ∀ J ∈ 𝒥, ContinuousOn f J) := rfl

/-- Characterization of `Set.IsContinuousMonotonicityPartition f U P 𝒥` as a monotonicity partition
whose interval pieces carry continuous restrictions of `f`. -/
lemma isContinuousMonotonicityPartition_iff {f : M → N} {U P : Set M}
    {𝒥 : Set (Set M)} : Set.IsContinuousMonotonicityPartition f U P 𝒥 ↔
      Set.IsMonotonicityPartition f U P 𝒥 ∧ ∀ J ∈ 𝒥, ContinuousOn f J := Iff.rfl

/-- Underlying monotonicity partition of a continuous monotonicity partition. -/
theorem IsContinuousMonotonicityPartition.isMonotonicityPartition {f : M → N} {U P : Set M}
    {𝒥 : Set (Set M)} (h : Set.IsContinuousMonotonicityPartition f U P 𝒥) :
    Set.IsMonotonicityPartition f U P 𝒥 := h.1

/-- Continuity of `f` on every piece `J ∈ 𝒥` of a continuous monotonicity partition. -/
theorem IsContinuousMonotonicityPartition.continuousOn_of_mem {f : M → N} {U P : Set M}
    {𝒥 : Set (Set M)} (h : Set.IsContinuousMonotonicityPartition f U P 𝒥) {J : Set M}
    (hJ : J ∈ 𝒥) : ContinuousOn f J := h.2 J hJ

end ContinuousPartition

section Witnesses

private lemma not_isConstOrStrictMonoOn_sq_rat :
    ¬ Set.IsConstOrStrictMonoOn (fun x : ℚ ↦ x ^ 2) Set.univ := by
  rintro (⟨c, hc⟩ | hmono | hanti)
  · have h0 := hc 0 trivial; have h1 := hc 1 trivial; norm_num at h0 h1; linarith
  · have h := hmono (mem_univ (-1 : ℚ)) (mem_univ (0 : ℚ)) (by norm_num); norm_num at h
  · have h := hanti (mem_univ (0 : ℚ)) (mem_univ (1 : ℚ)) (by norm_num); norm_num at h

private lemma isMonotonicityPartition_univ_of_strictMono {M : Type*} [LinearOrder M] [Nonempty M]
    {f : M → M} (hf : StrictMono f) : Set.IsMonotonicityPartition f Set.univ ∅ {Set.univ} :=
  ⟨empty_subset _, finite_empty, finite_singleton _, pairwiseDisjoint_singleton _ _,
    fun _ hJ ↦ hJ.symm ▸ ⟨univ_nonempty, .univ, disjoint_empty _⟩, by simp,
    fun _ hJ ↦ hJ.symm ▸ .strictMonoOn (hf.strictMonoOn Set.univ)⟩

/-- Nontrivial positive witness for `Set.IsConstOrStrictMonoOn` on `ℚ`. -/
theorem exists_nontrivial_isConstOrStrictMonoOn :
    ∃ (M : Type) (_ : LinearOrder M) (f : M → M) (I : Set M),
      Nontrivial M ∧ I.Nonempty ∧ Set.IsConstOrStrictMonoOn f I :=
  ⟨ℚ, inferInstance, id, Set.univ, inferInstance, ⟨0, trivial⟩,
    .strictMonoOn (strictMono_id.strictMonoOn Set.univ)⟩

/-- Nontrivial negative witness for `Set.IsConstOrStrictMonoOn` on `ℚ`. -/
theorem exists_nontrivial_not_isConstOrStrictMonoOn :
    ∃ (M : Type) (_ : LinearOrder M) (f : M → M) (I : Set M),
      Nontrivial M ∧ ¬ Set.IsConstOrStrictMonoOn f I :=
  ⟨ℚ, inferInstance, fun x ↦ x ^ 2, Set.univ, inferInstance, not_isConstOrStrictMonoOn_sq_rat⟩

/-- Nontrivial positive witness for `Set.IsMonotonicityPartition` on `ℚ`. -/
theorem exists_nontrivial_isMonotonicityPartition :
    ∃ (M : Type) (_ : LinearOrder M) (f : M → M) (U P : Set M) (𝒥 : Set (Set M)),
      Nontrivial M ∧ U.IsOpenIntervalOrRay ∧ U.Nonempty ∧ Set.IsMonotonicityPartition f U P 𝒥 :=
  ⟨ℚ, inferInstance, id, Set.univ, ∅, {Set.univ}, inferInstance, .univ, ⟨0, trivial⟩,
    isMonotonicityPartition_univ_of_strictMono strictMono_id⟩

/-- Nontrivial negative witness for `Set.IsMonotonicityPartition` on `ℚ`. -/
theorem exists_nontrivial_not_isMonotonicityPartition :
    ∃ (M : Type) (_ : LinearOrder M) (f : M → M) (U P : Set M) (𝒥 : Set (Set M)),
      Nontrivial M ∧ U.IsOpenIntervalOrRay ∧ ¬ Set.IsMonotonicityPartition f U P 𝒥 :=
  ⟨ℚ, inferInstance, fun x ↦ x ^ 2, Set.univ, ∅, {Set.univ}, inferInstance, .univ,
    fun h ↦ not_isConstOrStrictMonoOn_sq_rat (h.isConstOrStrictMonoOn_of_mem rfl)⟩

/-- Nontrivial positive witness for `Set.IsContinuousMonotonicityPartition` on `ℚ`. -/
theorem exists_nontrivial_isContinuousMonotonicityPartition :
    ∃ (M : Type) (_ : LinearOrder M) (_ : TopologicalSpace M) (_ : OrderTopology M)
      (f : M → M) (U P : Set M) (𝒥 : Set (Set M)),
      Nontrivial M ∧ U.IsOpenIntervalOrRay ∧ U.Nonempty ∧
        Set.IsContinuousMonotonicityPartition f U P 𝒥 :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, id, Set.univ, ∅, {Set.univ}, inferInstance,
    .univ, ⟨0, trivial⟩, isMonotonicityPartition_univ_of_strictMono strictMono_id,
    fun _ hJ ↦ hJ.symm ▸ continuousOn_id⟩

/-- Nontrivial negative witness for `Set.IsContinuousMonotonicityPartition` on `ℚ`. -/
theorem exists_nontrivial_not_isContinuousMonotonicityPartition :
    ∃ (M : Type) (_ : LinearOrder M) (_ : TopologicalSpace M) (_ : OrderTopology M)
      (f : M → M) (U P : Set M) (𝒥 : Set (Set M)),
      Nontrivial M ∧ Set.IsMonotonicityPartition f U P 𝒥 ∧
        ¬ Set.IsContinuousMonotonicityPartition f U P 𝒥 := by
  let f : ℚ → ℚ := fun x ↦ if x < 0 then x else x + 1
  have hf : StrictMono f := fun x y hxy ↦ by dsimp [f]; split_ifs with hx hy hy <;> linarith
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, f, Set.univ, ∅, {Set.univ}, inferInstance,
    isMonotonicityPartition_univ_of_strictMono hf, fun hcont ↦ ?_⟩
  have hc0 : ContinuousAt f 0 :=
    (hcont.continuousOn_of_mem rfl).continuousAt (isOpen_univ.mem_nhds trivial)
  obtain ⟨a, _, ⟨ha, _⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc0.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num [f] : (1 / 2 : ℚ) < f 0)))
  have hval : (1 / 2 : ℚ) < f (a / 2) := hab ⟨by linarith, by linarith⟩
  have hneg : a / 2 < 0 := by linarith
  simp only [f, hneg, ↓reduceIte] at hval; linarith

end Witnesses

end Set

namespace FirstOrder.Language

open FirstOrder Structure Set

section DefinabilityBridge
variable {L : Language} {M : Type*} [L.Structure M]

/-- Equivalence between `A.Definable₂ L f.graph` and unary `A.DefinableFun L` for `f : M → M`. -/
theorem definable₂_graph_iff_definableFun {A : Set M} {f : M → M} :
    A.Definable₂ L f.graph ↔ A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0)) := by
  constructor <;> intro h
  · have heq : Function.tupleGraph (fun v : Fin 1 → M ↦ f (v 0)) =
        (fun g : Option (Fin 1) → M ↦ g ∘ (![some 0, none] : Fin 2 → Option (Fin 1))) ⁻¹'
          {x : Fin 2 → M | (x 0, x 1) ∈ f.graph} := by ext w; simp [Function.tupleGraph]
    rw [Set.DefinableFun, heq]; exact h.preimage_comp _
  · have heq : {x : Fin 2 → M | (x 0, x 1) ∈ f.graph} =
        (fun g : Fin 2 → M ↦ g ∘ fun o : Option (Fin 1) ↦ o.elim 1 (fun _ ↦ 0)) ⁻¹'
          Function.tupleGraph (fun v : Fin 1 → M ↦ f (v 0)) := by ext x; simp [Function.tupleGraph]
    rw [Set.Definable₂, heq]; exact h.preimage_comp _

/-- The image `f '' S` of an `A`-definable unary set `S` under an `A`-definable unary function
`f : M → M` is `A`-definable. -/
theorem definable₁_image {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {S : Set M} (hS : A.Definable₁ L S) :
    A.Definable₁ L (f '' S) := by
  have hmem : A.Definable L {w : Fin 1 ⊕ Fin 1 → M | w (Sum.inr 0) ∈ S} :=
    hS.preimage_map (F := fun w (_ : Fin 1) ↦ w (Sum.inr 0)) (fun _ ↦ Set.DefinableFun.proj L)
  have heq : A.Definable L {w : Fin 1 ⊕ Fin 1 → M | f (w (Sum.inr 0)) = w (Sum.inl 0)} :=
    (hf.comp (g := fun w (_ : Fin 1) ↦ w (Sum.inr 0)) (fun _ ↦ Set.DefinableFun.proj L)).ofPred_eq
      (Set.DefinableFun.proj L)
  have hex : A.Definable L {v : Fin 1 → M | ∃ x : M, x ∈ S ∧ f x = v 0} := by
    convert (hmem.inter heq).exists_of_finite using 1
    ext v; exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
  exact hex

end DefinabilityBridge

section OrderedDefinabilityBridge
variable {L : Language} {M : Type*} [LinearOrder M] [L.Structure M] [L.IsOrdered]
  [L.OrderedStructure M]

/-- Every open interval or ray in a linearly ordered `L`-structure is `M`-definable. -/
theorem definable₁_isOpenIntervalOrRay {I : Set M} (hI : I.IsOpenIntervalOrRay) :
    (Set.univ : Set M).Definable₁ L I := by
  rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact definable_empty
  · exact definable_univ
  · exact (Set.DefinableFun.proj L (i := (0 : Fin 1))).definable_lt
      (L.definableFun_const _ (mem_univ b))
  · exact (L.definableFun_const _ (mem_univ a)).definable_lt
      (Set.DefinableFun.proj L (i := (0 : Fin 1)))
  · have h₁ : (Set.univ : Set M).Definable₁ L (Set.Ioi a) :=
      (L.definableFun_const _ (mem_univ a)).definable_lt
        (Set.DefinableFun.proj L (i := (0 : Fin 1)))
    have h₂ : (Set.univ : Set M).Definable₁ L (Set.Iio b) :=
      (Set.DefinableFun.proj L (i := (0 : Fin 1))).definable_lt
        (L.definableFun_const _ (mem_univ b))
    exact h₁.inter h₂

end OrderedDefinabilityBridge

section OrderAndDualHelpers

/-- Pushing a finite union of points and intervals across an order-preserving or order-reversing
bijection `e : N ≃ M` preserves `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem dual_bridge_img_intervals {M N : Type*} [LinearOrder M] [LinearOrder N] (e : N ≃ M)
    (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u) {T : Set M}
    (hT : T.IsFiniteUnionOfPointsAndIntervals) :
    (e.symm '' T).IsFiniteUnionOfPointsAndIntervals := by
  rcases he with h | h
  · exact OrderIso.isFiniteUnionOfPointsAndIntervals_image
      ⟨e.symm, fun {a b} ↦ by rw [h, e.apply_symm_apply, e.apply_symm_apply]⟩ hT
  · let eo : Mᵒᵈ ≃o N := ⟨OrderDual.ofDual.trans e.symm, fun {a b} ↦ by
      dsimp; rw [h, e.apply_symm_apply, e.apply_symm_apply]; rfl⟩
    have heq : e.symm '' T = eo '' (OrderDual.ofDual ⁻¹' T : Set Mᵒᵈ) := by
      ext y; simp [eo, Equiv.trans_apply, e.symm_apply_eq]
    exact heq ▸ eo.isFiniteUnionOfPointsAndIntervals_image
      (isFiniteUnionOfPointsAndIntervals_preimage_ofDual_iff.mpr hT)

section DenselyOrderedHelpers
variable {M : Type*} [LinearOrder M] [DenselyOrdered M]

/-- In a densely ordered o-minimal structure, pulling back a nonempty `M`-definable set across an
order-preserving or order-reversing bijection `e : N ≃ M` admits a least upper bound whenever it is
bounded above. -/
theorem dual_bridge_lub {L : Language} {N : Type*} [LinearOrder N] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] (e : N ≃ M)
    (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u) {T : Set M}
    (hT : (Set.univ : Set M).Definable₁ L T) (hne : T.Nonempty) (hbdd : BddAbove (e.symm '' T)) :
    ∃ q : N, IsLUB (e.symm '' T) q := by
  obtain ⟨b₀, hb₀⟩ := hbdd
  rcases he with h | h
  · obtain ⟨q, hq⟩ := exists_isLUB_of_definable₁ hT hne
      ⟨e b₀, fun t ht ↦ by simpa [h] using hb₀ ⟨t, ht, rfl⟩⟩
    exact ⟨e.symm q, by rintro _ ⟨t, ht, rfl⟩; simpa [h] using hq.1 ht, fun u hu ↦ by
      rw [h, e.apply_symm_apply]; exact hq.2 fun t ht ↦ by simpa [h] using hu ⟨t, ht, rfl⟩⟩
  · obtain ⟨q, hq⟩ := exists_isGLB_of_definable₁ hT hne
      ⟨e b₀, fun t ht ↦ by simpa [h] using hb₀ ⟨t, ht, rfl⟩⟩
    exact ⟨e.symm q, by rintro _ ⟨t, ht, rfl⟩; simpa [h] using hq.1 ht, fun u hu ↦ by
      rw [h, e.apply_symm_apply]; exact hq.2 fun t ht ↦ by simpa [h] using hu ⟨t, ht, rfl⟩⟩

/-- In a densely ordered o-minimal structure, pulling back a nonempty `M`-definable set across an
order-preserving or order-reversing bijection `e : N ≃ M` admits a greatest lower bound whenever it
is bounded below. -/
theorem dual_bridge_glb {L : Language} {N : Type*} [LinearOrder N] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] (e : N ≃ M)
    (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u) {T : Set M}
    (hT : (Set.univ : Set M).Definable₁ L T) (hne : T.Nonempty) (hbdd : BddBelow (e.symm '' T)) :
    ∃ q : N, IsGLB (e.symm '' T) q := by
  obtain ⟨b₀, hb₀⟩ := hbdd
  obtain ⟨q, hq⟩ := @dual_bridge_lub M _ _ L Nᵒᵈ (OrderDual.instLinearOrder N) _ _ _ _
    (OrderDual.ofDual.trans e) (he.symm.imp (fun h u v ↦ h v u) fun h u v ↦ h v u) T hT hne
    ⟨OrderDual.toDual b₀, by rintro _ ⟨t, ht, rfl⟩; exact hb₀ ⟨t, ht, rfl⟩⟩
  refine ⟨OrderDual.ofDual q, by rintro _ ⟨t, ht, rfl⟩; exact hq.1 ⟨t, ht, rfl⟩, fun u hu ↦ ?_⟩
  exact hq.2 (show OrderDual.toDual u ∈ _ from fun _ hy ↦ by
    rcases hy with ⟨t, ht, rfl⟩; exact hu ⟨t, ht, rfl⟩)

end DenselyOrderedHelpers

/-- In a densely ordered o-minimal structure with its order topology, any open interval or ray
disjoint from `frontier S` for an `M`-definable `S` is either contained in `S` or disjoint from
`S`. -/
theorem subset_or_disjoint_of_disjoint_frontier {L : Language} {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.IsOrdered]
    [L.OrderedStructure M] [L.IsOMinimal M] {J S : Set M} (hJ : J.IsOpenIntervalOrRay)
    (hS : (Set.univ : Set M).Definable₁ L S) (hdisj : Disjoint J (frontier S)) :
    J ⊆ S ∨ Disjoint J S := by
  by_contra! hboth
  obtain ⟨⟨x, hxJ, hxS⟩, y, hyJ, hyS⟩ := not_subset.mp hboth.1, not_disjoint_iff.mp hboth.2
  have hIcc_J : Set.Icc (min x y) (max x y) ⊆ J := hJ.ordConnected.out
    (min_rec' (· ∈ J) hxJ hyJ) (max_rec' (· ∈ J) hxJ hyJ)
  have hIcc_def := L.definable₁_Icc_of_mem (mem_univ (min x y)) (mem_univ (max x y))
  have hmem_int : ∀ {z : M} {T : Set M}, z ∈ J → Disjoint J (frontier T) → z ∈ T →
      z ∈ interior T := fun hzJ hd hzT ↦
    by_contra fun hn ↦ disjoint_left.mp hd hzJ ⟨subset_closure hzT, hn⟩
  have hpre : ∀ W : Set M,
      ((Subtype.val : Set.Icc (min x y) (max x y) → M) ⁻¹' (W ∩ Set.Icc (min x y) (max x y))) =
        Subtype.val ⁻¹' W := fun W ↦ Set.ext fun z ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, z.2⟩⟩
  have hSc : (Set.univ : Set M).Definable₁ L Sᶜ := hS.compl
  refine not_exists_definable₁_open_partition_Icc (L := L) min_le_max
    ⟨interior S ∩ Set.Icc (min x y) (max x y), interior Sᶜ ∩ Set.Icc (min x y) (max x y),
      (definable₁_interior hS).inter hIcc_def,
      (definable₁_interior hSc).inter hIcc_def,
      inter_subset_right, inter_subset_right,
      ⟨y, hmem_int hyJ hdisj hyS, min_le_right x y, le_max_right x y⟩,
      ⟨x, hmem_int hxJ (frontier_compl S ▸ hdisj) hxS, min_le_left x y, le_max_left x y⟩,
      disjoint_left.mpr fun _ hzU hzV ↦ (interior_subset hzV.1) (interior_subset hzU.1), ?_,
      (hpre (interior S)).symm ▸ isOpen_interior.preimage continuous_subtype_val,
      (hpre (interior Sᶜ)).symm ▸ isOpen_interior.preimage continuous_subtype_val⟩
  ext z; exact ⟨fun hz ↦ (em (z ∈ S)).elim (fun hzS ↦ Or.inl ⟨hmem_int (hIcc_J hz) hdisj hzS, hz⟩)
    fun hzS ↦ Or.inr ⟨hmem_int (hIcc_J hz) (frontier_compl S ▸ hdisj) hzS, hz⟩,
    fun h ↦ h.elim And.right And.right⟩

end OrderAndDualHelpers

end FirstOrder.Language
