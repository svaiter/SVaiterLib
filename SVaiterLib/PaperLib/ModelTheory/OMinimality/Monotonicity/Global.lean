/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/Monotonicity/Global.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/Monotonicity/Global.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Defs

import SVaiterLib.PaperLib.ModelTheory.OMinimality.Basic
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Local
import Mathlib.Topology.Instances.Rat

/-!
# The Knight–Pillay–Steinhorn Monotonicity and Continuity Theorem

Global monotonicity and continuous monotonicity partitions on open intervals and rays, finiteness
of jump discontinuities for monotone, antitone, and arbitrary unary definable functions on densely
ordered o-minimal structures, and the rational step-function witness.

## Main declarations

- `FirstOrder.Language.finite_not_continuousWithinAt_of_monotoneOn_definableFun`,
  `FirstOrder.Language.finite_not_continuousWithinAt_of_monotoneOn`,
  `FirstOrder.Language.finite_not_continuousAt_on_of_monotoneOn`,
  `FirstOrder.Language.finite_not_continuousWithinAt_of_antitoneOn_definableFun`,
  `FirstOrder.Language.finite_not_continuousWithinAt_of_antitoneOn`,
  `FirstOrder.Language.finite_not_continuousAt_on_of_antitoneOn`.
- `FirstOrder.Language.exists_isContinuousMonotonicityPartition_of_definableFun`,
  `FirstOrder.Language.exists_isContinuousMonotonicityPartition`,
  `FirstOrder.Language.exists_isContinuousMonotonicityPartition_univ`,
  `FirstOrder.Language.exists_isContinuousMonotonicityPartition_Ioo`,
  `FirstOrder.Language.finite_not_continuousAt_of_definableFun`,
  `FirstOrder.Language.finite_not_continuousAt_of_definable₂_graph`.
- `FirstOrder.Language.exists_isMonotonicityPartition_of_definableFun`,
  `FirstOrder.Language.exists_isMonotonicityPartition`,
  `FirstOrder.Language.exists_isMonotonicityPartition_univ`,
  `FirstOrder.Language.exists_isMonotonicityPartition_Ioo`.
- `FirstOrder.Language.ratStepFun`, `FirstOrder.Language.definable₂_graph_ratStepFun`,
  `FirstOrder.Language.exists_nontrivial_definable_discontinuous_step_fun`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section GlobalHelpers

private lemma definable_congr {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {s t : Set (α → M)} (hs : A.Definable L s) (h : ∀ v, v ∈ s ↔ v ∈ t) : A.Definable L t :=
  (Set.ext h) ▸ hs

private lemma def₁_of_def {L : Language} {M : Type*} [L.Structure M] {A : Set M} {P : M → Prop}
    (h : A.Definable L {v : Fin 1 → M | P (v 0)}) : A.Definable₁ L {x : M | P x} := h

private lemma def_and {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P Q : (α → M) → Prop} (hP : A.Definable L {v | P v}) (hQ : A.Definable L {v | Q v}) :
    A.Definable L {v | P v ∧ Q v} := hP.inter hQ

private lemma def_imp {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P Q : (α → M) → Prop} (hP : A.Definable L {v | P v}) (hQ : A.Definable L {v | Q v}) :
    A.Definable L {v | P v → Q v} := definable_congr (hP.himp hQ) fun _ ↦ Iff.rfl

private lemma def₁_inter {L : Language} {M : Type*} [L.Structure M] {A S₁ S₂ : Set M}
    (h₁ : A.Definable₁ L S₁) (h₂ : A.Definable₁ L S₂) : A.Definable₁ L (S₁ ∩ S₂) := h₁.inter h₂

private lemma def₁_union {L : Language} {M : Type*} [L.Structure M] {A S₁ S₂ : Set M}
    (h₁ : A.Definable₁ L S₁) (h₂ : A.Definable₁ L S₂) : A.Definable₁ L (S₁ ∪ S₂) := h₁.union h₂

private lemma def₁_sdiff {L : Language} {M : Type*} [L.Structure M] {A S₁ S₂ : Set M}
    (h₁ : A.Definable₁ L S₁) (h₂ : A.Definable₁ L S₂) : A.Definable₁ L (S₁ \ S₂) := h₁.sdiff h₂

private lemma defProj {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*} (i : α) :
    A.DefinableFun L (fun v : α → M ↦ v i) := Set.DefinableFun.proj L

private lemma definableFun_comp₁ {L : Language} {M : Type*} [L.Structure M] {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {α : Type*} {g : (α → M) → M}
    (hg : A.DefinableFun L g) : A.DefinableFun L (fun v : α → M ↦ f (g v)) :=
  hf.comp (g := fun v (_ : Fin 1) ↦ g v) (fun _ ↦ hg)

private lemma definable_mem_of_definable₁ {L : Language} {M : Type*} [L.Structure M] {A S : Set M}
    (hS : A.Definable₁ L S) {α : Type*} {g : (α → M) → M} (hg : A.DefinableFun L g) :
    A.Definable L {v : α → M | g v ∈ S} :=
  hS.preimage_map (F := fun v (_ : Fin 1) ↦ g v) (fun _ ↦ hg)

private lemma definable_exists₁ {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P : (α → M) → M → Prop}
    (hP : A.Definable L {w : α ⊕ Fin 1 → M | P (w ∘ Sum.inl) (w (Sum.inr 0))}) :
    A.Definable L {v : α → M | ∃ y : M, P v y} :=
  definable_congr hP.exists_of_finite fun _ ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, hy⟩⟩

private lemma definable_exists₂ {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P : (α → M) → M → M → Prop}
    (hP : A.Definable L {w : (α ⊕ Fin 1) ⊕ Fin 1 → M |
      P ((w ∘ Sum.inl) ∘ Sum.inl) (w (Sum.inl (Sum.inr 0))) (w (Sum.inr 0))}) :
    A.Definable L {v : α → M | ∃ a b : M, P v a b} :=
  definable_exists₁ (P := fun v a ↦ ∃ b : M, P v a b)
    (definable_exists₁ (P := fun u b ↦ P (u ∘ Sum.inl) (u (Sum.inr 0)) b) hP)

private lemma definable_forall₁ {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P : (α → M) → M → Prop}
    (hP : A.Definable L {w : α ⊕ Fin 1 → M | P (w ∘ Sum.inl) (w (Sum.inr 0))}) :
    A.Definable L {v : α → M | ∀ y : M, P v y} :=
  definable_congr hP.forall_of_finite fun _ ↦ ⟨fun h y ↦ h (fun _ ↦ y), fun h u ↦ h (u 0)⟩

private lemma definable₁_local_regime {L : Language} {M : Type*} [LinearOrder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] {W : Set M} (hW : (Set.univ : Set M).Definable₁ L W)
    {Q : M → M → M → Prop}
    (hQ : (Set.univ : Set M).Definable L {q : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → M |
      Q (q (Sum.inl (Sum.inl 0))) (q (Sum.inl (Sum.inr 0))) (q (Sum.inr 0))}) :
    (Set.univ : Set M).Definable₁ L (W ∩ {x : M | ∃ a b : M,
      (a < x ∧ x < b ∧ Set.Ioo a b ⊆ W) ∧ Q x a b}) := by
  let α3 := (Fin 1 ⊕ Fin 1) ⊕ Fin 1
  have hsubW : (Set.univ : Set M).Definable L
      {q : α3 → M | Set.Ioo (q (Sum.inl (Sum.inr 0))) (q (Sum.inr 0)) ⊆ W} :=
    definable_forall₁ <| def_imp
      (def_and (definable_lt_coords (L := L) Set.univ (α := α3 ⊕ Fin 1)
          (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
        (definable_lt_coords (L := L) Set.univ (α := α3 ⊕ Fin 1)
          (Sum.inr 0) (Sum.inl (Sum.inr 0))))
      (definable_mem_of_definable₁ hW (defProj (Sum.inr 0)))
  have hab := def_and
    (definable_lt_coords (L := L) Set.univ (α := α3) (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0)))
    (def_and (definable_lt_coords (L := L) Set.univ (α := α3) (Sum.inl (Sum.inl 0)) (Sum.inr 0))
      hsubW)
  exact def₁_inter hW (def₁_of_def (definable_exists₂ (def_and hab hQ)))

private lemma definable₁_local_const_locus {L : Language} {M : Type*} [LinearOrder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {W : Set M}
    (hW : (Set.univ : Set M).Definable₁ L W) {h : M → M}
    (hh : (Set.univ : Set M).DefinableFun L (fun v : Fin 1 → M ↦ h (v 0))) :
    (Set.univ : Set M).Definable₁ L (W ∩ {x : M | ∃ a b : M,
      (a < x ∧ x < b ∧ Set.Ioo a b ⊆ W) ∧ ∀ z ∈ Set.Ioo a b, h z = h x}) :=
  definable₁_local_regime hW <| definable_forall₁ <| def_imp
    (def_and (definable_lt_coords (L := L) Set.univ (α := ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
        (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
      (definable_lt_coords (L := L) Set.univ (α := ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
        (Sum.inr 0) (Sum.inl (Sum.inr 0))))
    ((definableFun_comp₁ hh (defProj (Sum.inr 0))).ofPred_eq
      (definableFun_comp₁ hh (defProj (Sum.inl (Sum.inl (Sum.inl 0))))))

private lemma eq_of_local_const_isOpenIntervalOrRay {L : Language} {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    {h : M → M} (hh : (Set.univ : Set M).DefinableFun L (fun v : Fin 1 → M ↦ h (v 0)))
    {J : Set M} (hJ : J.IsOpenIntervalOrRay)
    (hloc : ∀ x ∈ J, ∃ a₀ b₀ : M, a₀ < x ∧ x < b₀ ∧ ∀ w ∈ J ∩ Set.Ioo a₀ b₀, h w = h x)
    {w₁ w₂ : M} (hw₁ : w₁ ∈ J) (hw₂ : w₂ ∈ J) : h w₁ = h w₂ := by
  let _ : TopologicalSpace M := Preorder.topology M
  have _ : OrderTopology M := ⟨rfl⟩
  let S : Set M := {x : M | h x = h w₁}
  have hSdef : (Set.univ : Set M).Definable₁ L S :=
    (definableFun_comp₁ hh (defProj (0 : Fin 1))).ofPred_eq (L.definableFun_const _ (mem_univ _))
  have hdisj : Disjoint J (frontier S) := disjoint_left.mpr fun x hxJ hxfr ↦ by
    obtain ⟨a₀, b₀, ha₀x, hxb₀, hloc_x⟩ := hloc x hxJ
    have hopen : IsOpen (J ∩ Set.Ioo a₀ b₀) := hJ.isOpen.inter isOpen_Ioo
    by_cases hxeq : h x = h w₁
    · exact hxfr.2 (interior_maximal (fun w hw ↦ (hloc_x w hw).trans hxeq) hopen ⟨hxJ, ha₀x, hxb₀⟩)
    · have hx_int : x ∈ interior Sᶜ := interior_maximal (s := Sᶜ)
        (fun w hw hwS ↦ hxeq ((hloc_x w hw).symm.trans hwS)) hopen ⟨hxJ, ha₀x, hxb₀⟩
      exact (interior_compl (s := S) ▸ hx_int) hxfr.1
  exact ((subset_or_disjoint_of_disjoint_frontier hJ hSdef hdisj).resolve_right
    (not_disjoint_iff.mpr ⟨w₁, hw₁, rfl⟩) hw₂).symm

private lemma exists_openIntervalOrRay_partition_sdiff {M : Type*} [LinearOrder M] {U P : Set M}
    (hU : U.IsOpenIntervalOrRay) (hPU : P ⊆ U) (hP : P.Finite) :
    ∃ 𝒥 : Set (Set M), 𝒥.Finite ∧ 𝒥.PairwiseDisjoint id ∧
      (∀ J ∈ 𝒥, J.Nonempty ∧ J.IsOpenIntervalOrRay ∧ Disjoint J P) ∧ U = P ∪ ⋃₀ 𝒥 := by
  classical
  suffices hfinset : ∀ s : Finset M, (↑s : Set M) ⊆ U →
      ∃ 𝒥 : Set (Set M), 𝒥.Finite ∧ 𝒥.PairwiseDisjoint id ∧
        (∀ J ∈ 𝒥, J.Nonempty ∧ J.IsOpenIntervalOrRay ∧ Disjoint J (↑s : Set M)) ∧
        U = (↑s : Set M) ∪ ⋃₀ 𝒥 by
    simpa [hP.coe_toFinset] using hfinset hP.toFinset (by simpa [hP.coe_toFinset] using hPU)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨∅, finite_empty, pairwiseDisjoint_empty, by simp, by simp⟩
    · exact ⟨{U}, finite_singleton U, pairwiseDisjoint_singleton U id,
        fun _ hJ ↦ hJ.symm ▸ ⟨hUne, hU, by simp⟩, by simp⟩
  | insert p s hps ih =>
    rw [Finset.coe_insert]; intro hpU_sub
    obtain ⟨𝒥', h𝒥'_fin, h𝒥'_disj, h𝒥'_mem, hU_eq⟩ := ih ((subset_insert p _).trans hpU_sub)
    have hpU : p ∈ (↑s : Set M) ∪ ⋃₀ 𝒥' := hU_eq ▸ hpU_sub (mem_insert p _)
    obtain ⟨J₀, hJ₀, hpJ₀⟩ := (hpU.resolve_left (by simpa using hps) : p ∈ ⋃₀ 𝒥')
    let 𝒮_p : Set (Set M) := {K ∈ ({J₀ ∩ Set.Iio p, J₀ ∩ Set.Ioi p} : Set (Set M)) | K.Nonempty}
    have h𝒮_props : ∀ K ∈ 𝒮_p, K.Nonempty ∧ K.IsOpenIntervalOrRay ∧ K ⊆ J₀ ∧ p ∉ K := by
      rintro K ⟨rfl | hK_r, hKne⟩
      · exact ⟨hKne, (h𝒥'_mem J₀ hJ₀).2.1.inter (.Iio p), inter_subset_left,
          fun h ↦ lt_irrefl p h.2⟩
      · rw [mem_singleton_iff.mp hK_r] at hKne ⊢
        exact ⟨hKne, (h𝒥'_mem J₀ hJ₀).2.1.inter (.Ioi p), inter_subset_left,
          fun h ↦ lt_irrefl p h.2⟩
    refine ⟨(𝒥' \ {J₀}) ∪ 𝒮_p, h𝒥'_fin.sdiff.union (((finite_singleton _).insert _).sep _),
      fun K₁ hK₁ K₂ hK₂ hne ↦ ?_, fun K hK ↦ ?_, ?_⟩
    · rcases hK₁ with ⟨hK₁', hK₁_ne⟩ | hK₁_s <;> rcases hK₂ with ⟨hK₂', hK₂_ne⟩ | hK₂_s
      · exact h𝒥'_disj hK₁' hK₂' hne
      · exact (h𝒥'_disj hK₁' hJ₀ hK₁_ne).mono_right (h𝒮_props K₂ hK₂_s).2.2.1
      · exact (h𝒥'_disj hJ₀ hK₂' (Ne.symm hK₂_ne)).mono_left (h𝒮_props K₁ hK₁_s).2.2.1
      · rcases hK₁_s.1 with rfl | h1 <;> rcases hK₂_s.1 with rfl | h2
        · exact False.elim (hne rfl)
        · rw [mem_singleton_iff.mp h2]; exact disjoint_left.mpr fun _ a b ↦ (a.2.trans b.2).false
        · rw [mem_singleton_iff.mp h1]; exact disjoint_left.mpr fun _ a b ↦ (b.2.trans a.2).false
        · exact False.elim (hne ((mem_singleton_iff.mp h1).trans (mem_singleton_iff.mp h2).symm))
    · rcases hK with ⟨hK', hK_ne⟩ | hK_s
      · obtain ⟨hKne, hKopen, hKdisj⟩ := h𝒥'_mem K hK'
        exact ⟨hKne, hKopen, disjoint_insert_right.mpr
          ⟨fun hpK ↦ disjoint_left.mp (h𝒥'_disj hK' hJ₀ hK_ne) hpK hpJ₀, hKdisj⟩⟩
      · obtain ⟨hKne, hKopen, hKJ₀, hpK⟩ := h𝒮_props K hK_s
        exact ⟨hKne, hKopen, disjoint_insert_right.mpr ⟨hpK, (h𝒥'_mem J₀ hJ₀).2.2.mono_left hKJ₀⟩⟩
    · ext x; simp only [hU_eq, mem_union, mem_insert_iff, mem_sUnion]
      refine ⟨fun hx ↦ hx.elim (Or.inl ∘ Or.inr) fun ⟨J, hJ, hxJ⟩ ↦ ?_, ?_⟩
      · by_cases hJJ₀ : J = J₀
        · subst hJJ₀; rcases lt_trichotomy x p with hxp | rfl | hpx
          exacts [Or.inr ⟨J ∩ Set.Iio p, Or.inr ⟨Or.inl rfl, ⟨x, hxJ, hxp⟩⟩, hxJ, hxp⟩,
            Or.inl (Or.inl rfl),
            Or.inr ⟨J ∩ Set.Ioi p, Or.inr ⟨Or.inr rfl, ⟨x, hxJ, hpx⟩⟩, hxJ, hpx⟩]
        · exact Or.inr ⟨J, Or.inl ⟨hJ, hJJ₀⟩, hxJ⟩
      · rintro ((rfl | hxP') | ⟨K, ⟨hK', _⟩ | hK_s, hxK⟩)
        exacts [Or.inr ⟨J₀, hJ₀, hpJ₀⟩, Or.inl hxP', Or.inr ⟨K, hK', hxK⟩,
          Or.inr ⟨J₀, hJ₀, (h𝒮_props K hK_s).2.2.1 hxK⟩]

end GlobalHelpers

section TopologicalContinuity
variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [TopologicalSpace M] [OrderTopology M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

private lemma finite_not_continuousWithinAt_bridge {N : Type*} [LinearOrder N]
    [DenselyOrdered N] [TopologicalSpace N] [OrderTopology N]
    {f : M → M} (hfu : (Set.univ : Set M).DefinableFun L (fun v : Fin 1 → M ↦ f (v 0)))
    (e : N ≃ M) (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u)
    {J : Set M} (hJ : J.IsOpenIntervalOrRay) (hmono : MonotoneOn (e.symm ∘ f) J) :
    {x ∈ J | ¬ ContinuousWithinAt (e.symm ∘ f) J x}.Finite := by
  classical
  let g : M → N := e.symm ∘ f
  have hJdef := definable₁_isOpenIntervalOrRay (L := L) hJ
  have hfr_fin : (frontier (g '' J)).Finite := image_comp e.symm f J ▸
    (dual_bridge_img_intervals e he
      (definable₁_image hfu hJdef).isFiniteUnionOfPointsAndIntervals).finite_frontier
  let J_int : Set M := {x ∈ J | (J ∩ Set.Iio x).Nonempty ∧ (J ∩ Set.Ioi x).Nonempty}
  have hbot_fin : {x ∈ J | J ∩ Set.Iio x = ∅}.Finite := Set.Subsingleton.finite fun x₁ h₁ x₂ h₂ ↦
    le_antisymm (not_lt.mp fun h ↦ (Set.eq_empty_iff_forall_notMem.mp h₁.2 x₂) ⟨h₂.1, h⟩)
      (not_lt.mp fun h ↦ (Set.eq_empty_iff_forall_notMem.mp h₂.2 x₁) ⟨h₁.1, h⟩)
  have htop_fin : {x ∈ J | J ∩ Set.Ioi x = ∅}.Finite := Set.Subsingleton.finite fun x₁ h₁ x₂ h₂ ↦
    le_antisymm (not_lt.mp fun h ↦ (Set.eq_empty_iff_forall_notMem.mp h₂.2 x₁) ⟨h₁.1, h⟩)
      (not_lt.mp fun h ↦ (Set.eq_empty_iff_forall_notMem.mp h₁.2 x₂) ⟨h₂.1, h⟩)
  have hL_ex : ∀ x ∈ J_int, ∃ q : N, IsLUB (g '' (J ∩ Set.Iio x)) q := fun x hx ↦
    image_comp e.symm f _ ▸ dual_bridge_lub e he
      (definable₁_image hfu (def₁_inter hJdef (definable₁_isOpenIntervalOrRay (.Iio x))))
      (hx.2.1.image f) ⟨g x, by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hmono hz.1 hx.1 hz.2.le⟩
  have hR_ex : ∀ x ∈ J_int, ∃ q : N, IsGLB (g '' (J ∩ Set.Ioi x)) q := fun x hx ↦
    image_comp e.symm f _ ▸ dual_bridge_glb e he
      (definable₁_image hfu (def₁_inter hJdef (definable₁_isOpenIntervalOrRay (.Ioi x))))
      (hx.2.2.image f) ⟨g x, by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hmono hx.1 hz.1 hz.2.le⟩
  let ℓL : M → N := fun x ↦ if hx : x ∈ J_int then Classical.choose (hL_ex x hx) else g x
  let ℓR : M → N := fun x ↦ if hx : x ∈ J_int then Classical.choose (hR_ex x hx) else g x
  have hℓL : ∀ {x : M} (hx : x ∈ J_int), IsLUB (g '' (J ∩ Set.Iio x)) (ℓL x) := fun {x} hx ↦ by
    simp only [ℓL, hx, ↓reduceDIte]; exact Classical.choose_spec (hL_ex x hx)
  have hℓR : ∀ {x : M} (hx : x ∈ J_int), IsGLB (g '' (J ∩ Set.Ioi x)) (ℓR x) := fun {x} hx ↦ by
    simp only [ℓR, hx, ↓reduceDIte]; exact Classical.choose_spec (hR_ex x hx)
  have hcont_of_eq : ∀ {x : M} (hx : x ∈ J_int), ℓL x = g x → ℓR x = g x →
      ContinuousWithinAt g J x := fun {x} hx hL_eq hR_eq ↦
    ContinuousAt.continuousWithinAt <| tendsto_order.mpr ⟨fun b hb ↦ by
      have ⟨z₁, hz₁, hbz₁⟩ : ∃ z₁ ∈ J ∩ Set.Iio x, b < g z₁ := by
        by_contra! hub
        exact (hL_eq ▸ hb).not_ge ((hℓL hx).2 (by rintro _ ⟨z, hz, rfl⟩; exact hub z hz))
      exact Filter.mem_of_superset (Filter.inter_mem (hJ.isOpen.mem_nhds hx.1)
        (Ioi_mem_nhds hz₁.2)) fun z hz ↦ hbz₁.trans_le (hmono hz₁.1 hz.1 hz.2.le), fun b hb ↦ by
      have ⟨z₂, hz₂, hbz₂⟩ : ∃ z₂ ∈ J ∩ Set.Ioi x, g z₂ < b := by
        by_contra! hlb
        exact (hR_eq ▸ hb).not_ge ((hℓR hx).2 (by rintro _ ⟨z, hz, rfl⟩; exact hlb z hz))
      exact Filter.mem_of_superset (Filter.inter_mem (hJ.isOpen.mem_nhds hx.1)
        (Iio_mem_nhds hz₂.2)) fun z hz ↦ (hmono hz.1 hz₂.1 hz.2.le).trans_lt hbz₂⟩
  have hDL_fin : {x ∈ J_int | ℓL x < g x}.Finite := Finite.of_injOn (f := ℓL)
    (t := frontier (g '' J)) (fun x hx ↦ ⟨closure_mono (image_mono inter_subset_left)
      ((hℓL hx.1).mem_closure (hx.1.2.1.image g)), fun hint ↦ by
        obtain ⟨c, hℓc, hc_sub⟩ := exists_Ico_subset_of_mem_nhds (isOpen_interior.mem_nhds hint)
          ⟨g x, hx.2⟩
        obtain ⟨w, hℓw, hw_m⟩ := exists_between (lt_min hℓc hx.2)
        obtain ⟨z, hzJ, hgz⟩ := interior_subset (hc_sub ⟨hℓw.le, (lt_min_iff.mp hw_m).1⟩)
        exact (lt_or_ge z x).elim (fun hzx ↦ hℓw.not_ge (hgz ▸ (hℓL hx.1).1 ⟨z, ⟨hzJ, hzx⟩, rfl⟩))
          fun hxz ↦ (hgz ▸ (lt_min_iff.mp hw_m).2).not_ge (hmono hx.1.1 hzJ hxz)⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ le_antisymm
      (not_lt.mp fun h ↦ (hx₂.2.trans_le ((hℓL hx₁.1).1 ⟨x₂, ⟨hx₂.1.1, h⟩, rfl⟩)).ne heq.symm)
      (not_lt.mp fun h ↦ (hx₁.2.trans_le ((hℓL hx₂.1).1 ⟨x₁, ⟨hx₁.1.1, h⟩, rfl⟩)).ne heq)) hfr_fin
  have hDR_fin : {x ∈ J_int | g x < ℓR x}.Finite := Finite.of_injOn (f := ℓR)
    (t := frontier (g '' J)) (fun x hx ↦ ⟨closure_mono (image_mono inter_subset_left)
      ((hℓR hx.1).mem_closure (hx.1.2.2.image g)), fun hint ↦ by
        obtain ⟨c, hcℓ, hc_sub⟩ := exists_Ioc_subset_of_mem_nhds (isOpen_interior.mem_nhds hint)
          ⟨g x, hx.2⟩
        obtain ⟨w, hw_m, hwℓ⟩ := exists_between (max_lt hcℓ hx.2)
        obtain ⟨z, hzJ, hgz⟩ := interior_subset (hc_sub ⟨(max_lt_iff.mp hw_m).1, hwℓ.le⟩)
        exact (le_or_gt z x).elim (fun hzx ↦ (hgz ▸ (max_lt_iff.mp hw_m).2).not_ge
          (hmono hzJ hx.1.1 hzx)) fun hxz ↦ hwℓ.not_ge (hgz ▸ (hℓR hx.1).1 ⟨z, ⟨hzJ, hxz⟩, rfl⟩)⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ le_antisymm
      (not_lt.mp fun h ↦ (((hℓR hx₂.1).1 ⟨x₁, ⟨hx₁.1.1, h⟩, rfl⟩).trans_lt hx₁.2).ne heq.symm)
      (not_lt.mp fun h ↦ (((hℓR hx₁.1).1 ⟨x₂, ⟨hx₂.1.1, h⟩, rfl⟩).trans_lt hx₂.2).ne heq)) hfr_fin
  refine ((hbot_fin.union htop_fin).union (hDL_fin.union hDR_fin)).subset fun x ⟨hxJ, hnc⟩ ↦ ?_
  rcases (J ∩ Set.Iio x).eq_empty_or_nonempty with hL_emp | hL_ne
  · exact Or.inl (Or.inl ⟨hxJ, hL_emp⟩)
  · rcases (J ∩ Set.Ioi x).eq_empty_or_nonempty with hR_emp | hR_ne
    · exact Or.inl (Or.inr ⟨hxJ, hR_emp⟩)
    · have hx_int : x ∈ J_int := ⟨hxJ, hL_ne, hR_ne⟩
      have hℓL_le : ℓL x ≤ g x :=
        (hℓL hx_int).2 (by rintro _ ⟨z, hz, rfl⟩; exact hmono hz.1 hxJ hz.2.le)
      have hℓR_ge : g x ≤ ℓR x :=
        (hℓR hx_int).2 (by rintro _ ⟨z, hz, rfl⟩; exact hmono hxJ hz.1 hz.2.le)
      rcases eq_or_lt_of_le hℓL_le with hL_eq | hL_lt
      · exact (eq_or_lt_of_le hℓR_ge).elim
          (fun hR_eq ↦ False.elim (hnc (hcont_of_eq hx_int hL_eq hR_eq.symm)))
          fun hR_gt ↦ Or.inr (Or.inr ⟨hx_int, hR_gt⟩)
      · exact Or.inr (Or.inl ⟨hx_int, hL_lt⟩)

/-- **Finiteness of discontinuities for monotone definable functions** (`DefinableFun` form). -/
theorem finite_not_continuousWithinAt_of_monotoneOn_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {J : Set M}
    (hJ : J.IsOpenIntervalOrRay) (hmono : MonotoneOn f J) :
    {x ∈ J | ¬ ContinuousWithinAt f J x}.Finite :=
  finite_not_continuousWithinAt_bridge (hf.mono (subset_univ A)) (_root_.Equiv.refl M)
    (Or.inl fun _ _ ↦ Iff.rfl) hJ hmono

/-- **Finiteness of discontinuities for monotone definable functions** (graph form). -/
theorem finite_not_continuousWithinAt_of_monotoneOn {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {J : Set M} (hJ : J.IsOpenIntervalOrRay)
    (hmono : MonotoneOn f J) : {x ∈ J | ¬ ContinuousWithinAt f J x}.Finite :=
  finite_not_continuousWithinAt_of_monotoneOn_definableFun
    (definable₂_graph_iff_definableFun.mp hf) hJ hmono

/-- Ambient `ContinuousAt` finiteness for monotone definable functions on an open interval or ray
`J`. -/
theorem finite_not_continuousAt_on_of_monotoneOn {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {J : Set M} (hJ : J.IsOpenIntervalOrRay)
    (hmono : MonotoneOn f J) : {x ∈ J | ¬ ContinuousAt f x}.Finite :=
  (finite_not_continuousWithinAt_of_monotoneOn hf hJ hmono).subset fun _ ⟨hxJ, hnc⟩ ↦
    ⟨hxJ, fun hc ↦ hnc (ContinuousWithinAt.continuousAt hc (hJ.isOpen.mem_nhds hxJ))⟩

/-- **Finiteness of discontinuities for antitone definable functions** (`DefinableFun` form). -/
theorem finite_not_continuousWithinAt_of_antitoneOn_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {J : Set M}
    (hJ : J.IsOpenIntervalOrRay) (hanti : AntitoneOn f J) :
    {x ∈ J | ¬ ContinuousWithinAt f J x}.Finite := by
  have hdual := @finite_not_continuousWithinAt_bridge L M _ _ _ _ _ _ _ _ Mᵒᵈ
    (OrderDual.instLinearOrder M) inferInstance inferInstance inferInstance f
    (hf.mono (subset_univ A)) OrderDual.ofDual (Or.inr fun _ _ ↦ Iff.rfl) J hJ hanti.dual_right
  exact hdual.subset fun _ ⟨hxJ, hnc⟩ ↦
    ⟨hxJ, fun hc ↦ hnc (continuous_ofDual.continuousAt.comp_continuousWithinAt hc)⟩

/-- **Finiteness of discontinuities for antitone definable functions** (graph form). -/
theorem finite_not_continuousWithinAt_of_antitoneOn {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {J : Set M} (hJ : J.IsOpenIntervalOrRay)
    (hanti : AntitoneOn f J) : {x ∈ J | ¬ ContinuousWithinAt f J x}.Finite :=
  finite_not_continuousWithinAt_of_antitoneOn_definableFun
    (definable₂_graph_iff_definableFun.mp hf) hJ hanti

/-- Ambient `ContinuousAt` finiteness for antitone definable functions on an open interval or ray
`J`. -/
theorem finite_not_continuousAt_on_of_antitoneOn {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {J : Set M} (hJ : J.IsOpenIntervalOrRay)
    (hanti : AntitoneOn f J) : {x ∈ J | ¬ ContinuousAt f x}.Finite :=
  (finite_not_continuousWithinAt_of_antitoneOn hf hJ hanti).subset fun _ ⟨hxJ, hnc⟩ ↦
    ⟨hxJ, fun hc ↦ hnc (ContinuousWithinAt.continuousAt hc (hJ.isOpen.mem_nhds hxJ))⟩

/-- **Knight–Pillay–Steinhorn Continuous Monotonicity Theorem** (`DefinableFun` form). Every open
interval or ray `U` in a densely ordered o-minimal structure admits a continuous monotonicity
partition `(P, 𝒥)` for any unary definable map `f : M → M`. -/
theorem exists_isContinuousMonotonicityPartition_of_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {U : Set M}
    (hU : U.IsOpenIntervalOrRay) :
    ∃ (P : Set M) (𝒥 : Set (Set M)), Set.IsContinuousMonotonicityPartition f U P 𝒥 := by
  classical
  have hfu := hf.mono (subset_univ A)
  have hUdef := definable₁_isOpenIntervalOrRay (L := L) hU
  let α4 := ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1; let α5 := α4 ⊕ Fin 1
  let U₀ : Set M := U ∩ {x : M | ∃ a b : M,
    (a < x ∧ x < b ∧ Set.Ioo a b ⊆ U) ∧ ∀ z ∈ Set.Ioo a b, f z = f x}
  let U_pos : Set M := U ∩ {x : M | ∃ a b : M,
    (a < x ∧ x < b ∧ Set.Ioo a b ⊆ U) ∧ StrictMonoOn f (Set.Ioo a b)}
  let U_neg : Set M := U ∩ {x : M | ∃ a b : M,
    (a < x ∧ x < b ∧ Set.Ioo a b ⊆ U) ∧ StrictAntiOn f (Set.Ioo a b)}
  have hU₀_def := definable₁_local_const_locus hUdef hfu
  have hmono_pred : ∀ (r : M → M → Prop),
      (∀ {α : Type} (t₁ t₂ : (α → M) → M), (Set.univ : Set M).DefinableFun L t₁ →
        (Set.univ : Set M).DefinableFun L t₂ →
        (Set.univ : Set M).Definable L {v : α → M | r (t₁ v) (t₂ v)}) →
      (Set.univ : Set M).Definable₁ L (U ∩ {x : M | ∃ a b : M,
        (a < x ∧ x < b ∧ Set.Ioo a b ⊆ U) ∧
        ∀ y ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, y < z → r (f y) (f z)}) := fun r hr ↦
    definable₁_local_regime hUdef <| definable_forall₁ <| def_imp
      (def_and
        (definable_lt_coords (L := L) Set.univ (α := α4)
          (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
        (definable_lt_coords (L := L) Set.univ (α := α4) (Sum.inr 0) (Sum.inl (Sum.inr 0))))
      (definable_forall₁ <| def_imp
        (def_and
          (definable_lt_coords (L := L) Set.univ (α := α5)
            (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))) (Sum.inr 0))
          (definable_lt_coords (L := L) Set.univ (α := α5)
            (Sum.inr 0) (Sum.inl (Sum.inl (Sum.inr 0)))))
        (def_imp
          (definable_lt_coords (L := L) Set.univ (α := α5) (Sum.inl (Sum.inr 0)) (Sum.inr 0))
          (hr _ _ (definableFun_comp₁ hfu (defProj (Sum.inl (Sum.inr 0))))
            (definableFun_comp₁ hfu (defProj (Sum.inr 0))))))
  have hUpos_def : (Set.univ : Set M).Definable₁ L U_pos :=
    hmono_pred (fun u v ↦ u < v) fun _ _ ↦ Set.DefinableFun.definable_lt
  have hUneg_def : (Set.univ : Set M).Definable₁ L U_neg :=
    hmono_pred (fun u v ↦ v < u) fun _ _ h₁ h₂ ↦ h₂.definable_lt h₁
  let R : Set M := U \ (U₀ ∪ U_pos ∪ U_neg)
  have hR_fin : R.Finite := by
    by_contra hR_inf
    obtain ⟨a, b, hab, hab_sub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁
      (def₁_sdiff hUdef (def₁_union (def₁_union hU₀_def hUpos_def) hUneg_def))).mp hR_inf
    obtain ⟨c, d, hac, hcd, hdb, hreg⟩ := exists_isConstOrStrictMonoOn_Ioo_of_definableFun hfu hab
    have hcd_U : Set.Ioo c d ⊆ U := (Ioo_subset_Ioo hac hdb).trans (hab_sub.trans sdiff_subset)
    obtain ⟨x, hx⟩ := exists_between hcd
    have hxR := hab_sub (Ioo_subset_Ioo hac hdb hx)
    rcases Set.isConstOrStrictMonoOn_iff.mp hreg with ⟨y, hconst⟩ | hmono | hanti
    · exact hxR.2 (Or.inl (Or.inl ⟨hcd_U hx, c, d, ⟨hx.1, hx.2, hcd_U⟩,
        fun z hz ↦ (hconst z hz).trans (hconst x hx).symm⟩))
    · exact hxR.2 (Or.inl (Or.inr ⟨hcd_U hx, c, d, ⟨hx.1, hx.2, hcd_U⟩, hmono⟩))
    · exact hxR.2 (Or.inr ⟨hcd_U hx, c, d, ⟨hx.1, hx.2, hcd_U⟩, hanti⟩)
  let P₁ : Set M := R ∪ ((frontier U₀ ∪ frontier U_pos ∪ frontier U_neg) ∩ U)
  have hP₁_sub : P₁ ⊆ U := union_subset sdiff_subset inter_subset_right
  have hP₁_fin : P₁.Finite := hR_fin.union
    (((hU₀_def.finite_frontier.union hUpos_def.finite_frontier).union
      hUneg_def.finite_frontier).inter_of_left U)
  obtain ⟨𝒥₁, h𝒥₁_fin, h𝒥₁_disj, h𝒥₁_mem, hU_eq₁⟩ :=
    exists_openIntervalOrRay_partition_sdiff hU hP₁_sub hP₁_fin
  have hJ_regime : ∀ J ∈ 𝒥₁, Set.IsConstOrStrictMonoOn f J := fun J hJ ↦ by
    obtain ⟨⟨x₀, hx₀J⟩, hJopen, hJP₁⟩ := h𝒥₁_mem J hJ
    have hJU : J ⊆ U := hU_eq₁ ▸ (subset_sUnion_of_mem hJ).trans subset_union_right
    have hdisj_fr : ∀ {S : Set M}, frontier S ⊆ frontier U₀ ∪ frontier U_pos ∪ frontier U_neg →
        Disjoint J (frontier S) := fun hsub ↦
      disjoint_left.mpr fun z hzJ hzfr ↦ disjoint_left.mp hJP₁ hzJ (Or.inr ⟨hsub hzfr, hJU hzJ⟩)
    have hx₀_union : x₀ ∈ U₀ ∪ U_pos ∪ U_neg := by_contra fun hn ↦
      disjoint_left.mp hJP₁ hx₀J (Or.inl ⟨hJU hx₀J, hn⟩)
    rcases hx₀_union with (hx₀_0 | hx₀_p) | hx₀_m
    · have hJsub := (subset_or_disjoint_of_disjoint_frontier hJopen hU₀_def
        (hdisj_fr (subset_union_left.trans subset_union_left))).resolve_right
        (not_disjoint_iff.mpr ⟨x₀, hx₀J, hx₀_0⟩)
      exact .const fun x hx ↦ eq_of_local_const_isOpenIntervalOrRay hfu hJopen
        (fun w hw ↦ let ⟨_, a, b, ⟨haw, hwb, _⟩, hc⟩ := hJsub hw
          ⟨a, b, haw, hwb, fun z hz ↦ hc z hz.2⟩) hx hx₀J
    · have hJsub := (subset_or_disjoint_of_disjoint_frontier hJopen hUpos_def
        (hdisj_fr (subset_union_right.trans subset_union_left))).resolve_right
        (not_disjoint_iff.mpr ⟨x₀, hx₀J, hx₀_p⟩)
      exact .strictMonoOn (strictMonoOn_of_local_up_up_isOpenIntervalOrRay hfu (_root_.Equiv.refl M)
        (Or.inl fun _ _ ↦ Iff.rfl) hJopen fun w hw ↦
        let ⟨_, a, b, ⟨haw, hwb, _⟩, hm⟩ := hJsub hw
        ⟨⟨a, haw, fun y hy ↦ hm ⟨hy.2.1, hy.2.2.trans hwb⟩ ⟨haw, hwb⟩ hy.2.2⟩,
          ⟨b, hwb, fun y hy ↦ hm ⟨haw, hwb⟩ ⟨haw.trans hy.2.1, hy.2.2⟩ hy.2.1⟩⟩)
    · have hJsub := (subset_or_disjoint_of_disjoint_frontier hJopen hUneg_def
        (hdisj_fr subset_union_right)).resolve_right (not_disjoint_iff.mpr ⟨x₀, hx₀J, hx₀_m⟩)
      exact .strictAntiOn (@strictMonoOn_of_local_up_up_isOpenIntervalOrRay L M _ _ _ _ _ _
        Mᵒᵈ (OrderDual.instLinearOrder M) f hfu OrderDual.ofDual (Or.inr fun _ _ ↦ Iff.rfl)
        J hJopen fun w hw ↦ let ⟨_, a, b, ⟨haw, hwb, _⟩, ha⟩ := hJsub hw
        ⟨⟨a, haw, fun y hy ↦ ha ⟨hy.2.1, hy.2.2.trans hwb⟩ ⟨haw, hwb⟩ hy.2.2⟩,
          ⟨b, hwb, fun y hy ↦ ha ⟨haw, hwb⟩ ⟨haw.trans hy.2.1, hy.2.2⟩ hy.2.1⟩⟩)
  have hf_graph := definable₂_graph_iff_definableFun.mpr hfu
  let P : Set M := P₁ ∪ ⋃ J ∈ h𝒥₁_fin.toFinset, {x ∈ J | ¬ ContinuousAt f x}
  have hPU : P ⊆ U := union_subset hP₁_sub <| iUnion₂_subset fun J hJ ↦
    (sep_subset _ _).trans (hU_eq₁ ▸ (subset_sUnion_of_mem (h𝒥₁_fin.mem_toFinset.mp hJ)).trans
      subset_union_right)
  have hP_fin : P.Finite := hP₁_fin.union <| h𝒥₁_fin.toFinset.finite_toSet.biUnion fun J hJ ↦
    have hJm := h𝒥₁_fin.mem_toFinset.mp hJ
    ((hJ_regime J hJm).monotoneOn_or_antitoneOn).elim
      (finite_not_continuousAt_on_of_monotoneOn hf_graph (h𝒥₁_mem J hJm).2.1)
      (finite_not_continuousAt_on_of_antitoneOn hf_graph (h𝒥₁_mem J hJm).2.1)
  obtain ⟨𝒥, h𝒥_fin, h𝒥_disj, h𝒥_mem, hU_eq⟩ :=
    exists_openIntervalOrRay_partition_sdiff hU hPU hP_fin
  have hK_parent : ∀ K ∈ 𝒥, ∃ J ∈ 𝒥₁, K ⊆ J := fun K hK ↦ by
    obtain ⟨⟨z₀, hz₀K⟩, hKopen, hKP⟩ := h𝒥_mem K hK
    have hK_cov : K ⊆ ⋃₀ 𝒥₁ := fun z hzK ↦
      (hU_eq₁ ▸ (hU_eq ▸ Or.inr ⟨K, hK, hzK⟩ : z ∈ U)).resolve_left
        fun hzP₁ ↦ disjoint_left.mp hKP hzK (Or.inl hzP₁)
    obtain ⟨J, hJ, hz₀J⟩ := hK_cov hz₀K
    have hJopen := (h𝒥₁_mem J hJ).2.1
    have hdisj_frJ : Disjoint K (frontier J) := disjoint_left.mpr fun z hzK hzfr ↦ by
      obtain ⟨J', hJ', hzJ'⟩ := hK_cov hzK
      by_cases hJJ' : J = J'
      · exact hzfr.2 (hJopen.isOpen.interior_eq.symm ▸ (hJJ' ▸ hzJ'))
      · have hsub_c : J' ⊆ interior Jᶜ := interior_maximal
          (disjoint_left.mp (h𝒥₁_disj hJ' hJ (Ne.symm hJJ'))) (h𝒥₁_mem J' hJ').2.1.isOpen
        exact (interior_compl (s := J) ▸ hsub_c hzJ') hzfr.1
    exact ⟨J, hJ, (subset_or_disjoint_of_disjoint_frontier hKopen
      (definable₁_isOpenIntervalOrRay (L := L) hJopen) hdisj_frJ).resolve_right
      (not_disjoint_iff.mpr ⟨z₀, hz₀K, hz₀J⟩)⟩
  refine ⟨P, 𝒥, ⟨hPU, hP_fin, h𝒥_fin, h𝒥_disj, h𝒥_mem, hU_eq, fun K hK ↦ ?_⟩, fun K hK x hxK ↦ ?_⟩
  · obtain ⟨J, hJ, hKJ⟩ := hK_parent K hK; exact (hJ_regime J hJ).mono hKJ
  · obtain ⟨J, hJ, hKJ⟩ := hK_parent K hK
    exact (by_contra fun hnc ↦ disjoint_left.mp (h𝒥_mem K hK).2.2 hxK
      (Or.inr (mem_biUnion (h𝒥₁_fin.mem_toFinset.mpr hJ) ⟨hKJ hxK, hnc⟩)) :
        ContinuousAt f x).continuousWithinAt

/-- **Knight–Pillay–Steinhorn Continuous Monotonicity Theorem** (graph form). -/
theorem exists_isContinuousMonotonicityPartition {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {U : Set M} (hU : U.IsOpenIntervalOrRay) :
    ∃ (P : Set M) (𝒥 : Set (Set M)), Set.IsContinuousMonotonicityPartition f U P 𝒥 :=
  exists_isContinuousMonotonicityPartition_of_definableFun
    (definable₂_graph_iff_definableFun.mp hf) hU

/-- Global continuous monotonicity partition of `Set.univ` for a unary definable map `f : M → M`. -/
theorem exists_isContinuousMonotonicityPartition_univ {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) :
    ∃ (P : Set M) (𝒥 : Set (Set M)), Set.IsContinuousMonotonicityPartition f Set.univ P 𝒥 :=
  exists_isContinuousMonotonicityPartition hf .univ

/-- Continuous monotonicity partition of any open interval `Set.Ioo a b` for `f : M → M`. -/
theorem exists_isContinuousMonotonicityPartition_Ioo {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) (a b : M) :
    ∃ (P : Set M) (𝒥 : Set (Set M)),
      Set.IsContinuousMonotonicityPartition f (Set.Ioo a b) P 𝒥 :=
  exists_isContinuousMonotonicityPartition hf (.Ioo a b)

/-- **Global continuity away from finitely many points** (`DefinableFun` form). -/
theorem finite_not_continuousAt_of_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) :
    {x : M | ¬ ContinuousAt f x}.Finite := by
  obtain ⟨P, 𝒥, hpart⟩ := exists_isContinuousMonotonicityPartition_of_definableFun hf .univ
  refine hpart.isMonotonicityPartition.finite_points.subset fun x hnc ↦ ?_
  rcases (hpart.isMonotonicityPartition.eq_union ▸ mem_univ x : x ∈ P ∪ ⋃₀ 𝒥) with
    hxP | ⟨J, hJ, hxJ⟩
  · exact hxP
  · exact False.elim (hnc ((hpart.continuousOn_of_mem hJ).continuousAt
      ((hpart.isMonotonicityPartition.isOpenIntervalOrRay_of_mem hJ).isOpen.mem_nhds hxJ)))

/-- **Global continuity away from finitely many points** (graph form). -/
theorem finite_not_continuousAt_of_definable₂_graph {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) : {x : M | ¬ ContinuousAt f x}.Finite :=
  finite_not_continuousAt_of_definableFun (definable₂_graph_iff_definableFun.mp hf)

end TopologicalContinuity

section PureOrderMonotonicityPartition
variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- **Knight–Pillay–Steinhorn Monotonicity Theorem** (`DefinableFun` form). -/
theorem exists_isMonotonicityPartition_of_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {U : Set M}
    (hU : U.IsOpenIntervalOrRay) :
    ∃ (P : Set M) (𝒥 : Set (Set M)), Set.IsMonotonicityPartition f U P 𝒥 := by
  let _ : TopologicalSpace M := Preorder.topology M
  have _ : OrderTopology M := ⟨rfl⟩
  obtain ⟨P, 𝒥, h⟩ := exists_isContinuousMonotonicityPartition_of_definableFun hf hU
  exact ⟨P, 𝒥, h.isMonotonicityPartition⟩

/-- **Knight–Pillay–Steinhorn Monotonicity Theorem** (graph form). -/
theorem exists_isMonotonicityPartition {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {U : Set M} (hU : U.IsOpenIntervalOrRay) :
    ∃ (P : Set M) (𝒥 : Set (Set M)), Set.IsMonotonicityPartition f U P 𝒥 :=
  exists_isMonotonicityPartition_of_definableFun (definable₂_graph_iff_definableFun.mp hf) hU

/-- Global monotonicity partition of `Set.univ` for a unary definable map `f : M → M`. -/
theorem exists_isMonotonicityPartition_univ {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) :
    ∃ (P : Set M) (𝒥 : Set (Set M)), Set.IsMonotonicityPartition f Set.univ P 𝒥 :=
  exists_isMonotonicityPartition hf .univ

/-- Monotonicity partition of any open interval `Set.Ioo a b` for a unary definable `f : M → M`. -/
theorem exists_isMonotonicityPartition_Ioo {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) (a b : M) :
    ∃ (P : Set M) (𝒥 : Set (Set M)), Set.IsMonotonicityPartition f (Set.Ioo a b) P 𝒥 :=
  exists_isMonotonicityPartition hf (.Ioo a b)

end PureOrderMonotonicityPartition

section StepFunctionWitness

/-- The rational unit step function taking value `0` on `(-∞, 0)` and `1` on `[0, +∞)`. -/
def ratStepFun (x : ℚ) : ℚ := if x < 0 then 0 else 1

/-- Definitional equality for `FirstOrder.Language.ratStepFun`. -/
lemma ratStepFun_def : ratStepFun = fun x : ℚ ↦ if x < 0 then 0 else 1 := rfl

/-- Evaluation formula for `FirstOrder.Language.ratStepFun`. -/
@[simp, grind =] lemma ratStepFun_apply (x : ℚ) : ratStepFun x = if x < 0 then 0 else 1 := rfl

/-- The graph of `FirstOrder.Language.ratStepFun` is definable over `Set.univ` in any ordered
first-order structure on `ℚ`. -/
theorem definable₂_graph_ratStepFun {L : Language} [L.Structure ℚ] [L.IsOrdered]
    [L.OrderedStructure ℚ] : (Set.univ : Set ℚ).Definable₂ L ratStepFun.graph :=
  definable₂_graph_iff_definableFun.mpr <|
    Set.DefinableFun.ite
      ((defProj (0 : Fin 1)).definable_lt (L.definableFun_const _ (mem_univ 0)))
      (L.definableFun_const _ (mem_univ 0)) (L.definableFun_const _ (mem_univ 1))

/-- Nontrivial active witness for the Monotonicity and Continuity Theorem on `(ℚ, ≤)`, exhibiting a
monotone definable step function with a genuine jump discontinuity at `0` and finite global
discontinuity locus. -/
theorem exists_nontrivial_definable_discontinuous_step_fun :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : DenselyOrdered M)
      (_ : TopologicalSpace M) (_ : OrderTopology M) (_ : L.Structure M) (_ : L.IsOrdered)
      (_ : L.OrderedStructure M) (_ : L.IsOMinimal M) (f : M → M),
      Nontrivial M ∧ (Set.univ : Set M).Definable₂ L f.graph ∧ Monotone f ∧
        (∃ x : M, ¬ ContinuousAt f x) ∧ {x : M | ¬ ContinuousAt f x}.Finite := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have _ : Language.order.IsOMinimal ℚ := isOMinimal_rat_order
  have hdef := definable₂_graph_ratStepFun (L := Language.order)
  have hmono : Monotone ratStepFun := fun x y hxy ↦ by
    simp only [ratStepFun_apply]; split_ifs with hx hy hy <;> linarith
  have hdisc0 : ¬ ContinuousAt ratStepFun 0 := fun hc0 ↦ by
    obtain ⟨a, _, ⟨ha, _⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hc0.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℚ) < ratStepFun 0)))
    have hval : (1 / 2 : ℚ) < ratStepFun (a / 2) := hab ⟨by linarith, by linarith⟩
    have hneg : a / 2 < 0 := by linarith
    simp only [ratStepFun_apply, hneg, ↓reduceIte] at hval; linarith
  exact ⟨Language.order, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    orderStructure ℚ, inferInstance, inferInstance, isOMinimal_rat_order, ratStepFun,
    inferInstance, hdef, hmono, ⟨0, hdisc0⟩, finite_not_continuousAt_of_definable₂_graph hdef⟩

end StepFunctionWitness

end FirstOrder.Language
