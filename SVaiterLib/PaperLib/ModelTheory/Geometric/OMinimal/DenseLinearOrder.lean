/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/Geometric/OMinimal/DenseLinearOrder.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/Geometric/OMinimal/DenseLinearOrder.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import TauCeti.ModelTheory.Order

import TauCeti.MeasureTheory.SetAlgebra

/-!
# Quantifier Elimination and O-Minimality for Dense Linear Orders

This module establishes Fourier–Motzkin quantifier elimination and o-minimality for dense linear
orders without endpoints, together with explicit positive and negative witnesses:

- Basic coordinate and parameter order loci (`FirstOrder.Language.basicOrderLoci`),
  Fourier–Motzkin quantifier elimination
  (`FirstOrder.Language.mem_generateSetAlgebra_basicOrderLoci_of_definable`,
  `FirstOrder.Language.mem_generateSetAlgebra_basicOrderLoci_fin_of_definable`), and o-minimality
  of dense linear orders without endpoints (`FirstOrder.Language.instIsOMinimalOrder`,
  `FirstOrder.Language.isOMinimal_rat_order`).
- Failure of o-minimality for `(ℚ, ≤, ℤ)` (`FirstOrder.Language.OrderUnaryPredRel`,
  `FirstOrder.Language.orderWithUnaryPred`, `FirstOrder.Language.ratOrderIntPredStructure`,
  `FirstOrder.Language.not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat`,
  `FirstOrder.Language.not_isOMinimal_ratOrderIntPred`).
- Nontrivial positive and negative witnesses for `FirstOrder.Language.IsOMinimal`,
  `Set.IsOpenIntervalOrRay`, and `Set.IsFiniteUnionOfPointsAndIntervals`.

## Main declarations

- `FirstOrder.Language.basicOrderLoci`,
  `FirstOrder.Language.mem_generateSetAlgebra_basicOrderLoci_of_definable`,
  `FirstOrder.Language.mem_generateSetAlgebra_basicOrderLoci_fin_of_definable`.
- `FirstOrder.Language.instIsOMinimalOrder`, `FirstOrder.Language.isOMinimal_rat_order`,
  `FirstOrder.Language.not_isOMinimal_ratOrderIntPred`.
- `FirstOrder.Language.exists_nontrivial_isOMinimal`,
  `FirstOrder.Language.exists_nontrivial_not_isOMinimal`.
- `Set.exists_nontrivial_isOpenIntervalOrRay`, `Set.exists_nontrivial_not_isOpenIntervalOrRay`,
  `Set.exists_nontrivial_isFiniteUnionOfPointsAndIntervals`,
  `Set.exists_nontrivial_not_isFiniteUnionOfPointsAndIntervals`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure MeasureTheory Set

section DLOQuantifierElimination

/-- The basic coordinate and parameter order loci generating quantifier-free definable sets in the
pure language of order $\mathcal{L}_{\le}$: $\{v : v_i \le v_j\}$, $\{v : v_i \le c\}$, and
$\{v : c \le v_i\}$ for $i, j \in \beta$ and $c \in M$. -/
def basicOrderLoci (M : Type*) [LE M] (β : Type*) : Set (Set (β → M)) :=
  {s | ∃ i j : β, s = {v | v i ≤ v j}} ∪
    {s | ∃ (i : β) (c : M), s = {v | v i ≤ c}} ∪
    {s | ∃ (i : β) (c : M), s = {v | c ≤ v i}}

/-- Definitional equality for `FirstOrder.Language.basicOrderLoci`. -/
lemma basicOrderLoci_def (M : Type*) [LE M] (β : Type*) :
    basicOrderLoci M β =
      ({s | ∃ i j : β, s = {v | v i ≤ v j}} ∪
        {s | ∃ (i : β) (c : M), s = {v | v i ≤ c}} ∪
        {s | ∃ (i : β) (c : M), s = {v | c ≤ v i}}) := rfl

/-- Membership characterization for `FirstOrder.Language.basicOrderLoci`. -/
@[simp, grind =]
lemma mem_basicOrderLoci_iff {M : Type*} [LE M] {β : Type*} {s : Set (β → M)} :
    s ∈ basicOrderLoci M β ↔
      (∃ i j : β, s = {v | v i ≤ v j}) ∨
        (∃ (i : β) (c : M), s = {v | v i ≤ c}) ∨
        ∃ (i : β) (c : M), s = {v | c ≤ v i} := by
  simp only [basicOrderLoci, mem_union, mem_ofPred_eq, or_assoc]

private def coordOrderLoci (M : Type*) [LE M] (β : Type*) : Set (Set (β → M)) :=
  {s | ∃ i j : β, s = {v | v i ≤ v j}}

private lemma coordOrderLoci_le_mem {M : Type*} [LE M] {β : Type*} (i j : β) :
    {v : β → M | v i ≤ v j} ∈ generateSetAlgebra (coordOrderLoci M β) :=
  self_subset_generateSetAlgebra ⟨i, j, rfl⟩

private lemma coordOrderLoci_lt_mem {M : Type*} [LinearOrder M] {β : Type*} (i j : β) :
    {v : β → M | v i < v j} ∈ generateSetAlgebra (coordOrderLoci M β) := by
  have h_eq : {v : β → M | v i < v j} = {v : β → M | v j ≤ v i}ᶜ := by ext v; simp
  exact h_eq ▸ isSetAlgebra_generateSetAlgebra.compl_mem (coordOrderLoci_le_mem j i)

private lemma coordOrderLoci_eq_mem {M : Type*} [LinearOrder M] {β : Type*} (i j : β) :
    {v : β → M | v i = v j} ∈ generateSetAlgebra (coordOrderLoci M β) := by
  have h_eq : {v : β → M | v i = v j} =
      {v : β → M | v i ≤ v j} ∩ {v : β → M | v j ≤ v i} := by ext v; exact le_antisymm_iff
  exact h_eq ▸ isSetAlgebra_generateSetAlgebra.inter_mem
    (coordOrderLoci_le_mem i j) (coordOrderLoci_le_mem j i)

private lemma preimage_comp_mem_generateSetAlgebra_coordOrderLoci {M : Type*} [LE M]
    {β γ : Type*} (f : γ → β) {s : Set (γ → M)}
    (hs : s ∈ generateSetAlgebra (coordOrderLoci M γ)) :
    (fun v : β → M ↦ v ∘ f) ⁻¹' s ∈ generateSetAlgebra (coordOrderLoci M β) :=
  (isSetAlgebra_generateSetAlgebra.preimage (fun v : β → M ↦ v ∘ f)).generateSetAlgebra_subset
    (by rintro _ ⟨i, j, rfl⟩; exact coordOrderLoci_le_mem (f i) (f j)) hs

private structure FiberClause (β M : Type*) where
  base : Set (β → M)
  eqs : List β
  lows : List β
  highs : List β

private def FiberClause.toSet {β M : Type*} [LT M] (C : FiberClause β M) :
    Set (Option β → M) :=
  {w | (w ∘ some) ∈ C.base ∧
    (∀ i ∈ C.eqs, w none = w (some i)) ∧
    (∀ i ∈ C.lows, w (some i) < w none) ∧
    (∀ i ∈ C.highs, w none < w (some i))}

private def FiberClause.inter {β M : Type*} (C₁ C₂ : FiberClause β M) : FiberClause β M :=
  ⟨C₁.base ∩ C₂.base, C₁.eqs ++ C₂.eqs, C₁.lows ++ C₂.lows, C₁.highs ++ C₂.highs⟩

private lemma FiberClause.toSet_inter {β M : Type*} [LT M] (C₁ C₂ : FiberClause β M) :
    (C₁.inter C₂).toSet = C₁.toSet ∩ C₂.toSet := by
  ext w
  simp only [FiberClause.toSet, FiberClause.inter, mem_inter_iff, mem_ofPred_eq, List.mem_append,
    or_imp, forall_and]
  tauto

private def FiberClause.Valid {M : Type*} [LE M] {β : Type*} (C : FiberClause β M) : Prop :=
  C.base ∈ generateSetAlgebra (coordOrderLoci M β)

private def clausesUnion {β M : Type*} [LT M] (L : List (FiberClause β M)) :
    Set (Option β → M) :=
  ⋃ C ∈ L, C.toSet

private def clausesInter {β M : Type*} (L₁ L₂ : List (FiberClause β M)) :
    List (FiberClause β M) :=
  L₁.flatMap fun C₁ ↦ L₂.map fun C₂ ↦ C₁.inter C₂

private lemma clausesUnion_clausesInter {β M : Type*} [LT M]
    (L₁ L₂ : List (FiberClause β M)) :
    clausesUnion (clausesInter L₁ L₂) = clausesUnion L₁ ∩ clausesUnion L₂ := by
  ext w
  simp only [clausesUnion, clausesInter, mem_iUnion, List.mem_flatMap, List.mem_map, mem_inter_iff]
  constructor
  · rintro ⟨_, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, hw⟩
    rw [FiberClause.toSet_inter] at hw
    exact ⟨⟨C₁, hC₁, hw.1⟩, ⟨C₂, hC₂, hw.2⟩⟩
  · rintro ⟨⟨C₁, hC₁, hw₁⟩, ⟨C₂, hC₂, hw₂⟩⟩
    exact ⟨C₁.inter C₂, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, (FiberClause.toSet_inter C₁ C₂).symm ▸ ⟨hw₁, hw₂⟩⟩

private lemma valid_clausesInter {M : Type*} [LE M] {β : Type*}
    {L₁ L₂ : List (FiberClause β M)} (h₁ : ∀ C ∈ L₁, C.Valid) (h₂ : ∀ C ∈ L₂, C.Valid) :
    ∀ C ∈ clausesInter L₁ L₂, C.Valid := by
  intro C hC
  simp only [clausesInter, List.mem_flatMap, List.mem_map] at hC
  rcases hC with ⟨C₁, hC₁, C₂, hC₂, rfl⟩
  exact isSetAlgebra_generateSetAlgebra.inter_mem (h₁ C₁ hC₁) (h₂ C₂ hC₂)

private lemma clausesUnion_append {β M : Type*} [LT M]
    (L₁ L₂ : List (FiberClause β M)) :
    clausesUnion (L₁ ++ L₂) = clausesUnion L₁ ∪ clausesUnion L₂ := by
  ext w
  simp only [clausesUnion, mem_iUnion, List.mem_append, mem_union]
  exact ⟨fun ⟨C, hC, hw⟩ ↦ hC.elim (fun h ↦ Or.inl ⟨C, h, hw⟩) fun h ↦ Or.inr ⟨C, h, hw⟩,
    fun h ↦ h.elim (fun ⟨C, h, hw⟩ ↦ ⟨C, Or.inl h, hw⟩) fun ⟨C, h, hw⟩ ↦ ⟨C, Or.inr h, hw⟩⟩

private lemma exists_clausesUnion_compl_list {M : Type*} [LinearOrder M] {β : Type*}
    (P : (Option β → M) → β → Prop) (neg : β → List (FiberClause β M))
    (hvalid : ∀ i, ∀ D ∈ neg i, D.Valid)
    (hneg : ∀ (w : Option β → M) (i : β), ¬ P w i ↔ w ∈ clausesUnion (neg i))
    (l : List β) :
    ∃ L : List (FiberClause β M), (∀ D ∈ L, D.Valid) ∧
      {w : Option β → M | ∀ i ∈ l, P w i}ᶜ = clausesUnion L := by
  induction l with
  | nil => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by ext w; simp [clausesUnion]⟩
  | cons i l ih =>
    obtain ⟨L', hL', hL'eq⟩ := ih
    refine ⟨neg i ++ L', fun D hD ↦ (List.mem_append.mp hD).elim (hvalid i D) (hL' D), ?_⟩
    have h_step : {w : Option β → M | ∀ j ∈ i :: l, P w j}ᶜ =
        {w | ¬ P w i} ∪ {w | ∀ j ∈ l, P w j}ᶜ := by
      ext w
      simp only [mem_compl_iff, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, mem_union]
      tauto
    have h_head : {w : Option β → M | ¬ P w i} = clausesUnion (neg i) := Set.ext fun w ↦ hneg w i
    rw [h_step, h_head, hL'eq, clausesUnion_append]

private lemma exists_clausesUnion_eq_compl_clause {M : Type*} [LinearOrder M] {β : Type*}
    {C : FiberClause β M} (hC : C.Valid) :
    ∃ L : List (FiberClause β M), (∀ D ∈ L, D.Valid) ∧ C.toSetᶜ = clausesUnion L := by
  rcases C with ⟨B, eqs, lows, highs⟩
  have huniv : ∀ {e lo hi : List β}, (⟨Set.univ, e, lo, hi⟩ : FiberClause β M).Valid :=
    isSetAlgebra_generateSetAlgebra.univ_mem
  have huniv2 : ∀ {e₁ lo₁ hi₁ e₂ lo₂ hi₂ : List β},
      ∀ D ∈ ([⟨Set.univ, e₁, lo₁, hi₁⟩, ⟨Set.univ, e₂, lo₂, hi₂⟩] : List (FiberClause β M)),
        D.Valid := by
    intro _ _ _ _ _ _ D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact huniv
    · rcases List.mem_singleton.mp hD' with rfl; exact huniv
  obtain ⟨L₂, hL₂, h₂⟩ := exists_clausesUnion_compl_list (fun w i ↦ w none = w (some i))
    (fun i ↦ [⟨Set.univ, [], [i], []⟩, ⟨Set.univ, [], [], [i]⟩]) (fun _ ↦ huniv2)
    (fun w i ↦ by
      rw [← ne_eq, ne_iff_lt_or_gt]
      simp [clausesUnion, FiberClause.toSet, or_comm]) eqs
  obtain ⟨L₃, hL₃, h₃⟩ := exists_clausesUnion_compl_list (fun w i ↦ w (some i) < w none)
    (fun i ↦ [⟨Set.univ, [i], [], []⟩, ⟨Set.univ, [], [], [i]⟩]) (fun _ ↦ huniv2)
    (fun w i ↦ by simp [clausesUnion, FiberClause.toSet, le_iff_eq_or_lt]) lows
  obtain ⟨L₄, hL₄, h₄⟩ := exists_clausesUnion_compl_list (fun w i ↦ w none < w (some i))
    (fun i ↦ [⟨Set.univ, [i], [], []⟩, ⟨Set.univ, [], [i], []⟩]) (fun _ ↦ huniv2)
    (fun w i ↦ by simp [clausesUnion, FiberClause.toSet, le_iff_eq_or_lt, eq_comm]) highs
  let L₁ : List (FiberClause β M) := [⟨Bᶜ, [], [], []⟩]
  have hL₁ : ∀ D ∈ L₁, D.Valid := fun D hD ↦ by
    rcases List.mem_singleton.mp hD with rfl
    exact isSetAlgebra_generateSetAlgebra.compl_mem hC
  have h₁ : {w : Option β → M | (w ∘ some) ∈ B}ᶜ = clausesUnion L₁ := by
    ext w; simp [L₁, clausesUnion, FiberClause.toSet]
  refine ⟨((L₁ ++ L₂) ++ L₃) ++ L₄, fun D hD ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hD with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact hL₁ D h
        · exact hL₂ D h
      · exact hL₃ D h
    · exact hL₄ D h
  · have hdecomp : (FiberClause.toSet ⟨B, eqs, lows, highs⟩) =
        {w | (w ∘ some) ∈ B} ∩ {w | ∀ i ∈ eqs, w none = w (some i)} ∩
          {w | ∀ i ∈ lows, w (some i) < w none} ∩ {w | ∀ i ∈ highs, w none < w (some i)} := by
      ext w; simp only [FiberClause.toSet, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hdecomp, compl_inter, compl_inter, compl_inter, h₁, h₂, h₃, h₄,
      ← clausesUnion_append, ← clausesUnion_append, ← clausesUnion_append]

private lemma isSetAlgebra_fiberDNF {M : Type*} [LinearOrder M] (β : Type*) :
    IsSetAlgebra {S : Set (Option β → M) |
      ∃ L : List (FiberClause β M), (∀ C ∈ L, C.Valid) ∧ S = clausesUnion L} where
  empty_mem := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp [clausesUnion]⟩
  union_mem := by
    rintro S₁ S₂ ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, rfl⟩
    exact ⟨L₁ ++ L₂, fun C hC ↦ (List.mem_append.mp hC).elim (hL₁ C) (hL₂ C),
      (clausesUnion_append L₁ L₂).symm⟩
  compl_mem := by
    rintro S ⟨L, hL, rfl⟩
    induction L with
    | nil =>
      refine ⟨[⟨Set.univ, [], [], []⟩], fun C hC ↦ ?_,
        by ext w; simp [clausesUnion, FiberClause.toSet]⟩
      rcases List.mem_singleton.mp hC with rfl
      exact isSetAlgebra_generateSetAlgebra.univ_mem
    | cons C L ih =>
      obtain ⟨L₁, hL₁, hL₁_eq⟩ := exists_clausesUnion_eq_compl_clause (hL C List.mem_cons_self)
      obtain ⟨L₂, hL₂, hL₂_eq⟩ := ih fun D hD ↦ hL D (List.mem_cons_of_mem C hD)
      refine ⟨clausesInter L₁ L₂, valid_clausesInter hL₁ hL₂, ?_⟩
      have h_cons : clausesUnion (C :: L) = C.toSet ∪ clausesUnion L := by
        ext w; simp [clausesUnion]
      rw [h_cons, compl_union, hL₁_eq, hL₂_eq, clausesUnion_clausesInter]

private lemma coordOrderLoci_option_subset_fiberDNF {M : Type*} [LinearOrder M] (β : Type*) :
    coordOrderLoci M (Option β) ⊆ {S : Set (Option β → M) |
      ∃ L : List (FiberClause β M), (∀ C ∈ L, C.Valid) ∧ S = clausesUnion L} := by
  rintro _ ⟨o₁, o₂, rfl⟩
  have huniv : ∀ {e lo hi : List β}, (⟨Set.univ, e, lo, hi⟩ : FiberClause β M).Valid :=
    isSetAlgebra_generateSetAlgebra.univ_mem
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      refine ⟨[⟨Set.univ, [], [], []⟩], fun C hC ↦ ?_,
        by ext w; simp [clausesUnion, FiberClause.toSet]⟩
      rcases List.mem_singleton.mp hC with rfl; exact huniv
    | some j =>
      refine ⟨[⟨Set.univ, [j], [], []⟩, ⟨Set.univ, [], [], [j]⟩], fun C hC ↦ ?_,
        by ext w; simp [clausesUnion, FiberClause.toSet, le_iff_eq_or_lt]⟩
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact huniv
      · rcases List.mem_singleton.mp hC' with rfl; exact huniv
  | some i =>
    cases o₂ with
    | none =>
      refine ⟨[⟨Set.univ, [i], [], []⟩, ⟨Set.univ, [], [i], []⟩], fun C hC ↦ ?_,
        by ext w; simp [clausesUnion, FiberClause.toSet, le_iff_eq_or_lt, eq_comm]⟩
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact huniv
      · rcases List.mem_singleton.mp hC' with rfl; exact huniv
    | some j =>
      refine ⟨[⟨{v | v i ≤ v j}, [], [], []⟩], fun C hC ↦ ?_,
        by ext w; simp [clausesUnion, FiberClause.toSet]⟩
      rcases List.mem_singleton.mp hC with rfl; exact coordOrderLoci_le_mem i j

private lemma list_forall_mem_setAlgebra {α : Type*} {𝒜 : Set (Set α)}
    (h𝒜 : IsSetAlgebra 𝒜) {ι : Type*} (l : List ι) (f : ι → Set α)
    (hf : ∀ i ∈ l, f i ∈ 𝒜) : {x : α | ∀ i ∈ l, x ∈ f i} ∈ 𝒜 := by
  induction l with
  | nil =>
    have h_eq : {x : α | ∀ i ∈ ([] : List ι), x ∈ f i} = Set.univ := by simp
    exact h_eq ▸ h𝒜.univ_mem
  | cons i l ih =>
    have h_eq : {x : α | ∀ j ∈ i :: l, x ∈ f j} = f i ∩ {x : α | ∀ j ∈ l, x ∈ f j} := by
      ext x; simp
    exact h_eq ▸ h𝒜.inter_mem (hf i List.mem_cons_self)
      (ih fun j hj ↦ hf j (List.mem_cons_of_mem i hj))

private lemma exists_gt_and_lt_list_iff {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [NoTopOrder M] [NoBotOrder M] [Nonempty M] (as bs : List M) :
    (∃ y : M, (∀ a ∈ as, a < y) ∧ (∀ b ∈ bs, y < b)) ↔
      ∀ a ∈ as, ∀ b ∈ bs, a < b := by
  refine ⟨fun ⟨y, hay, hyb⟩ a ha b hb ↦ (hay a ha).trans (hyb b hb), fun hab ↦ ?_⟩
  classical
  have := NoTopOrder.to_noMaxOrder M
  have := NoBotOrder.to_noMinOrder M
  rcases as.toFinset.eq_empty_or_nonempty with has | has
  · rw [List.toFinset_eq_empty_iff] at has; subst has
    rcases bs.toFinset.eq_empty_or_nonempty with hbs | hbs
    · rw [List.toFinset_eq_empty_iff] at hbs; subst hbs
      obtain ⟨y⟩ := ‹Nonempty M›; exact ⟨y, by simp, by simp⟩
    · obtain ⟨y, hy⟩ := exists_lt (bs.toFinset.min' hbs)
      exact ⟨y, by simp, fun b hb ↦
        hy.trans_le (Finset.min'_le _ _ (List.mem_toFinset.mpr hb))⟩
  · rcases bs.toFinset.eq_empty_or_nonempty with hbs | hbs
    · rw [List.toFinset_eq_empty_iff] at hbs; subst hbs
      obtain ⟨y, hy⟩ := exists_gt (as.toFinset.max' has)
      exact ⟨y, fun a ha ↦
        (Finset.le_max' _ _ (List.mem_toFinset.mpr ha)).trans_lt hy, by simp⟩
    · obtain ⟨y, hay, hyb⟩ := exists_between
        (hab _ (List.mem_toFinset.mp (Finset.max'_mem _ has))
          _ (List.mem_toFinset.mp (Finset.min'_mem _ hbs)))
      exact ⟨y, fun a ha ↦ (Finset.le_max' _ _ (List.mem_toFinset.mpr ha)).trans_lt hay,
        fun b hb ↦ hyb.trans_le (Finset.min'_le _ _ (List.mem_toFinset.mpr hb))⟩

private lemma fiberClause_proj_mem {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [NoTopOrder M] [NoBotOrder M] [Nonempty M] {β : Type*} {C : FiberClause β M}
    (hC : C.Valid) :
    {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ C.toSet} ∈
      generateSetAlgebra (coordOrderLoci M β) := by
  have h_some : ∀ (v : β → M) (y : M), ((fun o ↦ Option.elim o y v) ∘ some) = v := fun _ _ ↦ rfl
  cases heqs : C.eqs with
  | cons i₀ eqs' =>
    have h_eq : {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ C.toSet} =
        C.base ∩ {v | ∀ i ∈ eqs', v i₀ = v i} ∩
          {v | ∀ i ∈ C.lows, v i < v i₀} ∩ {v | ∀ i ∈ C.highs, v i₀ < v i} := by
      ext v
      simp only [FiberClause.toSet, heqs, h_some, Option.elim_none, Option.elim_some,
        List.mem_cons, forall_eq_or_imp, mem_inter_iff, mem_ofPred_eq]
      refine ⟨?_, fun ⟨⟨⟨hb, heq'⟩, hlow⟩, hhigh⟩ ↦ ⟨v i₀, hb, ⟨rfl, heq'⟩, hlow, hhigh⟩⟩
      rintro ⟨y, hb, ⟨hy, heq'⟩, hlow, hhigh⟩
      subst hy
      exact ⟨⟨⟨hb, heq'⟩, hlow⟩, hhigh⟩
    rw [h_eq]
    exact isSetAlgebra_generateSetAlgebra.inter_mem
      (isSetAlgebra_generateSetAlgebra.inter_mem
        (isSetAlgebra_generateSetAlgebra.inter_mem hC
          (list_forall_mem_setAlgebra isSetAlgebra_generateSetAlgebra eqs'
            (fun i ↦ {v : β → M | v i₀ = v i}) fun i _ ↦ coordOrderLoci_eq_mem i₀ i))
        (list_forall_mem_setAlgebra isSetAlgebra_generateSetAlgebra C.lows
          (fun i ↦ {v : β → M | v i < v i₀}) fun i _ ↦ coordOrderLoci_lt_mem i i₀))
      (list_forall_mem_setAlgebra isSetAlgebra_generateSetAlgebra C.highs
        (fun i ↦ {v : β → M | v i₀ < v i}) fun i _ ↦ coordOrderLoci_lt_mem i₀ i)
  | nil =>
    have h_eq : {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ C.toSet} =
        C.base ∩ {v | ∀ i ∈ C.lows, ∀ j ∈ C.highs, v i < v j} := by
      ext v
      simp only [FiberClause.toSet, heqs, h_some, Option.elim_none, Option.elim_some,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, mem_inter_iff, mem_ofPred_eq]
      have hfm := exists_gt_and_lt_list_iff (C.lows.map v) (C.highs.map v)
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hfm
      exact ⟨fun ⟨y, hb, hlow, hhigh⟩ ↦ ⟨hb, hfm.mp ⟨y, hlow, hhigh⟩⟩,
        fun ⟨hb, hij⟩ ↦ let ⟨y, hlow, hhigh⟩ := hfm.mpr hij; ⟨y, hb, hlow, hhigh⟩⟩
    rw [h_eq]
    refine isSetAlgebra_generateSetAlgebra.inter_mem hC ?_
    exact list_forall_mem_setAlgebra isSetAlgebra_generateSetAlgebra C.lows
      (fun i ↦ {v : β → M | ∀ j ∈ C.highs, v i < v j}) fun i _ ↦
      list_forall_mem_setAlgebra isSetAlgebra_generateSetAlgebra C.highs
        (fun j ↦ {v : β → M | v i < v j}) fun j _ ↦ coordOrderLoci_lt_mem i j

private lemma clausesUnion_proj_mem {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [NoTopOrder M] [NoBotOrder M] [Nonempty M] {β : Type*}
    (L : List (FiberClause β M)) (hL : ∀ C ∈ L, C.Valid) :
    {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ clausesUnion L} ∈
      generateSetAlgebra (coordOrderLoci M β) := by
  induction L with
  | nil =>
    have h_eq : {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ clausesUnion []} = ∅ := by
      ext v; simp [clausesUnion]
    exact h_eq ▸ isSetAlgebra_generateSetAlgebra.empty_mem
  | cons C L ih =>
    have h_eq : {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ clausesUnion (C :: L)} =
        {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ C.toSet} ∪
          {v : β → M | ∃ y : M, (fun o ↦ Option.elim o y v) ∈ clausesUnion L} := by
      ext v
      simp only [clausesUnion, mem_iUnion, List.mem_cons, mem_union, mem_ofPred_eq]
      exact ⟨fun ⟨y, D, hD, hy⟩ ↦ hD.elim (fun hDC ↦ Or.inl ⟨y, hDC ▸ hy⟩)
          fun hDL ↦ Or.inr ⟨y, D, hDL, hy⟩,
        fun h ↦ h.elim (fun ⟨y, hy⟩ ↦ ⟨y, C, Or.inl rfl, hy⟩)
          fun ⟨y, D, hDL, hy⟩ ↦ ⟨y, D, Or.inr hDL, hy⟩⟩
    exact h_eq ▸ isSetAlgebra_generateSetAlgebra.union_mem
      (fiberClause_proj_mem (hL C List.mem_cons_self))
      (ih fun D hD ↦ hL D (List.mem_cons_of_mem C hD))

private lemma realize_boundedFormula_mem_coordOrderLoci {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [NoTopOrder M] [NoBotOrder M] [Nonempty M]
    [Language.order.Structure M] [Language.order.OrderedStructure M] {γ : Type*} :
    ∀ {k : ℕ} (φ : Language.order.BoundedFormula γ k),
      {w : γ ⊕ Fin k → M | φ.Realize (w ∘ Sum.inl) (w ∘ Sum.inr)} ∈
        generateSetAlgebra (coordOrderLoci M (γ ⊕ Fin k))
  | _, .falsum => isSetAlgebra_generateSetAlgebra.empty_mem
  | k, .equal t₁ t₂ => by
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var i =>
      cases t₂ with
      | func f _ => exact Empty.elim f
      | var j =>
        have h_eq : {w : γ ⊕ Fin k → M |
            BoundedFormula.Realize (L := Language.order)
              (BoundedFormula.equal (Term.var i) (Term.var j))
              (w ∘ Sum.inl) (w ∘ Sum.inr)} = {w | w i = w j} := by
          ext w; simp [BoundedFormula.Realize, Sum.elim_comp_inl_inr]
        exact h_eq ▸ coordOrderLoci_eq_mem i j
  | k, .rel R ts => by
    cases R
    cases h0 : ts 0 with
    | func f _ => exact Empty.elim f
    | var i =>
      cases h1 : ts 1 with
      | func f _ => exact Empty.elim f
      | var j =>
        have h_eq : {w : γ ⊕ Fin k → M |
            BoundedFormula.Realize (L := Language.order) (BoundedFormula.rel orderRel.le ts)
              (w ∘ Sum.inl) (w ∘ Sum.inr)} = {w | w i ≤ w j} := by
          ext w
          have hrel := OrderedStructure.relMap_leSymb (L := Language.order)
            (fun r : Fin 2 ↦ (ts r).realize w)
          change RelMap (L := Language.order) orderRel.le
            (fun r : Fin 2 ↦ (ts r).realize w) ↔ _ at hrel
          simp only [BoundedFormula.Realize, Sum.elim_comp_inl_inr, mem_ofPred_eq, hrel, h0, h1,
            Term.realize_var]
        exact h_eq ▸ coordOrderLoci_le_mem i j
  | k, .imp φ₁ φ₂ => by
    have h_eq : {w : γ ⊕ Fin k → M |
        BoundedFormula.Realize (L := Language.order) (φ₁.imp φ₂)
          (w ∘ Sum.inl) (w ∘ Sum.inr)} =
        {w | φ₁.Realize (w ∘ Sum.inl) (w ∘ Sum.inr)}ᶜ ∪
          {w | φ₂.Realize (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
      ext w; simp [BoundedFormula.Realize, imp_iff_not_or]
    exact h_eq ▸ isSetAlgebra_generateSetAlgebra.union_mem
      (isSetAlgebra_generateSetAlgebra.compl_mem (realize_boundedFormula_mem_coordOrderLoci φ₁))
      (realize_boundedFormula_mem_coordOrderLoci φ₂)
  | k, .all φ => by
    let f : γ ⊕ Fin (k + 1) → Option (γ ⊕ Fin k) :=
      Sum.elim (fun c ↦ some (Sum.inl c))
        (Fin.lastCases none fun j ↦ some (Sum.inr j))
    have hpull : (fun u : Option (γ ⊕ Fin k) → M ↦ u ∘ f) ⁻¹'
        {w : γ ⊕ Fin (k + 1) → M | φ.Realize (w ∘ Sum.inl) (w ∘ Sum.inr)}ᶜ ∈
        generateSetAlgebra (coordOrderLoci M (Option (γ ⊕ Fin k))) :=
      preimage_comp_mem_generateSetAlgebra_coordOrderLoci f
        (isSetAlgebra_generateSetAlgebra.compl_mem (realize_boundedFormula_mem_coordOrderLoci φ))
    obtain ⟨L, hL, hLeq⟩ := (isSetAlgebra_fiberDNF (γ ⊕ Fin k)).generateSetAlgebra_subset
      (coordOrderLoci_option_subset_fiberDNF (γ ⊕ Fin k)) hpull
    have hproj := isSetAlgebra_generateSetAlgebra.compl_mem (clausesUnion_proj_mem (M := M) L hL)
    rw [← hLeq] at hproj
    refine Eq.mp ?_ hproj
    congr 1; ext w
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, mem_preimage, BoundedFormula.realize_all]
    refine forall_congr' fun y ↦ ?_
    rw [not_not]
    have hinl : ((fun o ↦ Option.elim o y w) ∘ f) ∘ Sum.inl = w ∘ Sum.inl := rfl
    have hinr : ((fun o ↦ Option.elim o y w) ∘ f) ∘ Sum.inr = Fin.snoc (w ∘ Sum.inr) y := by
      ext i; refine Fin.lastCases (by simp [f]) (fun j ↦ by simp [f]) i
    rw [hinl, hinr]

/-- **Quantifier elimination for dense linear orders without endpoints.** In any nonempty dense
linear order `M` without endpoints equipped with a compatible `Language.order`-structure, every
subset of `α → M` definable over an arbitrary parameter set `A : Set M` belongs to the algebra of
sets generated by `FirstOrder.Language.basicOrderLoci M α`. -/
theorem mem_generateSetAlgebra_basicOrderLoci_of_definable {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [NoTopOrder M] [NoBotOrder M] [Nonempty M]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    {α : Type*} {A : Set M} {s : Set (α → M)} (hs : A.Definable Language.order s) :
    s ∈ generateSetAlgebra (basicOrderLoci M α) := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.mp hs
  have hφ := realize_boundedFormula_mem_coordOrderLoci (M := M) (k := 0) φ
  let g : (α → M) → ((A ⊕ α) ⊕ Fin 0 → M) :=
    fun v ↦ Sum.elim (Sum.elim Subtype.val v) finZeroElim
  have hg_mem : g ⁻¹' {w : (A ⊕ α) ⊕ Fin 0 → M |
      BoundedFormula.Realize φ (w ∘ Sum.inl) (w ∘ Sum.inr)} ∈
      generateSetAlgebra (basicOrderLoci M α) := by
    refine (isSetAlgebra_generateSetAlgebra.preimage g).generateSetAlgebra_subset ?_ hφ
    rintro _ ⟨x, y, rfl⟩
    change g ⁻¹' {w | w x ≤ w y} ∈ generateSetAlgebra (basicOrderLoci M α)
    rcases x with (⟨c₁, _⟩ | i) | z
    · rcases y with (⟨c₂, _⟩ | j) | z
      · by_cases hc : c₁ ≤ c₂
        · have h_eq : g ⁻¹' {w : (A ⊕ α) ⊕ Fin 0 → M |
              w (Sum.inl (Sum.inl ⟨c₁, ‹_›⟩)) ≤ w (Sum.inl (Sum.inl ⟨c₂, ‹_›⟩))} = Set.univ := by
            ext v; simp [g, hc]
          rw [h_eq]; exact isSetAlgebra_generateSetAlgebra.univ_mem
        · have h_eq : g ⁻¹' {w : (A ⊕ α) ⊕ Fin 0 → M |
              w (Sum.inl (Sum.inl ⟨c₁, ‹_›⟩)) ≤ w (Sum.inl (Sum.inl ⟨c₂, ‹_›⟩))} = ∅ := by
            ext v; simp [g, hc]
          rw [h_eq]; exact isSetAlgebra_generateSetAlgebra.empty_mem
      · exact self_subset_generateSetAlgebra
          (mem_basicOrderLoci_iff.mpr (Or.inr (Or.inr ⟨j, c₁, rfl⟩)))
      · exact Fin.elim0 z
    · rcases y with (⟨c₂, _⟩ | j) | z
      · exact self_subset_generateSetAlgebra
          (mem_basicOrderLoci_iff.mpr (Or.inr (Or.inl ⟨i, c₂, rfl⟩)))
      · exact self_subset_generateSetAlgebra (mem_basicOrderLoci_iff.mpr (Or.inl ⟨i, j, rfl⟩))
      · exact Fin.elim0 z
    · exact Fin.elim0 z
  have h_eq_set : {v : α → M | φ.Realize (Sum.elim Subtype.val v)} =
      g ⁻¹' {w : (A ⊕ α) ⊕ Fin 0 → M |
        BoundedFormula.Realize φ (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
    ext v
    simp only [mem_preimage, mem_ofPred_eq, Formula.Realize]
    have hinr : g v ∘ Sum.inr = default := Subsingleton.elim _ _
    rw [hinr]; rfl
  rwa [h_eq_set]

/-- Finite-tuple specialization of quantifier elimination for dense linear orders without
endpoints on `Fin n → M`. -/
theorem mem_generateSetAlgebra_basicOrderLoci_fin_of_definable {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [NoTopOrder M] [NoBotOrder M] [Nonempty M]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    {n : ℕ} {s : Set (Fin n → M)} (hs : (Set.univ : Set M).Definable Language.order s) :
    s ∈ generateSetAlgebra (basicOrderLoci M (Fin n)) :=
  mem_generateSetAlgebra_basicOrderLoci_of_definable hs

/-- Every nonempty dense linear order without endpoints is o-minimal in the pure relational
language of order `FirstOrder.Language.order`. -/
instance instIsOMinimalOrder (M : Type*) [LinearOrder M] [DenselyOrdered M]
    [NoTopOrder M] [NoBotOrder M] [Nonempty M]
    [Language.order.Structure M] [Language.order.OrderedStructure M] :
    Language.order.IsOMinimal M where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ := by
    intro s hs
    have hmem := mem_generateSetAlgebra_basicOrderLoci_fin_of_definable (n := 1) hs
    let eval0 : M → (Fin 1 → M) := fun x _ ↦ x
    have h_alg : IsSetAlgebra {T : Set (Fin 1 → M) |
        (eval0 ⁻¹' T).IsFiniteUnionOfPointsAndIntervals} :=
      Set.isSetAlgebra_isFiniteUnionOfPointsAndIntervals.preimage eval0
    change (eval0 ⁻¹' {x : Fin 1 → M | x 0 ∈ s}).IsFiniteUnionOfPointsAndIntervals
    refine h_alg.generateSetAlgebra_subset ?_ hmem
    intro T hT
    rcases mem_basicOrderLoci_iff.mp hT with ⟨i, j, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, c, rfl⟩
    · fin_cases i; fin_cases j
      change (eval0 ⁻¹' {v : Fin 1 → M | v 0 ≤ v 0}).IsFiniteUnionOfPointsAndIntervals
      have h_eq : eval0 ⁻¹' {v : Fin 1 → M | v 0 ≤ v 0} = Set.univ := by ext x; simp [eval0]
      exact h_eq ▸ .univ
    · fin_cases i; exact Set.IsFiniteUnionOfPointsAndIntervals.Iic c
    · fin_cases i; exact Set.IsFiniteUnionOfPointsAndIntervals.Ici c

/-- `(ℚ, ≤)` equipped with its canonical `Language.order`-structure is o-minimal. -/
theorem isOMinimal_rat_order :
    @IsOMinimal Language.order ℚ _ (orderStructure ℚ) := by
  let := orderStructure ℚ; infer_instance

/-- Relation symbols for the language of order expanded by one unary relation symbol. -/
inductive OrderUnaryPredRel : ℕ → Type
  | /-- The binary order relation symbol. -/
    le : OrderUnaryPredRel 2
  | /-- The distinguished unary predicate symbol. -/
    pred : OrderUnaryPredRel 1
  deriving DecidableEq

/-- The relational language expanding `FirstOrder.Language.order` by a single unary predicate
symbol. -/
def orderWithUnaryPred : Language :=
  ⟨fun _ ↦ Empty, OrderUnaryPredRel⟩
  deriving IsRelational

/-- Definitional equality for `FirstOrder.Language.orderWithUnaryPred`. -/
lemma orderWithUnaryPred_def :
    orderWithUnaryPred = ⟨fun _ ↦ Empty, OrderUnaryPredRel⟩ := rfl

/-- `FirstOrder.Language.orderWithUnaryPred` carries the canonical binary order symbol. -/
instance instIsOrderedOrderWithUnaryPred : IsOrdered orderWithUnaryPred := ⟨.le⟩

/-- Structure on `ℚ` in `FirstOrder.Language.orderWithUnaryPred` interpreting `≤` as the standard
order and the unary predicate as the integer locus `ℤ ⊆ ℚ`. -/
@[instance_reducible]
def ratOrderIntPredStructure : orderWithUnaryPred.Structure ℚ where
  RelMap
    | .le, x => x 0 ≤ x 1
    | .pred, x => x 0 ∈ Set.range (Int.cast : ℤ → ℚ)

/-- Compatibility of `FirstOrder.Language.ratOrderIntPredStructure` with `≤` on `ℚ`. -/
theorem orderedStructure_ratOrderIntPredStructure :
    @OrderedStructure orderWithUnaryPred ℚ _ _ ratOrderIntPredStructure :=
  @OrderedStructure.mk _ _ _ _ ratOrderIntPredStructure fun _ ↦ Iff.rfl

/-- The subset `Set.range (Int.cast : ℤ → ℚ)` is not a finite union of points and open intervals
in `ℚ`. -/
theorem not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat :
    ¬ (Set.range (Int.cast : ℤ → ℚ)).IsFiniteUnionOfPointsAndIntervals := by
  intro hfin
  have hinf : (Set.range (Int.cast : ℤ → ℚ)).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, b, hab, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.mp hinf
  obtain ⟨x, hx⟩ := exists_between hab
  obtain ⟨m, rfl⟩ : x ∈ Set.range (Int.cast : ℤ → ℚ) := hsub hx
  obtain ⟨y, hay, hyx⟩ := exists_between hx.1
  obtain ⟨k, rfl⟩ : y ∈ Set.range (Int.cast : ℤ → ℚ) := hsub ⟨hay, hyx.trans hx.2⟩
  have hkm1 : (k : ℚ) + 1 ≤ (m : ℚ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_lt.mp hyx)
  let q : ℚ := (k : ℚ) + 1 / 2
  have hkq : (k : ℚ) < q := by linarith [show q = (k : ℚ) + 1 / 2 from rfl]
  have hqm : q < (m : ℚ) := by linarith [show q = (k : ℚ) + 1 / 2 from rfl]
  obtain ⟨r, hr⟩ : q ∈ Set.range (Int.cast : ℤ → ℚ) := hsub ⟨hay.trans hkq, hqm.trans hx.2⟩
  have h2q : (2 * r : ℚ) = 2 * (k : ℚ) + 1 := by dsimp [q] at hr; linarith
  have h2z : 2 * r = 2 * k + 1 := by exact_mod_cast h2q
  omega

/-- Expanding `(ℚ, ≤)` by a unary relation symbol interpreted as `ℤ ⊆ ℚ` yields an ordered structure
that is not o-minimal. -/
theorem not_isOMinimal_ratOrderIntPred :
    ¬ @IsOMinimal orderWithUnaryPred ℚ _ ratOrderIntPredStructure := by
  let := ratOrderIntPredStructure
  intro _
  have hdef0 : (∅ : Set ℚ).Definable₁ orderWithUnaryPred (Set.range (Int.cast : ℤ → ℚ)) := by
    rw [Set.Definable₁, Set.empty_definable_iff]
    exact ⟨Relations.formula₁ OrderUnaryPredRel.pred (Term.var 0), rfl⟩
  exact not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat
    hdef0.isFiniteUnionOfPointsAndIntervals

/-- Nontrivial positive witness for `FirstOrder.Language.IsOMinimal`. -/
theorem exists_nontrivial_isOMinimal :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : L.Structure M),
      Nontrivial M ∧ L.IsOMinimal M :=
  ⟨Language.order, ℚ, inferInstance, orderStructure ℚ, inferInstance, isOMinimal_rat_order⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsOMinimal` on an ordered structure. -/
theorem exists_nontrivial_not_isOMinimal :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : L.Structure M) (_ : IsOrdered L),
      Nontrivial M ∧ L.OrderedStructure M ∧ ¬ L.IsOMinimal M :=
  ⟨orderWithUnaryPred, ℚ, inferInstance, ratOrderIntPredStructure, inferInstance, inferInstance,
    orderedStructure_ratOrderIntPredStructure, not_isOMinimal_ratOrderIntPred⟩

end DLOQuantifierElimination

end FirstOrder.Language

namespace Set

section IntervalWitnesses

/-- Nontrivial positive witness for `Set.IsOpenIntervalOrRay` on `ℚ`. -/
theorem exists_nontrivial_isOpenIntervalOrRay :
    ∃ (M : Type) (_ : LinearOrder M) (I : Set M), Nontrivial M ∧ I.IsOpenIntervalOrRay :=
  ⟨ℚ, inferInstance, Set.Ioo 0 1, inferInstance, .Ioo 0 1⟩

/-- Nontrivial negative witness for `Set.IsOpenIntervalOrRay` on `ℚ`. -/
theorem exists_nontrivial_not_isOpenIntervalOrRay :
    ∃ (M : Type) (_ : LinearOrder M) (I : Set M), Nontrivial M ∧ ¬ I.IsOpenIntervalOrRay := by
  refine ⟨ℚ, inferInstance, {(0 : ℚ)}, inferInstance, ?_⟩
  rintro (h | h | ⟨b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩)
  · exact singleton_ne_empty (0 : ℚ) h
  · have h1 : (1 : ℚ) ∈ ({(0 : ℚ)} : Set ℚ) := h ▸ mem_univ 1
    norm_num at h1
  · have h0 : (0 : ℚ) ∈ Set.Iio b := h ▸ mem_singleton 0
    have hmid : b / 2 ∈ ({(0 : ℚ)} : Set ℚ) := h.symm ▸ (by dsimp [Set.Iio] at h0 ⊢; linarith)
    simp only [mem_singleton_iff] at hmid; dsimp [Set.Iio] at h0; linarith
  · have h0 : (0 : ℚ) ∈ Set.Ioi a := h ▸ mem_singleton 0
    have hmid : a / 2 ∈ ({(0 : ℚ)} : Set ℚ) := h.symm ▸ (by dsimp [Set.Ioi] at h0 ⊢; linarith)
    simp only [mem_singleton_iff] at hmid; dsimp [Set.Ioi] at h0; linarith
  · have h0 : (0 : ℚ) ∈ Set.Ioo a b := h ▸ mem_singleton 0
    have hmid : b / 2 ∈ ({(0 : ℚ)} : Set ℚ) :=
      h.symm ▸ ⟨by linarith [h0.1, h0.2], by linarith [h0.2]⟩
    simp only [mem_singleton_iff] at hmid; linarith [h0.2]

/-- Nontrivial positive witness for `Set.IsFiniteUnionOfPointsAndIntervals` on `ℚ`. -/
theorem exists_nontrivial_isFiniteUnionOfPointsAndIntervals :
    ∃ (M : Type) (_ : LinearOrder M) (S : Set M),
      Nontrivial M ∧ S.IsFiniteUnionOfPointsAndIntervals :=
  ⟨ℚ, inferInstance, Set.Icc 0 1, inferInstance, .Icc 0 1⟩

/-- Nontrivial negative witness for `Set.IsFiniteUnionOfPointsAndIntervals` on `ℚ`. -/
theorem exists_nontrivial_not_isFiniteUnionOfPointsAndIntervals :
    ∃ (M : Type) (_ : LinearOrder M) (S : Set M),
      Nontrivial M ∧ ¬ S.IsFiniteUnionOfPointsAndIntervals :=
  ⟨ℚ, inferInstance, Set.range (Int.cast : ℤ → ℚ), inferInstance,
    FirstOrder.Language.not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat⟩

end IntervalWitnesses

end Set
