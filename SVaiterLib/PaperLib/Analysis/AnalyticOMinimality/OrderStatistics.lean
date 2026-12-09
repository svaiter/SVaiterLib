/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/OrderStatistics.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/OrderStatistics.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.CellSlicing
public import Mathlib.Data.Set.Card

/-!
# Order Statistics and Regular-Fiber Loci for O-Minimal Cell Decomposition

This module provides the finite-fiber infrastructure used in the inductive step of o-minimal
cell decomposition:

1. **Finite-set order statistics** (`nthElem`, `orderStat`, `nthElem_spec`,
   `nthElem_eq_of_strictMono`, `IsDefinableFun.orderStat`).
2. **Regular fiber locus and unified bad locus** (`regLocus`, `badLocus`, their definability,
   local constancy of fiber cardinality and continuity of `orderStat` off `badLocus`, and
   nowhere-density `interior (badLocus V A') = ∅` from open splitting and generic continuity).
3. **Local constancy on connected sets** (`eq_const_of_locally_const_on_isConnected`).
-/

@[expose] public section

open Set Filter Topology

namespace Real

namespace OMinimalStructure

/-! ### Finite-Set Order Statistics -/

/-- The `i`-th smallest element of a subset `S ⊆ ℝ` (valid for `i < S.ncard` when `S` is finite). -/
noncomputable def nthElem (S : Set ℝ) : ℕ → ℝ
  | 0 => sInf S
  | i + 1 => sInf {y ∈ S | nthElem S i < y}

@[simp]
theorem nthElem_zero (S : Set ℝ) : nthElem S 0 = sInf S := rfl

@[simp]
theorem nthElem_succ (S : Set ℝ) (i : ℕ) :
    nthElem S (i + 1) = sInf {y ∈ S | nthElem S i < y} := rfl

private lemma csInf_mem_and_le_of_finite {S : Set ℝ} (hS : S.Finite) (hne : S.Nonempty) :
    sInf S ∈ S ∧ ∀ y ∈ S, sInf S ≤ y := by
  classical
  have hFne : hS.toFinset.Nonempty := hS.toFinset_nonempty.mpr hne
  let m : ℝ := hS.toFinset.min' hFne
  have hm_mem : m ∈ S := hS.mem_toFinset.mp (Finset.min'_mem hS.toFinset hFne)
  have hm_le : ∀ y ∈ S, m ≤ y := fun y hy ↦
    Finset.min'_le hS.toFinset y (hS.mem_toFinset.mpr hy)
  have hleast : IsLeast S m := ⟨hm_mem, hm_le⟩
  rw [hleast.csInf_eq]
  exact ⟨hm_mem, hm_le⟩

/-- For any finite set `S ⊆ ℝ` of cardinality `r = S.ncard`, the elements `nthElem S 0 < ... <
nthElem S (r - 1)` exhaust `S` in strictly increasing order. -/
theorem nthElem_spec {S : Set ℝ} (hS : S.Finite) :
    (∀ i < S.ncard, nthElem S i ∈ S) ∧
    (∀ i j, i < j → j < S.ncard → nthElem S i < nthElem S j) ∧
    (∀ y ∈ S, ∃ i < S.ncard, y = nthElem S i) := by
  classical
  have hcard : S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
  have hinv : ∀ k ≤ hS.toFinset.card,
      (∀ i < k, nthElem S i ∈ S) ∧
      (∀ i j, i < j → j < k → nthElem S i < nthElem S j) ∧
      (∀ y ∈ S, (∃ i < k, y = nthElem S i) ∨ (∀ i < k, nthElem S i < y)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
        fun _ _ ↦ Or.inr fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hmem, hlt, hcov⟩ := ih (Nat.le_of_succ_le hk)
      let T : Set ℝ := {y ∈ S | ∀ i < k, nthElem S i < y}
      have hT_eq : nthElem S k = sInf T := by
        cases k with
        | zero =>
          change sInf S = sInf {y ∈ S | ∀ i < 0, nthElem S i < y}
          congr 1; ext y; simp
        | succ m =>
          change sInf {y ∈ S | nthElem S m < y} = sInf {y ∈ S | ∀ i < m + 1, nthElem S i < y}
          congr 1; ext y
          refine and_congr_right fun _ ↦ ⟨fun hy i hi ↦ ?_, fun hy ↦ hy m (Nat.lt_succ_self m)⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
          · exact (hlt i m him (Nat.lt_succ_self m)).trans hy
          · exact hy
      have hT_fin : T.Finite := hS.subset fun _ hy ↦ hy.1
      have hT_ne : T.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : hS.toFinset ⊆ (Finset.univ : Finset (Fin k)).image (fun i ↦ nthElem S i.1) := by
          intro y hy
          have hyS : y ∈ S := hS.mem_toFinset.mp hy
          rcases hcov y hyS with ⟨i, hi, rfl⟩ | hall
          · exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
          · exfalso
            have hyT : y ∈ T := ⟨hyS, hall⟩
            rw [hemp] at hyT
            exact hyT
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨hinf_mem, hinf_le⟩ := csInf_mem_and_le_of_finite hT_fin hT_ne
      rw [← hT_eq] at hinf_mem hinf_le
      refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun y hy ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
        · exact hmem i hik
        · exact hinf_mem.1
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
        · exact hlt i j hij hjk
        · exact hinf_mem.2 i hij
      · rcases hcov y hy with ⟨i, hi, rfl⟩ | hall
        · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · have hle : nthElem S k ≤ y := hinf_le y ⟨hy, hall⟩
          rcases eq_or_lt_of_le hle with rfl | hlt_y
          · exact Or.inl ⟨k, Nat.lt_succ_self k, rfl⟩
          · refine Or.inr fun i hi ↦ ?_
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
            · exact (hinf_mem.2 i hik).trans hlt_y
            · exact hlt_y
  obtain ⟨hmem, hlt, hcov⟩ := hinv hS.toFinset.card le_rfl
  rw [hcard]
  refine ⟨hmem, hlt, fun y hy ↦ ?_⟩
  rcases hcov y hy with h | hall
  · exact h
  · exfalso
    let img : Finset ℝ :=
      (Finset.univ : Finset (Fin hS.toFinset.card)).image (fun i ↦ nthElem S i.1)
    have himg_sub : img ⊆ hS.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hS.mem_toFinset.mpr (hmem i.1 i.2)
    have hinj : Function.Injective (fun i : Fin hS.toFinset.card ↦ nthElem S i.1) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hlt'
      · exact ne_of_lt (hlt i.1 j.1 hlt' j.2) hij
      · exact ne_of_gt (hlt j.1 i.1 hlt' i.2) hij
    have himg_card : img.card = hS.toFinset.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have himg_eq : img = hS.toFinset := Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    have hy_img : y ∈ img := himg_eq ▸ hS.mem_toFinset.mpr hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy_img
    exact ne_of_lt (hall i.1 i.2) hi

/-- If `g : Fin r → ℝ` is strictly increasing with range `S`, then `S.ncard = r` and
`nthElem S i = g i` for every `i : Fin r`. -/
theorem nthElem_eq_of_strictMono {S : Set ℝ} {r : ℕ} {g : Fin r → ℝ}
    (hmono : StrictMono g) (hS : S = Set.range g) :
    S.ncard = r ∧ ∀ i : Fin r, nthElem S i.1 = g i := by
  have hfin : S.Finite := hS ▸ Set.finite_range g
  have hcard : S.ncard = r := by
    rw [hS, Set.ncard_range_of_injective hmono.injective, Nat.card_fin]
  refine ⟨hcard, ?_⟩
  obtain ⟨hmem, hlt, hcov⟩ := nthElem_spec hfin
  rw [hcard] at hmem hlt hcov
  have hind : ∀ k (hk : k < r), nthElem S k = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hge : g ⟨k, hk⟩ ≤ nthElem S k := by
        have hmem_k : nthElem S k ∈ Set.range g := hS ▸ hmem k hk
        obtain ⟨j, hj⟩ := hmem_k
        by_contra hlt_g
        push Not at hlt_g
        have hjlt : j.1 < k := by
          by_contra hge_j
          push Not at hge_j
          have : g ⟨k, hk⟩ ≤ g j := hmono.monotone hge_j
          linarith [hj]
        have heq_j : nthElem S j.1 = g j := ih j.1 hjlt j.2
        have hlt_nth : nthElem S j.1 < nthElem S k := hlt j.1 k hjlt hk
        linarith
      have hle : nthElem S k ≤ g ⟨k, hk⟩ := by
        have hmem_g : g ⟨k, hk⟩ ∈ S := hS ▸ ⟨⟨k, hk⟩, rfl⟩
        obtain ⟨i, hi, heq_i⟩ := hcov (g ⟨k, hk⟩) hmem_g
        by_contra hgt_g
        push Not at hgt_g
        have hilt : i < k := by
          by_contra hge_i
          push Not at hge_i
          rcases eq_or_lt_of_le hge_i with rfl | hlt_ki
          · linarith
          · linarith [hlt k i hlt_ki hi]
        have heq_i' : nthElem S i = g ⟨i, hilt.trans hk⟩ := ih i hilt (hilt.trans hk)
        have : g ⟨i, hilt.trans hk⟩ < g ⟨k, hk⟩ := hmono hilt
        linarith
      exact le_antisymm hle hge
  exact fun i ↦ hind i.1 i.2

/-- The `i`-th fiber order statistic of `A' ⊆ Fin (d + 1) → ℝ` above `u : Fin d → ℝ`. -/
noncomputable def orderStat {d : ℕ} (A' : Set (Fin (d + 1) → ℝ)) (i : ℕ) (u : Fin d → ℝ) : ℝ :=
  nthElem {y : ℝ | Fin.snoc u y ∈ A'} i

@[simp]
theorem orderStat_apply {d : ℕ} (A' : Set (Fin (d + 1) → ℝ)) (i : ℕ) (u : Fin d → ℝ) :
    orderStat A' i u = nthElem {y : ℝ | Fin.snoc u y ∈ A'} i := rfl

/-! ### Definability of `orderStat`, `regLocus`, and `badLocus` -/

private lemma isDefinable_coord_le_coord (D : OMinimalStructure) {m : ℕ} (i j : Fin m) :
    D.IsDefinable {q : Fin m → ℝ | q i ≤ q j} :=
  (IsDefinable.poly_le D (MvPolynomial.X i) (MvPolynomial.X j)).of_eq (by ext q; simp)

private lemma isDefinable_coord_eq_coord (D : OMinimalStructure) {m : ℕ} (i j : Fin m) :
    D.IsDefinable {q : Fin m → ℝ | q i = q j} :=
  (IsDefinable.poly_zero D (MvPolynomial.X i - MvPolynomial.X j)).of_eq
    (by ext q; simp [sub_eq_zero])

private lemma isDefinableFun_csInf_fiber_gt {D : OMinimalStructure} {d : ℕ}
    {U : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hA' : D.IsDefinable A') (hf : D.IsDefinableFun U f)
    (hfin : ∀ u ∈ U, ({y : ℝ | f u < y ∧ Fin.snoc u y ∈ A'}).Finite)
    (hne : ∀ u ∈ U, ({y : ℝ | f u < y ∧ Fin.snoc u y ∈ A'}).Nonempty) :
    D.IsDefinableFun U (fun u ↦ sInf {y : ℝ | f u < y ∧ Fin.snoc u y ∈ A'}) := by
  let S_gt : Set (Fin (d + 1) → ℝ) :=
    {z | Fin.init z ∈ U ∧ f (Fin.init z) < z (Fin.last d) ∧ z ∈ A'}
  have hS_gt : D.IsDefinable S_gt := by
    have h1 := hf.band_lower
    exact (h1.inter hA').of_eq (by ext z; simp only [S_gt, mem_inter_iff, mem_ofPred_eq]; tauto)
  let σA : Fin (d + 1) → Fin ((d + 1) + 1) :=
    Fin.lastCases (Fin.last (d + 1)) (fun i ↦ i.castSucc.castSucc)
  let B_min : Set (Fin (d + 1) → ℝ) :=
    {z | ∀ y : ℝ, Fin.snoc (Fin.init z) y ∈ S_gt → z (Fin.last d) ≤ y}
  have hB_min : D.IsDefinable B_min := by
    have hpre : D.IsDefinable {w : Fin ((d + 1) + 1) → ℝ | w ∘ σA ∈ S_gt} :=
      hS_gt.preimage_coord σA
    have hle : D.IsDefinable {w : Fin ((d + 1) + 1) → ℝ |
        w (Fin.last d).castSucc ≤ w (Fin.last (d + 1))} :=
      isDefinable_coord_le_coord D (Fin.last d).castSucc (Fin.last (d + 1))
    refine (hpre.compl.union hle).forall_snoc.of_eq (Set.ext fun z ↦ ?_)
    simp only [B_min, mem_ofPred_eq, mem_union, mem_compl_iff]
    refine forall_congr' fun y ↦ ?_
    have hcomp : Fin.snoc z y ∘ σA = Fin.snoc (Fin.init z) y := by
      ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [σA]
      · simp [σA, Fin.init]
    have hlast1 : Fin.snoc (α := fun _ ↦ ℝ) z y (Fin.last d).castSucc = z (Fin.last d) :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) y z (Fin.last d)
    have hlast2 : Fin.snoc (α := fun _ ↦ ℝ) z y (Fin.last (d + 1)) = y :=
      Fin.snoc_last (α := fun _ ↦ ℝ) y z
    rw [hcomp, hlast1, hlast2, imp_iff_not_or]
  rw [isDefinableFun_iff]
  refine (hS_gt.inter hB_min).of_eq (Set.ext fun z ↦ ?_)
  simp only [S_gt, B_min, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hzU, hfz, hzA⟩, hmin⟩
    refine ⟨hzU, ?_⟩
    obtain ⟨hinf_mem, hinf_le⟩ := csInf_mem_and_le_of_finite (hfin _ hzU) (hne _ hzU)
    have hzA' : Fin.snoc (Fin.init z) (z (Fin.last d)) ∈ A' := by rwa [Fin.snoc_init_self]
    have hle1 : sInf {y : ℝ | f (Fin.init z) < y ∧ Fin.snoc (Fin.init z) y ∈ A'} ≤
        z (Fin.last d) :=
      hinf_le (z (Fin.last d)) ⟨hfz, hzA'⟩
    have hle2 : z (Fin.last d) ≤
        sInf {y : ℝ | f (Fin.init z) < y ∧ Fin.snoc (Fin.init z) y ∈ A'} :=
      hmin _ ⟨by simpa using hzU, by simpa using hinf_mem.1, hinf_mem.2⟩
    exact le_antisymm hle2 hle1
  · rintro ⟨hzU, hzeq⟩
    obtain ⟨hinf_mem, hinf_le⟩ := csInf_mem_and_le_of_finite (hfin _ hzU) (hne _ hzU)
    rw [← hzeq] at hinf_mem hinf_le
    refine ⟨⟨hzU, hinf_mem.1, ?_⟩, fun y hy ↦ hinf_le y ⟨by simpa using hy.2.1, hy.2.2⟩⟩
    have hm := hinf_mem.2
    rwa [Fin.snoc_init_self] at hm

private lemma isDefinableFun_csInf_fiber {D : OMinimalStructure} {d : ℕ}
    {U : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)}
    (hU : D.IsDefinable U) (hA' : D.IsDefinable A')
    (hfin : ∀ u ∈ U, ({y : ℝ | Fin.snoc u y ∈ A'}).Finite)
    (hne : ∀ u ∈ U, ({y : ℝ | Fin.snoc u y ∈ A'}).Nonempty) :
    D.IsDefinableFun U (fun u ↦ sInf {y : ℝ | Fin.snoc u y ∈ A'}) := by
  let σA : Fin (d + 1) → Fin ((d + 1) + 1) :=
    Fin.lastCases (Fin.last (d + 1)) (fun i ↦ i.castSucc.castSucc)
  let B_min : Set (Fin (d + 1) → ℝ) :=
    {z | ∀ y : ℝ, Fin.snoc (Fin.init z) y ∈ A' → z (Fin.last d) ≤ y}
  have hB_min : D.IsDefinable B_min := by
    have hpre : D.IsDefinable {w : Fin ((d + 1) + 1) → ℝ | w ∘ σA ∈ A'} :=
      hA'.preimage_coord σA
    have hle : D.IsDefinable {w : Fin ((d + 1) + 1) → ℝ |
        w (Fin.last d).castSucc ≤ w (Fin.last (d + 1))} :=
      isDefinable_coord_le_coord D (Fin.last d).castSucc (Fin.last (d + 1))
    refine (hpre.compl.union hle).forall_snoc.of_eq (Set.ext fun z ↦ ?_)
    simp only [B_min, mem_ofPred_eq, mem_union, mem_compl_iff]
    refine forall_congr' fun y ↦ ?_
    have hcomp : Fin.snoc z y ∘ σA = Fin.snoc (Fin.init z) y := by
      ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [σA]
      · simp [σA, Fin.init]
    have hlast1 : Fin.snoc (α := fun _ ↦ ℝ) z y (Fin.last d).castSucc = z (Fin.last d) :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) y z (Fin.last d)
    have hlast2 : Fin.snoc (α := fun _ ↦ ℝ) z y (Fin.last (d + 1)) = y :=
      Fin.snoc_last (α := fun _ ↦ ℝ) y z
    rw [hcomp, hlast1, hlast2, imp_iff_not_or]
  rw [isDefinableFun_iff]
  refine ((hU.preimage_init.inter hA').inter hB_min).of_eq (Set.ext fun z ↦ ?_)
  simp only [B_min, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hzU, hzA⟩, hmin⟩
    refine ⟨hzU, ?_⟩
    obtain ⟨hinf_mem, hinf_le⟩ := csInf_mem_and_le_of_finite (hfin _ hzU) (hne _ hzU)
    have hzA' : z (Fin.last d) ∈ {y : ℝ | Fin.snoc (Fin.init z) y ∈ A'} := by
      change Fin.snoc (Fin.init z) (z (Fin.last d)) ∈ A'
      rwa [Fin.snoc_init_self]
    exact le_antisymm (hmin _ hinf_mem) (hinf_le (z (Fin.last d)) hzA')
  · rintro ⟨hzU, hzeq⟩
    obtain ⟨hinf_mem, hinf_le⟩ := csInf_mem_and_le_of_finite (hfin _ hzU) (hne _ hzU)
    rw [← hzeq] at hinf_mem hinf_le
    have hzA : z ∈ A' := by
      change Fin.snoc (Fin.init z) (z (Fin.last d)) ∈ A' at hinf_mem
      rwa [Fin.snoc_init_self] at hinf_mem
    exact ⟨⟨hzU, hzA⟩, hinf_le⟩

/-- On any definable set `U` where every fiber of `A'` is finite of cardinality at least `r`,
the `i`-th fiber order statistic `orderStat A' i` (`i < r`) is `D`-definable on `U`. -/
theorem IsDefinableFun.orderStat {D : OMinimalStructure} {d r : ℕ}
    {U : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)}
    (hU : D.IsDefinable U) (hA' : D.IsDefinable A')
    (hfin : ∀ u ∈ U, ({y : ℝ | Fin.snoc u y ∈ A'}).Finite)
    (hcard : ∀ u ∈ U, r ≤ ({y : ℝ | Fin.snoc u y ∈ A'}).ncard) :
    ∀ i < r, D.IsDefinableFun U (OMinimalStructure.orderStat A' i) := by
  intro i
  induction i with
  | zero =>
    intro h0
    refine isDefinableFun_csInf_fiber hU hA' hfin fun u hu ↦ ?_
    have hpos : 0 < ({y : ℝ | Fin.snoc u y ∈ A'}).ncard := lt_of_lt_of_le h0 (hcard u hu)
    exact ⟨nthElem {y : ℝ | Fin.snoc u y ∈ A'} 0, (nthElem_spec (hfin u hu)).1 0 hpos⟩
  | succ i ih =>
    intro hi
    have hfi : D.IsDefinableFun U (OMinimalStructure.orderStat A' i) := ih (Nat.lt_of_succ_lt hi)
    refine (isDefinableFun_csInf_fiber_gt hA' hfi
      (fun u hu ↦ (hfin u hu).subset fun _ hy ↦ hy.2) fun u hu ↦ ?_).congr fun u _ ↦ ?_
    · have hlt_c : i + 1 < ({y : ℝ | Fin.snoc u y ∈ A'}).ncard := lt_of_lt_of_le hi (hcard u hu)
      obtain ⟨hmem, hlt, _⟩ := nthElem_spec (hfin u hu)
      exact ⟨nthElem {y : ℝ | Fin.snoc u y ∈ A'} (i + 1),
        hlt i (i + 1) (Nat.lt_succ_self i) hlt_c, hmem (i + 1) hlt_c⟩
    · simp only [OMinimalStructure.orderStat, nthElem]
      congr 1; ext y; exact and_comm

/-! ### Regular Fiber Locus and Unified Bad Locus -/

/-- A point `z = (u, y) ∈ A'` with `u ∈ V` lies in `regLocus V A'` if for all sufficiently small
`ε > 0`, every nearby fiber `u'` contains a unique point of `A'` within distance `ε` of `y`. -/
def regLocus {d : ℕ} (V : Set (Fin d → ℝ)) (A' : Set (Fin (d + 1) → ℝ)) :
    Set (Fin (d + 1) → ℝ) :=
  {z | z ∈ A' ∧ Fin.init z ∈ V ∧
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ δ > 0, ∀ u' : Fin d → ℝ, dist u' (Fin.init z) < δ →
        u' ∈ V ∧
        (∃ t : ℝ, |t - z (Fin.last d)| < ε ∧ Fin.snoc u' t ∈ A') ∧
        (∀ t₁ t₂ : ℝ, |t₁ - z (Fin.last d)| < ε → Fin.snoc u' t₁ ∈ A' →
          |t₂ - z (Fin.last d)| < ε → Fin.snoc u' t₂ ∈ A' → t₁ = t₂)}

/-- The unified bad locus `badLocus V A' ⊆ V`: base points `u ∈ V` above which `closure A'`
contains a point outside `regLocus V A'`. -/
def badLocus {d : ℕ} (V : Set (Fin d → ℝ)) (A' : Set (Fin (d + 1) → ℝ)) : Set (Fin d → ℝ) :=
  {u | u ∈ V ∧ ∃ y : ℝ, Fin.snoc u y ∈ closure A' \ regLocus V A'}

private lemma isDefinable_abs_sub_lt (D : OMinimalStructure) {m : ℕ} (i j k : Fin m) :
    D.IsDefinable {q : Fin m → ℝ | |q i - q j| < q k} := by
  have h1 : D.IsDefinable {q : Fin m → ℝ | q i - q j < q k} :=
    (IsDefinable.poly_le D (MvPolynomial.X k) (MvPolynomial.X i - MvPolynomial.X j)).compl.of_eq
      (by ext q; simp)
  have h2 : D.IsDefinable {q : Fin m → ℝ | q j - q i < q k} :=
    (IsDefinable.poly_le D (MvPolynomial.X k) (MvPolynomial.X j - MvPolynomial.X i)).compl.of_eq
      (by ext q; simp)
  exact (h1.inter h2).of_eq (Set.ext fun q ↦ by
    simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, a⟩, fun ⟨a, b⟩ ↦ ⟨b, by linarith⟩⟩)

private lemma isDefinable_regLocus_ball {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)}
    (hV : D.IsDefinable V) (hA' : D.IsDefinable A') :
    D.IsDefinable {v : Fin ((d + 1) + 1) → ℝ |
      ∃ δ > 0, ∀ u' : Fin d → ℝ, dist u' (Fin.init (Fin.init v)) < δ →
        u' ∈ V ∧
        (∃ t : ℝ, |t - (Fin.init v) (Fin.last d)| < v (Fin.last (d + 1)) ∧ Fin.snoc u' t ∈ A') ∧
        (∀ t₁ t₂ : ℝ,
          |t₁ - (Fin.init v) (Fin.last d)| < v (Fin.last (d + 1)) → Fin.snoc u' t₁ ∈ A' →
          |t₂ - (Fin.init v) (Fin.last d)| < v (Fin.last (d + 1)) → Fin.snoc u' t₂ ∈ A' →
          t₁ = t₂)} := by
  let N := 2 + d
  let yIdx : Fin N := Fin.castAdd d (0 : Fin 2)
  let epsIdx : Fin N := Fin.castAdd d (1 : Fin 2)
  let uIdx : Fin d → Fin N := fun i ↦ Fin.natAdd 2 i
  let Q₁ : Set (Fin N → ℝ) :=
    {c | ∃ t : ℝ, |t - c yIdx| < c epsIdx ∧ Fin.snoc (fun i ↦ c (uIdx i)) t ∈ A'}
  have hQ₁ : D.IsDefinable Q₁ := by
    let σA : Fin (d + 1) → Fin (N + 1) :=
      Fin.lastCases (Fin.last N) (fun i ↦ (uIdx i).castSucc)
    have h1 := isDefinable_abs_sub_lt D (Fin.last N) yIdx.castSucc epsIdx.castSucc
    have h2 := hA'.preimage_coord σA
    refine (h1.inter h2).exists_snoc.of_eq (Set.ext fun c ↦ ?_)
    simp only [Q₁, mem_ofPred_eq, mem_inter_iff]
    refine exists_congr fun t ↦ and_congr ?_ ?_
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · have hEq : Fin.snoc c t ∘ σA = Fin.snoc (fun i ↦ c (uIdx i)) t := by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [σA]
        · simp [σA]
      rw [hEq]
  let Q₂ : Set (Fin N → ℝ) :=
    {c | ∀ t : Fin 2 → ℝ,
      |t 0 - c yIdx| < c epsIdx → Fin.snoc (fun i ↦ c (uIdx i)) (t 0) ∈ A' →
      |t 1 - c yIdx| < c epsIdx → Fin.snoc (fun i ↦ c (uIdx i)) (t 1) ∈ A' → t 0 = t 1}
  have hQ₂ : D.IsDefinable Q₂ := by
    let t0 : Fin (N + 2) := Fin.natAdd N (0 : Fin 2)
    let t1 : Fin (N + 2) := Fin.natAdd N (1 : Fin 2)
    let y2 : Fin (N + 2) := Fin.castAdd 2 yIdx
    let e2 : Fin (N + 2) := Fin.castAdd 2 epsIdx
    let σA0 : Fin (d + 1) → Fin (N + 2) := Fin.lastCases t0 (fun i ↦ Fin.castAdd 2 (uIdx i))
    let σA1 : Fin (d + 1) → Fin (N + 2) := Fin.lastCases t1 (fun i ↦ Fin.castAdd 2 (uIdx i))
    have ha0 := isDefinable_abs_sub_lt D t0 y2 e2
    have ha1 := isDefinable_abs_sub_lt D t1 y2 e2
    have hA0 := hA'.preimage_coord σA0
    have hA1 := hA'.preimage_coord σA1
    have heq := isDefinable_coord_eq_coord D t0 t1
    have hprem := (ha0.inter hA0).inter (ha1.inter hA1)
    refine (hprem.compl.union heq).forall_append.of_eq (Set.ext fun c ↦ ?_)
    simp only [Q₂, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
    refine forall_congr' fun t ↦ ?_
    have hc0 : Fin.append c t ∘ σA0 = Fin.snoc (fun i ↦ c (uIdx i)) (t 0) := by
      ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
        simp [σA0, t0, Fin.append_left, Fin.append_right]
    have hc1 : Fin.append c t ∘ σA1 = Fin.snoc (fun i ↦ c (uIdx i)) (t 1) := by
      ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
        simp [σA1, t1, Fin.append_left, Fin.append_right]
    have ht0 : Fin.append c t t0 = t 0 := Fin.append_right c t 0
    have ht1 : Fin.append c t t1 = t 1 := Fin.append_right c t 1
    have hy2 : Fin.append c t y2 = c yIdx := Fin.append_left c t yIdx
    have he2 : Fin.append c t e2 = c epsIdx := Fin.append_left c t epsIdx
    rw [hc0, hc1, ht0, ht1, hy2, he2]
    tauto
  let M := (d + 1) + 1 + 1
  let zIdx : Fin (d + 1) → Fin (M + d) := fun k ↦ Fin.castAdd d k.castSucc.castSucc
  let eIdx : Fin (M + d) := Fin.castAdd d (Fin.last (d + 1)).castSucc
  let dIdx : Fin (M + d) := Fin.castAdd d (Fin.last ((d + 1) + 1))
  let u'Idx : Fin d → Fin (M + d) := fun i ↦ Fin.natAdd M i
  let σdist : Fin ((d + d) + 1) → Fin (M + d) :=
    Fin.lastCases dIdx (Fin.addCases u'Idx (fun i ↦ zIdx i.castSucc))
  let σQ : Fin N → Fin (M + d) :=
    Fin.addCases (Fin.cases (zIdx (Fin.last d)) (fun _ ↦ eIdx)) u'Idx
  let P_all : Set (Fin M → ℝ) :=
    {w | ∀ u' : Fin d → ℝ, dist u' (Fin.init (Fin.init (Fin.init w))) < w (Fin.last ((d + 1) + 1)) →
      u' ∈ V ∧
      (∃ t : ℝ, |t - (Fin.init (Fin.init w)) (Fin.last d)| < (Fin.init w) (Fin.last (d + 1)) ∧
        Fin.snoc u' t ∈ A') ∧
      (∀ t₁ t₂ : ℝ,
        |t₁ - (Fin.init (Fin.init w)) (Fin.last d)| < (Fin.init w) (Fin.last (d + 1)) →
        Fin.snoc u' t₁ ∈ A' →
        |t₂ - (Fin.init (Fin.init w)) (Fin.last d)| < (Fin.init w) (Fin.last (d + 1)) →
        Fin.snoc u' t₂ ∈ A' → t₁ = t₂)}
  have hP_all : D.IsDefinable P_all := by
    have hdist := (IsDefinable.dist_lt D d).preimage_coord σdist
    have hVu' := hV.preimage_coord u'Idx
    have hQ12 := (hQ₁.inter hQ₂).preimage_coord σQ
    refine (hdist.compl.union (hVu'.inter hQ12)).forall_append.of_eq (Set.ext fun w ↦ ?_)
    simp only [P_all, Q₁, Q₂, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
    refine forall_congr' fun u' ↦ ?_
    have h1 : splitLeft (Fin.init (Fin.append w u' ∘ σdist)) = u' := by
      ext i; change Fin.append w u' (σdist (Fin.castAdd d i).castSucc) = u' i
      simp only [σdist, Fin.lastCases_castSucc, Fin.addCases_left, u'Idx, Fin.append_right]
    have h2 : splitRight (Fin.init (Fin.append w u' ∘ σdist)) =
        Fin.init (Fin.init (Fin.init w)) := by
      ext i; change Fin.append w u' (σdist (Fin.natAdd d i).castSucc) = _
      simp only [σdist, Fin.lastCases_castSucc, Fin.addCases_right, zIdx, Fin.append_left, Fin.init]
    have h3 : (Fin.append w u' ∘ σdist) (Fin.last (d + d)) = w (Fin.last ((d + 1) + 1)) := by
      change Fin.append w u' (σdist (Fin.last (d + d))) = _
      simp only [σdist, Fin.lastCases_last, dIdx, Fin.append_left]
    have h4 : Fin.append w u' ∘ u'Idx = u' := by
      ext i; simp only [Function.comp_apply, u'Idx, Fin.append_right]
    have h5 : (Fin.append w u' ∘ σQ) yIdx = (Fin.init (Fin.init w)) (Fin.last d) := by
      change Fin.append w u' (σQ (Fin.castAdd d 0)) = _
      simp only [σQ, Fin.addCases_left, Fin.cases_zero, zIdx, Fin.append_left, Fin.init]
    have h6 : (Fin.append w u' ∘ σQ) epsIdx = (Fin.init w) (Fin.last (d + 1)) := by
      change Fin.append w u' (σQ (Fin.castAdd d (Fin.succ (0 : Fin 1)))) = _
      simp only [σQ, Fin.addCases_left, Fin.cases_succ, eIdx, Fin.append_left, Fin.init]
    have h7 : (fun i ↦ (Fin.append w u' ∘ σQ) (uIdx i)) = u' := by
      ext i; change Fin.append w u' (σQ (Fin.natAdd 2 i)) = u' i
      simp only [σQ, Fin.addCases_right, u'Idx, Fin.append_right]
    rw [h1, h2, h3, h4, h5, h6, h7, imp_iff_not_or]
    refine or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
    exact ⟨fun h t₁ t₂ h1 h2 h3 h4 ↦ h ![t₁, t₂] h1 h2 h3 h4,
      fun h t h1 h2 h3 h4 ↦ h (t 0) (t 1) h1 h2 h3 h4⟩
  refine ((IsDefinable.const_lt_coord D 0 (Fin.last ((d + 1) + 1))).inter hP_all).exists_snoc.of_eq
    (Set.ext fun v ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, Fin.snoc_last]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  change (∀ u' : Fin d → ℝ,
    dist u' (Fin.init (Fin.init (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) v δ)))) <
      (Fin.snoc (α := fun _ ↦ ℝ) v δ) (Fin.last ((d + 1) + 1)) → _) ↔ _
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- `regLocus V A'` is `D`-definable whenever `V` and `A'` are `D`-definable. -/
theorem IsDefinable.regLocus {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)}
    (hV : D.IsDefinable V) (hA' : D.IsDefinable A') :
    D.IsDefinable (regLocus V A') := by
  let P_ex : Set (Fin ((d + 1) + 1) → ℝ) :=
    {v | ∃ δ > 0, ∀ u' : Fin d → ℝ, dist u' (Fin.init (Fin.init v)) < δ →
      u' ∈ V ∧
      (∃ t : ℝ, |t - (Fin.init v) (Fin.last d)| < v (Fin.last (d + 1)) ∧ Fin.snoc u' t ∈ A') ∧
      (∀ t₁ t₂ : ℝ,
        |t₁ - (Fin.init v) (Fin.last d)| < v (Fin.last (d + 1)) → Fin.snoc u' t₁ ∈ A' →
        |t₂ - (Fin.init v) (Fin.last d)| < v (Fin.last (d + 1)) → Fin.snoc u' t₂ ∈ A' →
        t₁ = t₂)}
  have hP_ex : D.IsDefinable P_ex := isDefinable_regLocus_ball hV hA'
  let σP : Fin ((d + 1) + 1) → Fin (((d + 1) + 1) + 1) :=
    Fin.lastCases (Fin.last ((d + 1) + 1)) (fun k ↦ k.castSucc.castSucc)
  have hbody : D.IsDefinable {q : Fin ((d + 1) + 1) → ℝ |
      ∀ ε : ℝ, 0 < ε → ε ≤ q (Fin.last (d + 1)) → Fin.snoc (Fin.init q) ε ∈ P_ex} := by
    have h0lt := IsDefinable.const_lt_coord D 0 (Fin.last ((d + 1) + 1))
    have hle := isDefinable_coord_le_coord D (Fin.last ((d + 1) + 1)) (Fin.last (d + 1)).castSucc
    have hpre := hP_ex.preimage_coord σP
    refine ((h0lt.inter hle).compl.union hpre).forall_snoc.of_eq (Set.ext fun q ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
    refine forall_congr' fun ε ↦ ?_
    have hcomp : Fin.snoc q ε ∘ σP = Fin.snoc (Fin.init q) ε := by
      ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [σP]
      · simp [σP, Fin.init]
    have hlast1 : Fin.snoc (α := fun _ ↦ ℝ) q ε (Fin.last ((d + 1) + 1)) = ε :=
      Fin.snoc_last (α := fun _ ↦ ℝ) ε q
    have hlast2 :
        Fin.snoc (α := fun _ ↦ ℝ) q ε (Fin.last (d + 1)).castSucc = q (Fin.last (d + 1)) :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε q (Fin.last (d + 1))
    rw [hcomp, hlast1, hlast2]
    tauto
  have hEx : D.IsDefinable {z : Fin (d + 1) → ℝ |
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Fin.snoc z ε ∈ P_ex} := by
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last (d + 1))).inter hbody).exists_snoc.of_eq
      (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, Fin.snoc_last, Fin.init_snoc]
  refine ((hA'.inter hV.preimage_init).inter hEx).of_eq (Set.ext fun z ↦ ?_)
  simp only [OMinimalStructure.regLocus, P_ex, mem_inter_iff, mem_ofPred_eq,
    Fin.init_snoc, Fin.snoc_last, and_assoc]

/-- `badLocus V A'` is `D`-definable whenever `V` and `A'` are `D`-definable. -/
theorem IsDefinable.badLocus {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)}
    (hV : D.IsDefinable V) (hA' : D.IsDefinable A') :
    D.IsDefinable (badLocus V A') :=
  (hV.inter (hA'.closure.sdiff (IsDefinable.regLocus hV hA')).exists_snoc).of_eq
    (by ext u; rfl)

/-! ### Local Constancy and Continuity Off `badLocus` -/

/-- Off `badLocus V A'`, the fiber cardinality is locally constant and every order statistic
`orderStat A' i` (`i < r`) is continuous at `u₀`. -/
theorem locally_const_and_continuous_orderStat_of_notMem_badLocus {d : ℕ}
    {V : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)}
    (hVo : IsOpen V)
    (hA'sub : ∀ z ∈ A', Fin.init z ∈ V ∧ -1 < z (Fin.last d) ∧ z (Fin.last d) < 1)
    (hfin : ∀ u ∈ V, ({y : ℝ | Fin.snoc u y ∈ A'}).Finite)
    {u₀ : Fin d → ℝ} (hu₀V : u₀ ∈ V) (hu₀good : u₀ ∉ badLocus V A') :
    (∃ δ > 0, Metric.ball u₀ δ ⊆ V ∧ ∀ u' ∈ Metric.ball u₀ δ,
      ({y : ℝ | Fin.snoc u' y ∈ A'}).ncard = ({y : ℝ | Fin.snoc u₀ y ∈ A'}).ncard) ∧
    ∀ i < ({y : ℝ | Fin.snoc u₀ y ∈ A'}).ncard, ContinuousAt (orderStat A' i) u₀ := by
  classical
  have hcl_reg : ∀ y : ℝ, Fin.snoc u₀ y ∈ closure A' → Fin.snoc u₀ y ∈ regLocus V A' := by
    intro y hy
    by_contra hnot
    exact hu₀good ⟨hu₀V, y, hy, hnot⟩
  let F₀ : Set ℝ := {y : ℝ | Fin.snoc u₀ y ∈ A'}
  have hF₀_fin : F₀.Finite := hfin u₀ hu₀V
  let r : ℕ := F₀.ncard
  let y : Fin r → ℝ := fun i ↦ orderStat A' i.1 u₀
  obtain ⟨hy_mem, hy_lt, hy_cov⟩ := nthElem_spec hF₀_fin
  have hy_reg : ∀ i : Fin r, Fin.snoc u₀ (y i) ∈ regLocus V A' := fun i ↦
    hcl_reg (y i) (subset_closure (hy_mem i.1 i.2))
  -- Pick `η > 0` below all `ε₀(i)` and strictly less than `(y j - y i) / 3` for `i < j`.
  choose ε₀ hε₀_pos hε₀_spec using fun i : Fin r ↦ (hy_reg i).2.2
  obtain ⟨δV, hδV_pos, hδV_sub⟩ := Metric.isOpen_iff.mp hVo u₀ hu₀V
  let Sη : Finset ℝ :=
    (Finset.univ.image ε₀) ∪
    ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p ↦ p.1 < p.2)).image
      (fun p ↦ (y p.2 - y p.1) / 3)
  let η : ℝ := if h : Sη.Nonempty then Sη.min' h else 1
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with h
    · have hmem := Finset.min'_mem Sη h
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        exact hi ▸ hε₀_pos i
      · obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp h2
        have hlt : y p.1 < y p.2 := hy_lt p.1.1 p.2.1 (Finset.mem_filter.mp hp).2 p.2.2
        rw [← hp_eq]; linarith
    · exact zero_lt_one
  have hη_le_ε₀ : ∀ i : Fin r, η ≤ ε₀ i := fun i ↦ by
    have hmem : ε₀ i ∈ Sη :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    dsimp only [η]
    split_ifs with h
    · exact Finset.min'_le Sη (ε₀ i) hmem
    · exact absurd ⟨ε₀ i, hmem⟩ h
  have hη_sep : ∀ {i j : Fin r}, i < j → η ≤ (y j - y i) / 3 := fun {i j} hij ↦ by
    have hmem : (y j - y i) / 3 ∈ Sη :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
    dsimp only [η]
    split_ifs with h
    · exact Finset.min'_le Sη _ hmem
    · exact absurd ⟨(y j - y i) / 3, hmem⟩ h
  -- Main ε-δ control for any `0 < ε ≤ η`.
  have hcontrol : ∀ ε : ℝ, 0 < ε → ε ≤ η →
      ∃ δ > 0, Metric.ball u₀ δ ⊆ V ∧ ∀ u' ∈ Metric.ball u₀ δ,
        ({y : ℝ | Fin.snoc u' y ∈ A'}).ncard = r ∧
        ∀ i : Fin r, |orderStat A' i.1 u' - y i| < ε := by
    intro ε hε hεη
    -- Regularity radii `δ_i` for each `i : Fin r`.
    choose δi hδi_pos hδi_spec using fun i : Fin r ↦
      hε₀_spec i ε hε (hεη.trans (hη_le_ε₀ i))
    -- Compactness on `K := [-1, 1] \ ⋃ i, (y i - ε, y i + ε)`.
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1 \ ⋃ i : Fin r, Set.Ioo (y i - ε) (y i + ε)
    have hK_cpt : IsCompact K :=
      isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
    have hK_miss : ∀ t ∈ K, ∃ ρ > 0, ∀ u' : Fin d → ℝ, ∀ s : ℝ,
        dist u' u₀ < ρ → |s - t| < ρ → Fin.snoc u' s ∉ A' := by
      intro t ht
      have ht_not_cl : Fin.snoc u₀ t ∉ closure A' := by
        intro hcl
        have hreg := hcl_reg t hcl
        obtain ⟨i, hi, heq⟩ := hy_cov t hreg.1
        have ht_in : t ∈ ⋃ j : Fin r, Set.Ioo (y j - ε) (y j + ε) := by
          refine Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
          change y ⟨i, hi⟩ - ε < t ∧ t < y ⟨i, hi⟩ + ε
          have hy_eq : y ⟨i, hi⟩ = t := heq.symm
          rw [hy_eq]
          exact ⟨by linarith, by linarith⟩
        exact ht.2 ht_in
      rw [Metric.mem_closure_iff] at ht_not_cl
      push Not at ht_not_cl
      obtain ⟨ρ, hρ, hρ_miss⟩ := ht_not_cl
      refine ⟨ρ, hρ, fun u' s hu' hs hmem ↦ ?_⟩
      have hdist : dist (Fin.snoc (α := fun _ ↦ ℝ) u₀ t)
          (Fin.snoc (α := fun _ ↦ ℝ) u' s) < ρ := by
        rw [dist_pi_lt_iff hρ]
        intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last, Real.dist_eq]; rwa [abs_sub_comm]
        · simp only [Fin.snoc_castSucc]
          rw [dist_pi_lt_iff hρ] at hu'
          simpa only [dist_comm] using hu' i
      exact (not_lt_of_ge (hρ_miss _ hmem)) hdist
    choose ρ hρ_pos hρ_spec using fun t : K ↦ hK_miss t.1 t.2
    have hcov : K ⊆ ⋃ t : K, Set.Ioo (t.1 - ρ t) (t.1 + ρ t) := fun t ht ↦
      Set.mem_iUnion.mpr ⟨⟨t, ht⟩, by linarith [hρ_pos ⟨t, ht⟩], by linarith [hρ_pos ⟨t, ht⟩]⟩
    obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun t : K ↦ Set.Ioo (t.1 - ρ t) (t.1 + ρ t))
      (fun _ ↦ isOpen_Ioo) hcov
    let Sδ : Finset ℝ := ({δV} ∪ Finset.univ.image δi) ∪ s.image ρ
    have hSδ_ne : Sδ.Nonempty := ⟨δV, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))⟩
    let δ : ℝ := Sδ.min' hSδ_ne
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      have hmem := Finset.min'_mem Sδ hSδ_ne
      rcases Finset.mem_union.mp hmem with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rw [Finset.mem_singleton.mp h1]; exact hδV_pos
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; rw [← hi]; exact hδi_pos i
      · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h3; rw [← ht]; exact hρ_pos t
    have hδ_le_V : δ ≤ δV :=
      Finset.min'_le Sδ δV (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
    have hδ_le_i : ∀ i : Fin r, δ ≤ δi i := fun i ↦
      Finset.min'_le Sδ (δi i)
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    have hδ_le_ρ : ∀ t ∈ s, δ ≤ ρ t := fun t ht ↦
      Finset.min'_le Sδ (ρ t)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
    refine ⟨δ, hδ_pos, (Metric.ball_subset_ball hδ_le_V).trans hδV_sub, fun u' hu' ↦ ?_⟩
    rw [Metric.mem_ball] at hu'
    have hspec_i : ∀ i : Fin r,
        (∃ t : ℝ, |t - y i| < ε ∧ Fin.snoc u' t ∈ A') ∧
        (∀ t₁ t₂ : ℝ, |t₁ - y i| < ε → Fin.snoc u' t₁ ∈ A' →
          |t₂ - y i| < ε → Fin.snoc u' t₂ ∈ A' → t₁ = t₂) := by
      intro i
      have h1 := hδi_spec i u' (by simpa only [Fin.init_snoc] using hu'.trans_le (hδ_le_i i))
      simpa only [Fin.snoc_last] using h1.2
    choose g hg_dist hg_mem using fun i : Fin r ↦ (hspec_i i).1
    have hg_mono : StrictMono g := by
      intro i j hij
      have hsep := hη_sep hij
      have hi := (abs_lt.mp (hg_dist i)).2
      have hj := (abs_lt.mp (hg_dist j)).1
      linarith
    have hrange : {t : ℝ | Fin.snoc u' t ∈ A'} = Set.range g := by
      ext t
      constructor
      · intro htA
        have htb := hA'sub (Fin.snoc u' t) htA
        simp only [Fin.snoc_last] at htb
        have ht_Ioo : t ∈ ⋃ i : Fin r, Set.Ioo (y i - ε) (y i + ε) := by
          by_contra hnot
          have htK : t ∈ K := ⟨⟨htb.2.1.le, htb.2.2.le⟩, hnot⟩
          obtain ⟨q, hqs, htq⟩ := Set.mem_iUnion₂.mp (hs htK)
          have htdist : |t - q.1| < ρ q := abs_lt.mpr ⟨by linarith [htq.1], by linarith [htq.2]⟩
          exact hρ_spec q u' t (hu'.trans_le (hδ_le_ρ q hqs)) htdist htA
        obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht_Ioo
        have htdist : |t - y i| < ε := abs_lt.mpr ⟨by linarith [hti.1], by linarith [hti.2]⟩
        exact ⟨i, ((hspec_i i).2 t (g i) htdist htA (hg_dist i) (hg_mem i)).symm⟩
      · rintro ⟨i, rfl⟩
        exact hg_mem i
    obtain ⟨hcard_eq, hnth_eq⟩ := nthElem_eq_of_strictMono hg_mono hrange
    refine ⟨hcard_eq, fun i ↦ ?_⟩
    change |nthElem {t : ℝ | Fin.snoc u' t ∈ A'} i.1 - y i| < ε
    rw [hnth_eq i]
    exact hg_dist i
  refine ⟨?_, fun i hi ↦ ?_⟩
  · obtain ⟨δ, hδ, hVsub, hspec⟩ := hcontrol η hη_pos le_rfl
    exact ⟨δ, hδ, hVsub, fun u' hu' ↦ (hspec u' hu').1⟩
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let ε' : ℝ := min ε η
    have hε' : 0 < ε' := lt_min hε hη_pos
    obtain ⟨δ, hδ, _, hspec⟩ := hcontrol ε' hε' (min_le_right ε η)
    refine ⟨δ, hδ, fun u' hu' ↦ ?_⟩
    have h1 := (hspec u' hu').2 ⟨i, hi⟩
    simpa only [Real.dist_eq, y] using h1.trans_le (min_le_left ε η)

/-! ### Nowhere-Density of `badLocus` -/

/-- Under open splitting (from `(I_d)`) and generic continuity (from `(II'_d)`), the unified bad
locus `badLocus V A'` has empty interior. -/
theorem interior_badLocus_eq_empty {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {A' : Set (Fin (d + 1) → ℝ)}
    (hV : D.IsDefinable V) (hA' : D.IsDefinable A')
    (hfin : ∀ u ∈ V, ({y : ℝ | Fin.snoc u y ∈ A'}).Finite)
    (hopen_split : ∀ {W E : Set (Fin d → ℝ)}, IsOpen W → W.Nonempty →
      D.IsDefinable W → D.IsDefinable E →
      ∃ W' : Set (Fin d → ℝ), IsOpen W' ∧ W'.Nonempty ∧ D.IsDefinable W' ∧
        W' ⊆ W ∧ (W' ⊆ E ∨ Disjoint W' E))
    (hopen_cont : ∀ {W : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ},
      IsOpen W → W.Nonempty → D.IsDefinableFun W f →
      ∃ W' : Set (Fin d → ℝ), IsOpen W' ∧ W'.Nonempty ∧ D.IsDefinable W' ∧
        W' ⊆ W ∧ ContinuousOn f W') :
    interior (badLocus V A') = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  intro u_init hu_init
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior u_init hu_init
  let W₀ : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Ioo (u_init i - r₀ / 2) (u_init i + r₀ / 2)
  have hW₀_cell : D.IsSmoothCell 0 (CellType.allBand d) W₀ :=
    IsSmoothCell.isSmoothCell_box D 0 fun i ↦ by linarith
  have hW₀_open : IsOpen W₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hW₀_def : D.IsDefinable W₀ := hW₀_cell.isDefinable
  have hW₀_ne : W₀.Nonempty := ⟨u_init, fun i _ ↦ ⟨by linarith, by linarith⟩⟩
  have hW₀_sub : W₀ ⊆ badLocus V A' := by
    intro u hu
    refine interior_subset (hball₀ ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀]
    intro i
    have hi := hu i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  -- Definable Skolem selector `h` with `(u, h u) ∈ closure A' \ regLocus V A'` on `W₀`.
  let R : Set (Fin (d + 1) → ℝ) :=
    {z | Fin.init z ∈ W₀ ∧ z ∈ closure A' \ regLocus V A'}
  have hR_def : D.IsDefinable R :=
    hW₀_def.preimage_init.inter (hA'.closure.sdiff (IsDefinable.regLocus hV hA'))
  obtain ⟨h, hh_def, hh_sel⟩ := exists_definableFun_skolem hR_def
  have hh_spec : ∀ u ∈ W₀, Fin.snoc u (h u) ∈ closure A' \ regLocus V A' := fun u hu ↦ by
    obtain ⟨_, y, hy⟩ := hW₀_sub hu
    have hmem := hh_sel u ⟨y, by simpa [R, hu] using hy⟩
    exact hmem.2
  -- Shrink `W₀` so `h` is continuous on nonempty open definable `W₁ ⊆ W₀`.
  obtain ⟨W₁, hW₁_open, hW₁_ne, hW₁_def, hW₁_sub, hh_cont⟩ :=
    hopen_cont hW₀_open hW₀_ne (hh_def.mono hW₀_def (Set.subset_univ W₀))
  -- Split `W₁` into `h u ∈ F_u` vs `h u ∉ F_u`.
  let E_in : Set (Fin d → ℝ) := {u | u ∈ W₁ ∧ Fin.snoc u (h u) ∈ A'}
  have hE_in_def : D.IsDefinable E_in := by
    have hmap : D.IsDefinableMap W₁ (fun u ↦ Fin.snoc u (h u)) := by
      refine ⟨hW₁_def, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
      · exact (hh_def.mono hW₁_def (Set.subset_univ W₁)).congr fun u _ ↦
          (Fin.snoc_last (α := fun _ ↦ ℝ) (h u) u).symm
      · exact (IsDefinableFun.proj hW₁_def i).congr fun u _ ↦
          (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (h u) u i).symm
    exact (hA'.preimage_map hmap).of_eq (by ext u; rfl)
  obtain ⟨W₂, hW₂_open, hW₂_ne, hW₂_def, hW₂_sub, hcase_in⟩ :=
    hopen_split hW₁_open hW₁_ne hW₁_def hE_in_def
  -- Helper: given definable `B ⊆ A'` whose fiber over every `u ∈ W₂` avoids `h u`, obtain a
  -- nonempty open `W₄ ⊆ W₂` and `c > 0` separating `B` from `h u` by `> c / 2` on `W₄`
  -- (or `B` has empty fibers on `W₃ ⊆ W₂`).
  have hsep : ∀ (B : Set (Fin (d + 1) → ℝ)), D.IsDefinable B → B ⊆ A' →
      (∀ u ∈ W₂, Fin.snoc u (h u) ∉ B) →
      ∃ (u₀ : Fin d → ℝ) (δ c : ℝ), u₀ ∈ W₂ ∧ 0 < δ ∧ 0 < c ∧ Metric.ball u₀ δ ⊆ W₂ ∧
        ∀ u ∈ Metric.ball u₀ δ, ∀ y : ℝ, Fin.snoc u y ∈ B → c < |y - h u| := by
    intro B hB hBsub hBmiss
    let E_ne : Set (Fin d → ℝ) := {u | ∃ y : ℝ, Fin.snoc u y ∈ B}
    have hE_ne_def : D.IsDefinable E_ne := hB.exists_snoc
    obtain ⟨W₃, hW₃_open, hW₃_ne, hW₃_def, hW₃_sub, hcase_ne⟩ :=
      hopen_split hW₂_open hW₂_ne hW₂_def hE_ne_def
    rcases hcase_ne with hsub_ne | hdisj_ne
    · -- Nonempty fiber on `W₃`: apply `infDist_fiber` to `B`.
      have hρ_raw := IsDefinableFun.infDist_fiber (p := d) (n := 1) hB
      let Φ : (Fin d → ℝ) → Fin (d + 1) → ℝ := fun u ↦ Fin.snoc u (h u)
      have hΦ_map : D.IsDefinableMap W₃ Φ := by
        refine ⟨hW₃_def, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
        · exact (hh_def.mono hW₃_def (Set.subset_univ W₃)).congr fun u _ ↦
            (Fin.snoc_last (α := fun _ ↦ ℝ) (h u) u).symm
        · exact (IsDefinableFun.proj hW₃_def i).congr fun u _ ↦
            (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (h u) u i).symm
      have hsnoc_ap : ∀ (u : Fin d → ℝ) (v : Fin 1 → ℝ),
          Fin.append u v = Fin.snoc u (v 0) := fun u v ↦ by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · change Fin.append u v (Fin.natAdd d 0) = _; simp [Fin.append_right]
        · change Fin.append u v (Fin.castAdd 1 i) = _; simp [Fin.append_left]
      have hΦ_L : ∀ u : Fin d → ℝ, splitLeft (p := d) (n := 1) (Φ u) = u := fun u ↦ by
        ext i; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) (h u) u i
      have hΦ_R : ∀ u : Fin d → ℝ, splitRight (p := d) (n := 1) (Φ u) = ![h u] := fun u ↦ by
        ext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ ℝ) (h u) u
      have hΦ_maps : ∀ u ∈ W₃,
          ({v : Fin 1 → ℝ | Fin.append (splitLeft (Φ u)) v ∈ B}).Nonempty := by
        intro u hu
        obtain ⟨y, hy⟩ := hsub_ne hu
        refine ⟨![y], ?_⟩
        change Fin.append (splitLeft (Φ u)) ![y] ∈ B
        rw [hΦ_L u, hsnoc_ap]
        exact hy
      let ρ : (Fin d → ℝ) → ℝ := fun u ↦
        Metric.infDist (splitRight (Φ u)) {v : Fin 1 → ℝ | Fin.append (splitLeft (Φ u)) v ∈ B}
      have hρ_def : D.IsDefinableFun W₃ ρ := hρ_raw.comp_map hΦ_map hΦ_maps
      obtain ⟨W₄, hW₄_open, ⟨u₀, hu₀⟩, _, hW₄_sub, hρ_cont⟩ :=
        hopen_cont hW₃_open hW₃_ne hρ_def
      have hρ_pos : 0 < ρ u₀ := by
        let S₀ : Set (Fin 1 → ℝ) := {v | Fin.append (splitLeft (Φ u₀)) v ∈ B}
        have hS₀_fin : S₀.Finite := by
          have hfin_u₀ : ({y : ℝ | Fin.snoc u₀ y ∈ B}).Finite :=
            (hfin u₀ (hW₀_sub (hW₁_sub (hW₂_sub (hW₃_sub (hW₄_sub hu₀))))).1).subset
              fun _ hy ↦ hBsub hy
          refine (hfin_u₀.image fun y : ℝ ↦ (![y] : Fin 1 → ℝ)).subset fun v hv ↦ ?_
          refine ⟨v 0, ?_, by ext i; fin_cases i; rfl⟩
          change Fin.append (splitLeft (Φ u₀)) v ∈ B at hv
          rw [hΦ_L u₀, hsnoc_ap] at hv
          exact hv
        have hS₀_closed : IsClosed S₀ := hS₀_fin.isClosed
        have hnot_mem : splitRight (Φ u₀) ∉ S₀ := by
          intro hm
          change Fin.append (splitLeft (Φ u₀)) (splitRight (Φ u₀)) ∈ B at hm
          rw [hΦ_L u₀, hΦ_R u₀, hsnoc_ap] at hm
          exact hBmiss u₀ (hW₃_sub (hW₄_sub hu₀)) hm
        have hne₀ : S₀.Nonempty := hΦ_maps u₀ (hW₄_sub hu₀)
        have hnn : 0 ≤ ρ u₀ := Metric.infDist_nonneg
        have hne_zero : ρ u₀ ≠ 0 := by
          intro h0
          exact hnot_mem ((hS₀_closed.mem_iff_infDist_zero hne₀).mpr h0)
        exact lt_of_le_of_ne hnn hne_zero.symm
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hW₄_open u₀ hu₀
      obtain ⟨δ₂, hδ₂, hρ_near⟩ :=
        Metric.continuousWithinAt_iff.mp (hρ_cont u₀ hu₀) (ρ u₀ / 2) (by linarith)
      let δ : ℝ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      refine ⟨u₀, δ, ρ u₀ / 2, hW₃_sub (hW₄_sub hu₀), hδ, by linarith,
        ((Metric.ball_subset_ball (min_le_left δ₁ δ₂)).trans hball₁).trans
          (hW₄_sub.trans hW₃_sub),
        fun u hu y hyB ↦ ?_⟩
      have huW₄ : u ∈ W₄ := hball₁ (Metric.ball_subset_ball (min_le_left δ₁ δ₂) hu)
      have hρ_gt : ρ u₀ / 2 < ρ u := by
        have hnear := hρ_near huW₄ (Metric.mem_ball.mp hu |>.trans_le (min_le_right δ₁ δ₂))
        rw [Real.dist_eq, abs_lt] at hnear
        linarith
      have hmem_B : (![y] : Fin 1 → ℝ) ∈ {v : Fin 1 → ℝ | Fin.append (splitLeft (Φ u)) v ∈ B} := by
        change Fin.append (splitLeft (Φ u)) ![y] ∈ B
        rw [hΦ_L u, hsnoc_ap]
        exact hyB
      have hle_dist : ρ u ≤ dist (splitRight (Φ u)) ![y] :=
        Metric.infDist_le_dist_of_mem hmem_B
      have hdist_eq : dist (splitRight (Φ u)) ![y] = |y - h u| := by
        rw [hΦ_R u]
        refine le_antisymm ((dist_pi_le_iff (abs_nonneg _)).mpr fun i ↦ ?_) ?_
        · fin_cases i; simp [Real.dist_eq, abs_sub_comm]
        · have h0 := dist_le_pi_dist (![h u] : Fin 1 → ℝ) ![y] 0
          simpa [Real.dist_eq, abs_sub_comm] using h0
      linarith
    · -- Empty fiber on `W₃`: any `c = 1` works vacuously!
      obtain ⟨u₀, hu₀⟩ := hW₃_ne
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW₃_open u₀ hu₀
      refine ⟨u₀, δ, 1, hW₃_sub hu₀, hδ, zero_lt_one, hball.trans hW₃_sub, fun u hu y hyB ↦ ?_⟩
      exact False.elim (Set.disjoint_left.mp hdisj_ne (hball hu) ⟨y, hyB⟩)
  -- Case split on `W₂ ⊆ E_in` vs `Disjoint W₂ E_in`.
  rcases hcase_in with hW₂_in | hW₂_out
  · -- `Fin.snoc u (h u) ∈ A'` for all `u ∈ W₂`.
    let G_h : Set (Fin (d + 1) → ℝ) := {z | Fin.init z ∈ W₂ ∧ z (Fin.last d) = h (Fin.init z)}
    have hG_h : D.IsDefinable G_h := hh_def.mono hW₂_def (Set.subset_univ W₂)
    let B : Set (Fin (d + 1) → ℝ) := A' \ G_h
    have hB_def : D.IsDefinable B := hA'.sdiff hG_h
    obtain ⟨u₀, δ₀, c, hu₀W₂, hδ₀, hc, hball₀_sub, hsep_B⟩ :=
      hsep B hB_def Set.sdiff_subset fun u hu hm ↦ hm.2 ⟨by simpa using hu, by simp⟩
    -- Prove `Fin.snoc u₀ (h u₀) ∈ regLocus V A'`, contradicting `hh_spec`.
    have hreg : Fin.snoc u₀ (h u₀) ∈ regLocus V A' := by
      have hu₀W₀ : u₀ ∈ W₀ := hW₁_sub (hW₂_sub hu₀W₂)
      refine ⟨(hW₂_in hu₀W₂).2, by simpa using (hW₀_sub hu₀W₀).1, c / 2, by linarith,
        fun ε hε hεc ↦ ?_⟩
      obtain ⟨δ₁, hδ₁, hh_near⟩ :=
        Metric.continuousWithinAt_iff.mp (hh_cont u₀ (hW₂_sub hu₀W₂)) ε hε
      let δ : ℝ := min δ₀ δ₁
      have hδ : 0 < δ := lt_min hδ₀ hδ₁
      refine ⟨δ, hδ, fun u' hu' ↦ ?_⟩
      simp only [Fin.init_snoc, Fin.snoc_last] at hu' ⊢
      have hu'ball : u' ∈ Metric.ball u₀ δ₀ := hu'.trans_le (min_le_left δ₀ δ₁)
      have hu'W₂ : u' ∈ W₂ := hball₀_sub hu'ball
      have hu'V : u' ∈ V := (hW₀_sub (hW₁_sub (hW₂_sub hu'W₂))).1
      have hh_close : |h u' - h u₀| < ε := by
        simpa only [Real.dist_eq] using
          hh_near (hW₂_sub hu'W₂) (hu'.trans_le (min_le_right δ₀ δ₁))
      refine ⟨hu'V, ⟨h u', hh_close, (hW₂_in hu'W₂).2⟩, fun t₁ t₂ ht₁ hA₁ ht₂ hA₂ ↦ ?_⟩
      have heq_h : ∀ t : ℝ, |t - h u₀| < ε → Fin.snoc u' t ∈ A' → t = h u' := by
        intro t ht hAt
        by_contra hne
        have htB : Fin.snoc u' t ∈ B := ⟨hAt, fun hG ↦ hne (by simpa using hG.2)⟩
        have hgt : c < |t - h u'| := hsep_B u' hu'ball t htB
        have htri : |t - h u'| ≤ |t - h u₀| + |h u' - h u₀| := by
          have := abs_sub_le t (h u₀) (h u')
          rwa [abs_sub_comm (h u₀) (h u')] at this
        linarith
      exact (heq_h t₁ ht₁ hA₁).trans (heq_h t₂ ht₂ hA₂).symm
    exact (hh_spec u₀ (hW₁_sub (hW₂_sub hu₀W₂))).2 hreg
  · -- `Fin.snoc u (h u) ∉ A'` for all `u ∈ W₂`: contradict `Fin.snoc u₀ (h u₀) ∈ closure A'`.
    obtain ⟨u₀, δ₀, c, hu₀W₂, hδ₀, hc, hball₀_sub, hsep_A⟩ :=
      hsep A' hA' Subset.rfl fun u hu hmem ↦ Set.disjoint_left.mp hW₂_out hu ⟨hW₂_sub hu, hmem⟩
    obtain ⟨δ₁, hδ₁, hh_near⟩ :=
      Metric.continuousWithinAt_iff.mp (hh_cont u₀ (hW₂_sub hu₀W₂)) (c / 2) (by linarith)
    let δ : ℝ := min (min δ₀ δ₁) (c / 2)
    have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by linarith)
    have hcl := (hh_spec u₀ (hW₁_sub (hW₂_sub hu₀W₂))).1
    obtain ⟨z, hzA, hz_ball⟩ :=
      Metric.mem_closure_iff.mp hcl δ hδ
    rw [dist_pi_lt_iff hδ] at hz_ball
    have hinit_dist : dist (Fin.init z) u₀ < min δ₀ δ₁ := by
      rw [dist_pi_lt_iff (lt_min hδ₀ hδ₁)]
      intro i
      have hzi := hz_ball i.castSucc
      simp only [Fin.snoc_castSucc] at hzi
      change dist (z i.castSucc) (u₀ i) < min δ₀ δ₁
      rw [dist_comm]
      exact hzi.trans_le (min_le_left _ _)
    have hball_z : Fin.init z ∈ Metric.ball u₀ δ₀ :=
      hinit_dist.trans_le (min_le_left δ₀ δ₁)
    have hh_close : |h (Fin.init z) - h u₀| < c / 2 := by
      simpa only [Real.dist_eq] using
        hh_near (hW₂_sub (hball₀_sub hball_z)) (hinit_dist.trans_le (min_le_right δ₀ δ₁))
    have hlast_close : |z (Fin.last d) - h u₀| < c / 2 := by
      have hzl := hz_ball (Fin.last d)
      simp only [Fin.snoc_last, Real.dist_eq] at hzl
      rw [abs_sub_comm] at hzl
      exact hzl.trans_le (min_le_right _ _)
    have hgt : c < |z (Fin.last d) - h (Fin.init z)| :=
      hsep_A (Fin.init z) hball_z (z (Fin.last d)) (by simpa only [Fin.snoc_init_self] using hzA)
    have htri : |z (Fin.last d) - h (Fin.init z)| ≤
        |z (Fin.last d) - h u₀| + |h (Fin.init z) - h u₀| := by
      have := abs_sub_le (z (Fin.last d)) (h u₀) (h (Fin.init z))
      rwa [abs_sub_comm (h u₀) (h (Fin.init z))] at this
    linarith

/-! ### Local Constancy on Connected Sets -/

/-- Any locally constant function on a connected metric subspace is constant. -/
theorem eq_const_of_locally_const_on_isConnected {α β : Type*} [MetricSpace α]
    {W : Set α} (hW : IsConnected W) {g : α → β}
    (hloc : ∀ u ∈ W, ∃ δ > 0, ∀ u' ∈ Metric.ball u δ ∩ W, g u' = g u) :
    ∃ c : β, ∀ u ∈ W, g u = c := by
  classical
  obtain ⟨u₀, hu₀⟩ := hW.nonempty
  refine ⟨g u₀, fun u hu ↦ ?_⟩
  choose δ hδ_pos hδ_const using fun x : W ↦ hloc x.1 x.2
  let U₁ : Set α := ⋃ x ∈ {x : W | g x.1 = g u₀}, Metric.ball x.1 (δ x)
  let U₂ : Set α := ⋃ x ∈ {x : W | g x.1 ≠ g u₀}, Metric.ball x.1 (δ x)
  have hU₁ : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU₂ : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hcov : W ⊆ U₁ ∪ U₂ := fun x hx ↦ by
    by_cases h : g x = g u₀
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨x, hx⟩, h, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨x, hx⟩, h, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  have hdisj : ¬ (W ∩ (U₁ ∩ U₂)).Nonempty := by
    rintro ⟨y, hyW, hy1, hy2⟩
    obtain ⟨x₁, hx₁, hyx₁⟩ := Set.mem_iUnion₂.mp hy1
    obtain ⟨x₂, hx₂, hyx₂⟩ := Set.mem_iUnion₂.mp hy2
    have e1 : g y = g x₁.1 := hδ_const x₁ y ⟨hyx₁, hyW⟩
    have e2 : g y = g x₂.1 := hδ_const x₂ y ⟨hyx₂, hyW⟩
    exact hx₂ (e2.symm.trans (e1.trans hx₁))
  by_contra hne
  have h1 : (W ∩ U₁).Nonempty :=
    ⟨u₀, hu₀, Set.mem_iUnion₂.mpr ⟨⟨u₀, hu₀⟩, rfl, Metric.mem_ball_self (hδ_pos ⟨u₀, hu₀⟩)⟩⟩
  have h2 : (W ∩ U₂).Nonempty :=
    ⟨u, hu, Set.mem_iUnion₂.mpr ⟨⟨u, hu⟩, hne, Metric.mem_ball_self (hδ_pos ⟨u, hu⟩)⟩⟩
  exact hdisj (hW.isPreconnected U₁ U₂ hU₁ hU₂ hcov h1 h2)

end OMinimalStructure

end Real
