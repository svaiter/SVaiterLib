/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/CellDecomposition.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/CellDecomposition.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OrderStatistics
public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# O-Minimal `C⁰` Cell Decomposition and Uniform Connected-Component Bounds

This module proves the full o-minimal `C⁰` Cell Decomposition Theorem in `Fin n → ℝ` for an
arbitrary o-minimal expansion `D : Real.OMinimalStructure` of the real field, together with:

1. **Cell restriction and preconnected frontier dichotomy** (`IsSmoothCell.restrict_init`,
   `isPreconnected_subset_or_disjoint_of_disjoint_frontier`).
2. **Finite-fiber cell partitioning over cells** (`exists_cellPartition_of_finite_fiber_on_cell`).
3. **Simultaneous induction for `(I_n)` and `(II'_n)`**:
   - `exists_cellPartition_zero`: finite `C⁰` cell partition of `ℝ^n` compatible with any finite
     family of `D`-definable sets.
   - `exists_continuousOn_open_subset`: generic continuity on nonempty open definable sets.
4. **Full `C⁰` function cell decomposition** (`exists_cellPartition_continuous`,
   `exists_cellPartition_continuous_fin`).
5. **Uniform fiber connected-component bound** (`exists_uniform_connectedComponent_bound`).
-/

@[expose] public section

open Set Filter Topology

namespace Real

namespace OMinimalStructure

/-! ### Auxiliary Cell, Topological, and Coordinate Lemmas -/

private lemma update_last_eq_snoc_init {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) :
    Function.update z (Fin.last n) t = Fin.snoc (Fin.init z) t := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp
  · simp [Fin.init]

private lemma isPreconnected_subset_or_disjoint_of_disjoint_frontier {α : Type*}
    [TopologicalSpace α] {J S : Set α} (hJ : IsPreconnected J) (hd : Disjoint J (frontier S)) :
    J ⊆ S ∨ Disjoint J S := by
  have hcov : J ⊆ interior S ∪ (closure S)ᶜ := fun x hx ↦ by
    by_cases h : x ∈ interior S
    · exact Or.inl h
    · exact Or.inr fun hcl ↦ Set.disjoint_left.mp hd hx ⟨hcl, h⟩
  by_cases h1 : (J ∩ interior S).Nonempty
  · by_cases h2 : (J ∩ (closure S)ᶜ).Nonempty
    · exfalso
      obtain ⟨y, _, hyint, hyncl⟩ := hJ (interior S) (closure S)ᶜ isOpen_interior
        isClosed_closure.isOpen_compl hcov h1 h2
      exact hyncl (subset_closure (interior_subset hyint))
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      refine Or.inl fun x hx ↦ ?_
      rcases hcov hx with hint | hncl
      · exact interior_subset hint
      · exfalso
        have hmem : x ∈ J ∩ (closure S)ᶜ := ⟨hx, hncl⟩
        rw [h2] at hmem
        exact hmem
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    refine Or.inr (Set.disjoint_left.mpr fun x hxJ hxS ↦ ?_)
    rcases hcov hxJ with hint | hncl
    · have hmem : x ∈ J ∩ interior S := ⟨hxJ, hint⟩
      rw [h1] at hmem
      exact hmem
    · exact hncl (subset_closure hxS)

/-- Restricting the base of a `C^k` cell `C ⊆ Fin (n + 1) → ℝ` to a `C^k` subcell
`B' ⊆ Fin.init '' C` yields a `C^k` cell `C ∩ {z | Fin.init z ∈ B'}`. -/
theorem IsSmoothCell.restrict_init {D : OMinimalStructure} {k n : ℕ} {σ : CellType (n + 1)}
    {C : Set (Fin (n + 1) → ℝ)} (hC : D.IsSmoothCell k σ C)
    {τ' : CellType n} {B' : Set (Fin n → ℝ)} (hB' : D.IsSmoothCell k τ' B')
    (hsub : B' ⊆ Fin.init '' C) :
    ∃ σ' : CellType (n + 1), D.IsSmoothCell k σ' (C ∩ {z | Fin.init z ∈ B'}) := by
  cases hC with
  | @graph _ τ B f hB hf =>
    have hB'B : B' ⊆ B := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := hsub hx
      exact hz.1
    refine ⟨.graph τ', (IsSmoothCell.graph hB' (hB'.isCellFunOn_subset hB'B hf)).of_eq ?_⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hzB', hzf⟩ ↦ ⟨⟨hB'B hzB', hzf⟩, hzB'⟩, fun ⟨⟨_, hzf⟩, hzB'⟩ ↦ ⟨hzB', hzf⟩⟩
  | @bandOpen _ τ B hB =>
    have hB'B : B' ⊆ B := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := hsub hx
      exact hz
    refine ⟨.band τ', (IsSmoothCell.bandOpen hB').of_eq ?_⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hzB' ↦ ⟨hB'B hzB', hzB'⟩, fun ⟨_, hzB'⟩ ↦ hzB'⟩
  | @bandUpper _ τ B g hB hg =>
    have hB'B : B' ⊆ B := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := hsub hx
      exact hz.1
    refine ⟨.band τ', (IsSmoothCell.bandUpper hB' (hB'.isCellFunOn_subset hB'B hg)).of_eq ?_⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hzB', hzg⟩ ↦ ⟨⟨hB'B hzB', hzg⟩, hzB'⟩, fun ⟨⟨_, hzg⟩, hzB'⟩ ↦ ⟨hzB', hzg⟩⟩
  | @bandLower _ τ B f hB hf =>
    have hB'B : B' ⊆ B := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := hsub hx
      exact hz.1
    refine ⟨.band τ', (IsSmoothCell.bandLower hB' (hB'.isCellFunOn_subset hB'B hf)).of_eq ?_⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hzB', hzf⟩ ↦ ⟨⟨hB'B hzB', hzf⟩, hzB'⟩, fun ⟨⟨_, hzf⟩, hzB'⟩ ↦ ⟨hzB', hzf⟩⟩
  | @bandBounded _ τ B f g hB hf hg hlt =>
    have hB'B : B' ⊆ B := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := hsub hx
      exact hz.1
    refine ⟨.band τ', (IsSmoothCell.bandBounded hB' (hB'.isCellFunOn_subset hB'B hf)
      (hB'.isCellFunOn_subset hB'B hg) fun x hx ↦ hlt x (hB'B hx)).of_eq ?_⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hzB', h1, h2⟩ ↦ ⟨⟨hB'B hzB', h1, h2⟩, hzB'⟩,
      fun ⟨⟨_, h1, h2⟩, hzB'⟩ ↦ ⟨hzB', h1, h2⟩⟩

private lemma exists_box_subset_of_isOpen {D : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUo : IsOpen U) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U) :
    ∃ (a b : Fin n → ℝ), (∀ i, a i < b i) ∧
      x₀ ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ∧
      Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ⊆ U ∧
      D.IsDefinable (Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  refine ⟨fun i ↦ x₀ i - r / 2, fun i ↦ x₀ i + r / 2, fun i ↦ by linarith,
    fun i _ ↦ ⟨by linarith, by linarith⟩, ?_,
    (IsSmoothCell.isSmoothCell_box D 0 fun i ↦ by linarith).isDefinable⟩
  intro x hx
  refine hball ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  have hi := hx i (Set.mem_univ i)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private lemma isDefinable_frontier_snoc {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {z : Fin (n + 1) → ℝ |
      z (Fin.last n) ∈ frontier {y : ℝ | Fin.snoc (Fin.init z) y ∈ A}} := by
  let e : ℝ ≃ₜ (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ).symm
  have hsnoc_ap : ∀ (u : Fin n → ℝ) (v : Fin 1 → ℝ),
      Fin.append u v = Fin.snoc u (v 0) := fun u v ↦ by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change Fin.append u v (Fin.natAdd n 0) = _; simp [Fin.append_right]
    · change Fin.append u v (Fin.castAdd 1 i) = _; simp [Fin.append_left]
  refine (IsDefinable.frontier_fiber (p := n) (n := 1) hA).of_eq (Set.ext fun z ↦ ?_)
  have hL : splitLeft (p := n) (n := 1) z = Fin.init z := by
    ext i; rfl
  have hR : splitRight (p := n) (n := 1) z = e (z (Fin.last n)) := by
    ext i; fin_cases i; rfl
  have hpre : {y : ℝ | Fin.snoc (Fin.init z) y ∈ A} =
      e ⁻¹' {v : Fin 1 → ℝ | Fin.append (splitLeft (p := n) (n := 1) z) v ∈ A} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, hL, hsnoc_ap]
    rfl
  change splitRight (p := n) (n := 1) z ∈
      frontier {v : Fin 1 → ℝ | Fin.append (splitLeft (p := n) (n := 1) z) v ∈ A} ↔
    z (Fin.last n) ∈ frontier {y : ℝ | Fin.snoc (Fin.init z) y ∈ A}
  rw [hpre, ← e.preimage_frontier, mem_preimage, hR]

/-! ### Induction Hypotheses `(I_n)` and `(II'_n)` -/

private def CellDecompProp (D : OMinimalStructure) (n : ℕ) : Prop :=
  ∀ 𝒜 : Finset (Set (Fin n → ℝ)), (∀ A ∈ 𝒜, D.IsDefinable A) →
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition 0 𝒟 ∧
      ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A

private def GenericContProp (D : OMinimalStructure) (n : ℕ) : Prop :=
  ∀ {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ},
    IsOpen U → U.Nonempty → D.IsDefinableFun U f →
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ W.Nonempty ∧ D.IsDefinable W ∧ W ⊆ U ∧ ContinuousOn f W

private lemma open_split_of_cellDecomp {D : OMinimalStructure} {d : ℕ}
    (hI : CellDecompProp D d) {W E : Set (Fin d → ℝ)}
    (hWo : IsOpen W) (hWne : W.Nonempty) (hW : D.IsDefinable W) (hE : D.IsDefinable E) :
    ∃ W' : Set (Fin d → ℝ), IsOpen W' ∧ W'.Nonempty ∧ D.IsDefinable W' ∧
      W' ⊆ W ∧ (W' ⊆ E ∨ Disjoint W' E) := by
  classical
  obtain ⟨𝒟, h𝒟, hcompat⟩ := hI {W, E} fun A hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact hW
    · rw [Finset.mem_singleton.mp hA']; exact hE
  obtain ⟨C, hC𝒟, τ, hCcell, hCdim, hCW⟩ := h𝒟.exists_open_cell_subset_of_isOpen hWo hWne
    fun C hC ↦ hcompat C hC W (Finset.mem_insert_self W {E})
  exact ⟨C, hCcell.isOpen_of_dim_eq hCdim, hCcell.nonempty, hCcell.isDefinable, hCW,
    hcompat C hC𝒟 E (Finset.mem_insert_of_mem (Finset.mem_singleton_self E))⟩

/-! ### Finite-Fiber Partitioning Over a Cell -/

private lemma exists_cellPartition_of_finite_fiber_on_cell {D : OMinimalStructure} {n : ℕ}
    (hI : ∀ d ≤ n, CellDecompProp D d) (hII' : ∀ d ≤ n, GenericContProp D d)
    {τ : CellType n} {B : Set (Fin n → ℝ)} (hB : D.IsSmoothCell 0 τ B)
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A)
    (hAsub : ∀ z ∈ A, Fin.init z ∈ B ∧ -1 < z (Fin.last n) ∧ z (Fin.last n) < 1)
    (hfin : ∀ x ∈ B, ({y : ℝ | Fin.snoc x y ∈ A}).Finite) :
    ∃ ℬ : Finset (Set (Fin n → ℝ)),
      (∀ C ∈ ℬ, ∃ σ : CellType n, D.IsSmoothCell 0 σ C) ∧
      (ℬ : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
      ⋃ C ∈ ℬ, C = B ∧
      ∀ C ∈ ℬ, ∃ (r : ℕ) (g : Fin r → (Fin n → ℝ) → ℝ),
        (∀ i : Fin r, D.IsDefinableFun C (g i) ∧ ContinuousOn (g i) C) ∧
        (∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ C, g i x < g j x) ∧
        (∀ x ∈ C, {y : ℝ | Fin.snoc x y ∈ A} = Set.range (fun i ↦ g i x)) := by
  classical
  have hmain : ∀ d : ℕ, d ≤ n → ∀ {τ : CellType n} {B : Set (Fin n → ℝ)},
      τ.dim = d → D.IsSmoothCell 0 τ B →
      ∀ {A : Set (Fin (n + 1) → ℝ)}, D.IsDefinable A →
      (∀ z ∈ A, Fin.init z ∈ B ∧ -1 < z (Fin.last n) ∧ z (Fin.last n) < 1) →
      (∀ x ∈ B, ({y : ℝ | Fin.snoc x y ∈ A}).Finite) →
      ∃ ℬ : Finset (Set (Fin n → ℝ)),
        (∀ C ∈ ℬ, ∃ σ : CellType n, D.IsSmoothCell 0 σ C) ∧
        (ℬ : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
        ⋃ C ∈ ℬ, C = B ∧
        ∀ C ∈ ℬ, ∃ (r : ℕ) (g : Fin r → (Fin n → ℝ) → ℝ),
          (∀ i : Fin r, D.IsDefinableFun C (g i) ∧ ContinuousOn (g i) C) ∧
          (∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ C, g i x < g j x) ∧
          (∀ x ∈ C, {y : ℝ | Fin.snoc x y ∈ A} = Set.range (fun i ↦ g i x)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd τ B hdim hB A hA hAsub hfin
      subst hdim
      let V : Set (Fin τ.dim → ℝ) := τ.openProj '' B
      obtain ⟨hVo, Ψ, hΨ_def, _, hΨ_in, hΨ_inv⟩ := hB.exists_param
      have hV_def : D.IsDefinable V := hΨ_def.1
      let Φ : (Fin (τ.dim + 1) → ℝ) → Fin (n + 1) → ℝ :=
        fun w ↦ Fin.snoc (Ψ (Fin.init w)) (w (Fin.last τ.dim))
      have hΦ_map : D.IsDefinableMap {w : Fin (τ.dim + 1) → ℝ | Fin.init w ∈ V} Φ := by
        refine ⟨hV_def.preimage_init, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
        · exact (IsDefinableFun.proj hV_def.preimage_init (Fin.last τ.dim)).congr fun w _ ↦
            (Fin.snoc_last (α := fun _ ↦ ℝ) (w (Fin.last τ.dim)) (Ψ (Fin.init w))).symm
        · have hinit_map : D.IsDefinableMap {w : Fin (τ.dim + 1) → ℝ | Fin.init w ∈ V} Fin.init :=
            ⟨hV_def.preimage_init, fun j ↦
              IsDefinableFun.proj hV_def.preimage_init j.castSucc⟩
          exact ((hΨ_def.2 i).comp_map hinit_map fun _ hw ↦ hw).congr fun w _ ↦
            (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (w (Fin.last τ.dim)) (Ψ (Fin.init w)) i).symm
      let A' : Set (Fin (τ.dim + 1) → ℝ) := {w | Fin.init w ∈ V ∧ Φ w ∈ A}
      have hA'_def : D.IsDefinable A' := hA.preimage_map hΦ_map
      have hA'_fiber : ∀ u ∈ V, {y : ℝ | Fin.snoc u y ∈ A'} = {y : ℝ | Fin.snoc (Ψ u) y ∈ A} := by
        intro u hu
        ext y
        simp only [A', Φ, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, hu, true_and]
      have hA'_sub : ∀ w ∈ A', Fin.init w ∈ V ∧ -1 < w (Fin.last τ.dim) ∧ w (Fin.last τ.dim) < 1 :=
        fun w ⟨hwV, hwA⟩ ↦ by
          have hb := hAsub (Φ w) hwA
          simp only [Φ, Fin.snoc_last] at hb
          exact ⟨hwV, hb.2.1, hb.2.2⟩
      have hA'_fin : ∀ u ∈ V, ({y : ℝ | Fin.snoc u y ∈ A'}).Finite := fun u hu ↦ by
        rw [hA'_fiber u hu]
        exact hfin (Ψ u) (hΨ_in u hu).1
      let E : Set (Fin τ.dim → ℝ) := badLocus V A'
      have hE_def : D.IsDefinable E := IsDefinable.badLocus hV_def hA'_def
      have hE_int : interior E = ∅ :=
        interior_badLocus_eq_empty hV_def hA'_def hA'_fin
          (fun hWo hWne hW hE' ↦ open_split_of_cellDecomp (hI τ.dim hd) hWo hWne hW hE')
          (fun hWo hWne hf ↦ hII' τ.dim hd hWo hWne hf)
      obtain ⟨𝒟, h𝒟, hcompat⟩ := hI τ.dim hd {V, E} fun S hS ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact hV_def
        · rw [Finset.mem_singleton.mp hS']; exact hE_def
      let 𝒟V : Finset (Set (Fin τ.dim → ℝ)) := 𝒟.filter fun W ↦ W ⊆ V
      have h𝒟V_cov : ⋃ W ∈ 𝒟V, W = V := by
        ext u
        simp only [Set.mem_iUnion, exists_prop, 𝒟V, Finset.mem_filter]
        constructor
        · rintro ⟨W, ⟨_, hWV⟩, huW⟩; exact hWV huW
        · intro huV
          have hu_univ : u ∈ ⋃ W ∈ 𝒟, W := h𝒟.2.2 ▸ Set.mem_univ u
          obtain ⟨W, hW𝒟, huW⟩ := Set.mem_iUnion₂.mp hu_univ
          rcases hcompat W hW𝒟 V (Finset.mem_insert_self V {E}) with hWV | hdisj
          · exact ⟨W, ⟨hW𝒟, hWV⟩, huW⟩
          · exact False.elim (Set.disjoint_left.mp hdisj huW huV)
      have hpiece : ∀ W ∈ 𝒟V,
          ∃ ℬW : Finset (Set (Fin n → ℝ)),
            (∀ C ∈ ℬW, ∃ σ : CellType n, D.IsSmoothCell 0 σ C) ∧
            (ℬW : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
            ⋃ C ∈ ℬW, C = Ψ '' W ∧
            ∀ C ∈ ℬW, ∃ (r : ℕ) (g : Fin r → (Fin n → ℝ) → ℝ),
              (∀ i : Fin r, D.IsDefinableFun C (g i) ∧ ContinuousOn (g i) C) ∧
              (∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ C, g i x < g j x) ∧
              (∀ x ∈ C, {y : ℝ | Fin.snoc x y ∈ A} = Set.range (fun i ↦ g i x)) := by
        intro W hW
        have hW𝒟 : W ∈ 𝒟 := (Finset.mem_filter.mp hW).1
        have hWV : W ⊆ V := (Finset.mem_filter.mp hW).2
        obtain ⟨σ, hWcell⟩ := h𝒟.1 W hW𝒟
        obtain ⟨τW, hCW_cell, hdimW⟩ := hB.image_param_cell hΨ_in hΨ_inv hWcell hWV
        rcases hcompat W hW𝒟 E (Finset.mem_insert_of_mem (Finset.mem_singleton_self E)) with
            hWE | hWdisj
        · have hlt : τW.dim < τ.dim := by
            rw [hdimW]
            refine lt_of_le_of_ne σ.dim_le fun heq ↦ ?_
            have hWopen : IsOpen W := hWcell.isOpen_of_dim_eq heq
            obtain ⟨u₀, hu₀⟩ := hWcell.nonempty
            have hint : u₀ ∈ interior E := (interior_maximal hWE hWopen) hu₀
            rw [hE_int] at hint
            exact hint
          let AW : Set (Fin (n + 1) → ℝ) := {z | z ∈ A ∧ Fin.init z ∈ Ψ '' W}
          have hAW_def : D.IsDefinable AW := hA.inter hCW_cell.isDefinable.preimage_init
          have hAW_sub : ∀ z ∈ AW,
              Fin.init z ∈ Ψ '' W ∧ -1 < z (Fin.last n) ∧ z (Fin.last n) < 1 :=
            fun z ⟨hzA, hzCW⟩ ↦ ⟨hzCW, (hAsub z hzA).2.1, (hAsub z hzA).2.2⟩
          have hAW_fin : ∀ x ∈ Ψ '' W, ({y : ℝ | Fin.snoc x y ∈ AW}).Finite := by
            rintro _ ⟨u, huW, rfl⟩
            exact (hfin (Ψ u) (hΨ_in u (hWV huW)).1).subset fun _ hy ↦ hy.1
          obtain ⟨ℬW, h1, h2, h3, h4⟩ :=
            ih τW.dim hlt (hlt.le.trans hd) rfl hCW_cell hAW_def hAW_sub hAW_fin
          refine ⟨ℬW, h1, h2, h3, fun C hC ↦ ?_⟩
          obtain ⟨r, g, hg1, hg2, hg3⟩ := h4 C hC
          refine ⟨r, g, hg1, hg2, fun x hxC ↦ ?_⟩
          have hxCW : x ∈ Ψ '' W := h3 ▸ Set.mem_biUnion hC hxC
          have hEq : {y : ℝ | Fin.snoc x y ∈ A} = {y : ℝ | Fin.snoc x y ∈ AW} := by
            ext y; simp only [AW, mem_ofPred_eq, Fin.init_snoc, iff_self_and]
            intro _; exact hxCW
          rw [hEq]
          exact hg3 x hxC
        · have hloc_card : ∀ u ∈ W, ∃ δ > 0, ∀ u' ∈ Metric.ball u δ ∩ W,
              ({y : ℝ | Fin.snoc u' y ∈ A'}).ncard = ({y : ℝ | Fin.snoc u y ∈ A'}).ncard := by
            intro u huW
            have hgood : u ∉ badLocus V A' := Set.disjoint_left.mp hWdisj huW
            obtain ⟨⟨δ, hδ, _, hconst⟩, _⟩ :=
              locally_const_and_continuous_orderStat_of_notMem_badLocus hVo hA'_sub hA'_fin
                (hWV huW) hgood
            exact ⟨δ, hδ, fun u' hu' ↦ hconst u' hu'.1⟩
          obtain ⟨r, hr⟩ := eq_const_of_locally_const_on_isConnected hWcell.isConnected hloc_card
          have hord_def : ∀ i : Fin r, D.IsDefinableFun W (orderStat A' i.1) := fun i ↦
            IsDefinableFun.orderStat hWcell.isDefinable hA'_def
              (fun u hu ↦ hA'_fin u (hWV hu)) (fun u hu ↦ (hr u hu).ge) i.1 i.2
          have hord_cont : ∀ i : Fin r, ContinuousOn (orderStat A' i.1) W := fun i u huW ↦ by
            have hgood : u ∉ badLocus V A' := Set.disjoint_left.mp hWdisj huW
            have hca := (locally_const_and_continuous_orderStat_of_notMem_badLocus hVo hA'_sub
              hA'_fin (hWV huW) hgood).2 i.1 (by rw [hr u huW]; exact i.2)
            exact hca.continuousWithinAt
          let g : Fin r → (Fin n → ℝ) → ℝ := fun i x ↦ orderStat A' i.1 (τ.openProj x)
          refine ⟨{Ψ '' W}, fun C hC ↦ ?_, by simp, by simp, fun C hC ↦ ?_⟩
          · rw [Finset.mem_singleton.mp hC]; exact ⟨τW, hCW_cell⟩
          · rw [Finset.mem_singleton.mp hC]
            have hmaps : Set.MapsTo τ.openProj (Ψ '' W) W := by
              rintro _ ⟨u, huW, rfl⟩; rw [(hΨ_in u (hWV huW)).2]; exact huW
            refine ⟨r, g, fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩
            · exact (hord_def i).comp_map
                (CellType.isDefinableMap_openProj D τ hCW_cell.isDefinable) hmaps
            · exact (hord_cont i).comp τ.continuous_openProj.continuousOn hmaps
            · intro i j hij x hx
              obtain ⟨u, huW, rfl⟩ := hx
              rw [show g i (Ψ u) = orderStat A' i.1 u by simp [g, (hΨ_in u (hWV huW)).2],
                show g j (Ψ u) = orderStat A' j.1 u by simp [g, (hΨ_in u (hWV huW)).2]]
              exact (nthElem_spec (hA'_fin u (hWV huW))).2.1 i.1 j.1 hij
                (by rw [hr u huW]; exact j.2)
            · intro x hx
              obtain ⟨u, huW, rfl⟩ := hx
              have hfib := hA'_fiber u (hWV huW)
              obtain ⟨hmem, _, hcov⟩ := nthElem_spec (hA'_fin u (hWV huW))
              rw [hr u huW] at hmem hcov
              ext y
              rw [show (y ∈ {y : ℝ | Fin.snoc (Ψ u) y ∈ A}) ↔ (y ∈ {y : ℝ | Fin.snoc u y ∈ A'})
                from by rw [hfib]]
              constructor
              · intro hy
                obtain ⟨i, hi, rfl⟩ := hcov y hy
                exact ⟨⟨i, hi⟩, by simp [g, (hΨ_in u (hWV huW)).2]⟩
              · rintro ⟨i, rfl⟩
                simpa [g, (hΨ_in u (hWV huW)).2] using hmem i.1 i.2
      choose ℬW hℬW_cell hℬW_disj hℬW_cov hℬW_spec using fun W : 𝒟V ↦ hpiece W.1 W.2
      let ℬ : Finset (Set (Fin n → ℝ)) := 𝒟V.attach.biUnion ℬW
      have hΨ_disj : ∀ W₁ W₂ : 𝒟V, W₁ ≠ W₂ → Disjoint (Ψ '' W₁.1) (Ψ '' W₂.1) := by
        intro W₁ W₂ hne
        refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        obtain ⟨u₁, hu₁, rfl⟩ := hz1
        obtain ⟨u₂, hu₂, hEq⟩ := hz2
        have hu_eq : u₁ = u₂ := by
          have h1 := (hΨ_in u₁ ((Finset.mem_filter.mp W₁.2).2 hu₁)).2
          have h2 := (hΨ_in u₂ ((Finset.mem_filter.mp W₂.2).2 hu₂)).2
          rw [← h1, ← h2, hEq]
        subst hu_eq
        have hWne : W₁.1 ≠ W₂.1 := fun h ↦ hne (Subtype.ext h)
        exact Set.disjoint_left.mp
          (h𝒟.2.1 (Finset.mem_filter.mp W₁.2).1 (Finset.mem_filter.mp W₂.2).1 hWne) hu₁ hu₂
      refine ⟨ℬ, ?_, ?_, ?_, ?_⟩
      · intro C hC
        obtain ⟨W, _, hCW⟩ := Finset.mem_biUnion.mp hC
        exact hℬW_cell W C hCW
      · intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨W₁, _, hC₁W⟩ := Finset.mem_biUnion.mp hC₁
        obtain ⟨W₂, _, hC₂W⟩ := Finset.mem_biUnion.mp hC₂
        by_cases hW : W₁ = W₂
        · subst hW; exact hℬW_disj W₁ hC₁W hC₂W hne
        · have hsub1 : C₁ ⊆ Ψ '' W₁.1 :=
            hℬW_cov W₁ ▸ Set.subset_biUnion_of_mem (u := fun C ↦ C) hC₁W
          have hsub2 : C₂ ⊆ Ψ '' W₂.1 :=
            hℬW_cov W₂ ▸ Set.subset_biUnion_of_mem (u := fun C ↦ C) hC₂W
          exact (hΨ_disj W₁ W₂ hW).mono hsub1 hsub2
      · ext x
        simp only [ℬ, Set.mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨C, ⟨W, hCW⟩, hxC⟩
          have hxΨ : x ∈ Ψ '' W.1 := hℬW_cov W ▸ Set.mem_biUnion hCW hxC
          obtain ⟨u, huW, rfl⟩ := hxΨ
          exact (hΨ_in u ((Finset.mem_filter.mp W.2).2 huW)).1
        · intro hxB
          have huV : τ.openProj x ∈ V := ⟨x, hxB, rfl⟩
          rw [← h𝒟V_cov] at huV
          obtain ⟨W, hW, huW⟩ := Set.mem_iUnion₂.mp huV
          have hxΨ : x ∈ Ψ '' W := ⟨τ.openProj x, huW, hΨ_inv x hxB⟩
          rw [← hℬW_cov ⟨W, hW⟩] at hxΨ
          obtain ⟨C, hCW, hxC⟩ := Set.mem_iUnion₂.mp hxΨ
          exact ⟨C, ⟨⟨W, hW⟩, hCW⟩, hxC⟩
      · intro C hC
        obtain ⟨W, _, hCW⟩ := Finset.mem_biUnion.mp hC
        exact hℬW_spec W C hCW
  exact hmain τ.dim τ.dim_le rfl hB hA hAsub hfin

/-! ### Inductive Step `(I_d) + (II'_d)` (for `d ≤ n`) ⟹ `(I_{n+1})` -/

private lemma cellPartition_succ {D : OMinimalStructure} {n : ℕ}
    (hI : ∀ d ≤ n, CellDecompProp D d) (hII' : ∀ d ≤ n, GenericContProp D d) :
    CellDecompProp D (n + 1) := by
  classical
  intro 𝒜 h𝒜
  let F : Set (Fin (n + 1) → ℝ) :=
    ⋃ A ∈ 𝒜, {z : Fin (n + 1) → ℝ | z (Fin.last n) ∈ frontier {y : ℝ | Fin.snoc (Fin.init z) y ∈ A}}
  have hF_def : D.IsDefinable F :=
    IsDefinable.biUnion_finset 𝒜 fun A hA ↦ isDefinable_frontier_snoc (h𝒜 A hA)
  have hF_fin : ∀ x : Fin n → ℝ, ({y : ℝ | Fin.snoc x y ∈ F}).Finite := by
    intro x
    have hEq : {y : ℝ | Fin.snoc x y ∈ F} =
        ⋃ A ∈ 𝒜, frontier {y : ℝ | Fin.snoc x y ∈ A} := by
      ext y; simp [F]
    rw [hEq]
    refine 𝒜.finite_toSet.biUnion fun A hA ↦ ?_
    have hAx_def : D.IsDefinable {v : Fin 1 → ℝ | Fin.snoc x (v 0) ∈ A} := by
      have hmap : D.IsDefinableMap Set.univ (fun v : Fin 1 → ℝ ↦ Fin.snoc x (v 0)) := by
        refine ⟨IsDefinable.univ D 1, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
        · exact (IsDefinableFun.proj (IsDefinable.univ D 1) 0).congr fun v _ ↦
            (Fin.snoc_last (α := fun _ ↦ ℝ) (v 0) x).symm
        · exact (IsDefinableFun.const (IsDefinable.univ D 1) (x i)).congr fun v _ ↦
            (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (v 0) x i).symm
      exact ((h𝒜 A hA).preimage_map hmap).of_eq (by ext v; simp)
    have hfupi : ({y : ℝ | Fin.snoc x y ∈ A}).IsFiniteUnionOfPointsAndIntervals := by
      convert hAx_def.isFiniteUnionOfPointsAndIntervals_fin_one using 1
      ext y; simp
    exact Set.isFiniteUnionOfPointsAndIntervals_iff_finite_frontier.mp hfupi
  let U_Ioo : Set (Fin (n + 1) → ℝ) := {z | -1 < z (Fin.last n) ∧ z (Fin.last n) < 1}
  have hU_Ioo : D.IsDefinable U_Ioo :=
    (IsDefinable.const_lt_coord D (-1) (Fin.last n)).inter
      (IsDefinable.coord_lt_const D (Fin.last n) 1)
  let Φ_unsq : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun z ↦ Fin.snoc (Fin.init z) (unsquash (z (Fin.last n)))
  have hΦ_unsq : D.IsDefinableMap U_Ioo Φ_unsq := by
    refine ⟨hU_Ioo, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
    · have hproj : D.IsDefinableMap U_Ioo (fun z : Fin (n + 1) → ℝ ↦ ![z (Fin.last n)]) :=
        ⟨hU_Ioo, fun j ↦ by fin_cases j; exact IsDefinableFun.proj hU_Ioo (Fin.last n)⟩
      exact ((IsDefinableFun.unsquash_unary D).comp_map hproj fun z hz ↦ hz).congr fun z _ ↦
        (Fin.snoc_last (α := fun _ ↦ ℝ) (unsquash (z (Fin.last n))) (Fin.init z)).symm
    · exact (IsDefinableFun.proj hU_Ioo i.castSucc).congr fun z _ ↦
        (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (unsquash (z (Fin.last n))) (Fin.init z) i).symm
  let F_sq : Set (Fin (n + 1) → ℝ) := {z | z ∈ U_Ioo ∧ Φ_unsq z ∈ F}
  have hF_sq_def : D.IsDefinable F_sq := hF_def.preimage_map hΦ_unsq
  have hF_sq_fin : ∀ x : Fin n → ℝ, ({t : ℝ | Fin.snoc x t ∈ F_sq}).Finite := fun x ↦ by
    refine ((hF_fin x).image squash).subset fun t ht ↦ ?_
    refine ⟨unsquash t, ?_, squash_unsquash (by simpa [U_Ioo] using ht.1)⟩
    simpa [F_sq, Φ_unsq] using ht.2
  obtain ⟨𝒟₀, h𝒟₀, _⟩ := hI n le_rfl ∅ fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  have hbase_step : ∀ B₀ ∈ 𝒟₀,
      ∃ 𝒞₀ : Finset (Set (Fin (n + 1) → ℝ)),
        (∀ C ∈ 𝒞₀, ∃ σ : CellType (n + 1), D.IsSmoothCell 0 σ C) ∧
        (𝒞₀ : Set (Set (Fin (n + 1) → ℝ))).PairwiseDisjoint id ∧
        ⋃ C ∈ 𝒞₀, C = {z : Fin (n + 1) → ℝ | Fin.init z ∈ B₀} ∧
        ∀ C ∈ 𝒞₀, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A := by
    intro B₀ hB₀
    obtain ⟨τ₀, hB₀_cell⟩ := h𝒟₀.1 B₀ hB₀
    let F₀ : Set (Fin (n + 1) → ℝ) := {z | z ∈ F_sq ∧ Fin.init z ∈ B₀}
    have hF₀_def : D.IsDefinable F₀ := hF_sq_def.inter hB₀_cell.isDefinable.preimage_init
    obtain ⟨ℬ, hℬ_cell, hℬ_disj, hℬ_cov, hℬ_spec⟩ :=
      exists_cellPartition_of_finite_fiber_on_cell hI hII' hB₀_cell hF₀_def
        (fun z ⟨hzF, hzB⟩ ↦ ⟨hzB, hzF.1.1, hzF.1.2⟩)
        (fun x _ ↦ (hF_sq_fin x).subset fun _ hy ↦ hy.1)
    have hover_B : ∀ B ∈ ℬ,
        ∃ 𝒞B : Finset (Set (Fin (n + 1) → ℝ)),
          (∀ C ∈ 𝒞B, ∃ σ : CellType (n + 1), D.IsSmoothCell 0 σ C) ∧
          (𝒞B : Set (Set (Fin (n + 1) → ℝ))).PairwiseDisjoint id ∧
          ⋃ C ∈ 𝒞B, C = {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} ∧
          ∀ C ∈ 𝒞B, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A := by
      intro B hB
      obtain ⟨τB, hB_cell⟩ := hℬ_cell B hB
      obtain ⟨r, g, hg_def_cont, hg_ord, hg_range⟩ := hℬ_spec B hB
      have hg_Ioo : ∀ (i : Fin r) (x : Fin n → ℝ), x ∈ B → g i x ∈ Set.Ioo (-1) 1 := by
        intro i x hxB
        have hmem : g i x ∈ {t : ℝ | Fin.snoc x t ∈ F₀} := by
          rw [hg_range x hxB]; exact ⟨i, rfl⟩
        simpa [U_Ioo] using hmem.1.1
      let f : Fin r → (Fin n → ℝ) → ℝ := fun i x ↦ unsquash (g i x)
      have hf_cell : ∀ i : Fin r, D.IsCellFunOn 0 τB B (f i) := fun i ↦ by
        rw [hB_cell.isCellFunOn_zero_iff]
        refine ⟨?_, continuousOn_unsquash.comp (hg_def_cont i).2 fun x hx ↦ hg_Ioo i x hx⟩
        have hmap : D.IsDefinableMap B (fun x ↦ ![g i x]) :=
          ⟨hB_cell.isDefinable, fun j ↦ by fin_cases j; exact (hg_def_cont i).1⟩
        exact (IsDefinableFun.unsquash_unary D).comp_map hmap fun x hx ↦ hg_Ioo i x hx
      have hf_ord : ∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ B, f i x < f j x := fun i j hij x hxB ↦
        strictMonoOn_unsquash (hg_Ioo i x hxB) (hg_Ioo j x hxB) (hg_ord hij x hxB)
      have hf_range : ∀ x ∈ B, {y : ℝ | Fin.snoc x y ∈ F} = Set.range (fun i ↦ f i x) := by
        intro x hxB
        have hxB₀ : x ∈ B₀ := hℬ_cov ▸ Set.mem_biUnion hB hxB
        ext y
        constructor
        · intro hyF
          have hsq_mem : squash y ∈ {t : ℝ | Fin.snoc x t ∈ F₀} := by
            refine ⟨⟨by simpa [U_Ioo] using squash_mem_Ioo y, ?_⟩, by simpa using hxB₀⟩
            simpa [Φ_unsq, unsquash_squash] using hyF
          rw [hg_range x hxB] at hsq_mem
          obtain ⟨i, hi⟩ := hsq_mem
          exact ⟨i, by simp [f, hi, unsquash_squash]⟩
        · rintro ⟨i, rfl⟩
          have hmem : g i x ∈ {t : ℝ | Fin.snoc x t ∈ F₀} := by
            rw [hg_range x hxB]; exact ⟨i, rfl⟩
          simpa [F₀, F_sq, Φ_unsq, f] using hmem.1.2
      obtain ⟨𝒞_raw, hraw_cell, hraw_disj, hraw_cov, hraw_spec⟩ :=
        hB_cell.exists_band_partition_over_cell f hf_cell hf_ord
      let S_of : Set (Fin (n + 1) → ℝ) → Set (Fin (n + 1) → ℝ) → Set (Fin n → ℝ) :=
        fun C A ↦ {x | ∃ y : ℝ, Fin.snoc x y ∈ C ∧ Fin.snoc x y ∈ A}
      let 𝒮 : Finset (Set (Fin n → ℝ)) :=
        insert B ((𝒞_raw.image fun C ↦ Fin.init '' C) ∪
          ((𝒞_raw ×ˢ 𝒜).image fun p ↦ S_of p.1 p.2))
      have h𝒮_def : ∀ S ∈ 𝒮, D.IsDefinable S := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact hB_cell.isDefinable
        · rcases Finset.mem_union.mp hS' with hS1 | hS2
          · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS1
            obtain ⟨_, hCcell⟩ := hraw_cell C hC
            refine hCcell.isDefinable.exists_snoc.of_eq (Set.ext fun x ↦ ?_)
            exact ⟨fun ⟨y, hy⟩ ↦ ⟨Fin.snoc x y, hy, by simp⟩,
              fun ⟨z, hz, hzx⟩ ↦ ⟨z (Fin.last n), by rwa [← hzx, Fin.snoc_init_self]⟩⟩
          · obtain ⟨⟨C, A⟩, hCA, rfl⟩ := Finset.mem_image.mp hS2
            obtain ⟨hC, hA⟩ := Finset.mem_product.mp hCA
            obtain ⟨_, hCcell⟩ := hraw_cell C hC
            exact (hCcell.isDefinable.inter (h𝒜 A hA)).exists_snoc
      obtain ⟨ℰ, hℰ, hℰ_compat⟩ := hI n le_rfl 𝒮 h𝒮_def
      let ℰB : Finset (Set (Fin n → ℝ)) := ℰ.filter fun B' ↦ B' ⊆ B
      have hℰB_cov : ⋃ B' ∈ ℰB, B' = B := by
        ext x
        simp only [Set.mem_iUnion, exists_prop, ℰB, Finset.mem_filter]
        constructor
        · rintro ⟨B', ⟨_, hB'B⟩, hx⟩; exact hB'B hx
        · intro hxB
          have hx_u : x ∈ ⋃ B' ∈ ℰ, B' := hℰ.2.2 ▸ Set.mem_univ x
          obtain ⟨B', hB'ℰ, hxB'⟩ := Set.mem_iUnion₂.mp hx_u
          rcases hℰ_compat B' hB'ℰ B (Finset.mem_insert_self B _) with hsub | hdisj
          · exact ⟨B', ⟨hB'ℰ, hsub⟩, hxB'⟩
          · exact False.elim (Set.disjoint_left.mp hdisj hxB' hxB)
      let piece : Set (Fin (n + 1) → ℝ) → Set (Fin n → ℝ) → Set (Fin (n + 1) → ℝ) :=
        fun C B' ↦ C ∩ {z | Fin.init z ∈ B'}
      let pairs : Finset (Set (Fin (n + 1) → ℝ) × Set (Fin n → ℝ)) :=
        (𝒞_raw ×ˢ ℰB).filter fun p ↦ p.2 ⊆ Fin.init '' p.1
      let 𝒞B : Finset (Set (Fin (n + 1) → ℝ)) := pairs.image fun p ↦ piece p.1 p.2
      refine ⟨𝒞B, ?_, ?_, ?_, ?_⟩
      · intro P hP
        obtain ⟨⟨C, B'⟩, hp, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨hCB', hsub_img⟩ := Finset.mem_filter.mp hp
        obtain ⟨hC, hB'⟩ := Finset.mem_product.mp hCB'
        obtain ⟨σC, hCcell⟩ := hraw_cell C hC
        obtain ⟨τ', hB'cell⟩ := hℰ.1 B' (Finset.mem_filter.mp hB').1
        exact hCcell.restrict_init hB'cell hsub_img
      · intro P₁ hP₁ P₂ hP₂ hne
        obtain ⟨⟨C₁, B₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨⟨C₂, B₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hP₂
        obtain ⟨hC₁, hB₁⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
        obtain ⟨hC₂, hB₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
        refine Set.disjoint_left.mpr fun z ⟨hzC₁, hzB₁⟩ ⟨hzC₂, hzB₂⟩ ↦ ?_
        have hCeq : C₁ = C₂ := by
          by_contra hCne
          exact Set.disjoint_left.mp (hraw_disj hC₁ hC₂ hCne) hzC₁ hzC₂
        have hBeq : B₁ = B₂ := by
          by_contra hBne
          exact Set.disjoint_left.mp
            (hℰ.2.1 (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hBne) hzB₁ hzB₂
        exact hne (by rw [hCeq, hBeq])
      · ext z
        simp only [𝒞B, pairs, piece, Set.mem_iUnion, exists_prop, Finset.mem_image,
          Finset.mem_filter, Finset.mem_product, mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨⟨C, B'⟩, ⟨⟨_, hB'⟩, _⟩, rfl⟩, _, hzB'⟩
          exact (Finset.mem_filter.mp hB').2 hzB'
        · intro hzB
          have hz_cov : z ∈ ⋃ C ∈ 𝒞_raw, C := hraw_cov.symm ▸ hzB
          obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz_cov
          have hx_cov : Fin.init z ∈ ⋃ B' ∈ ℰB, B' := hℰB_cov.symm ▸ hzB
          obtain ⟨B', hB', hzB'⟩ := Set.mem_iUnion₂.mp hx_cov
          have hB'ℰ : B' ∈ ℰ := (Finset.mem_filter.mp hB').1
          have himg_mem : Fin.init '' C ∈ 𝒮 :=
            Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨C, hC, rfl⟩))
          have hsub_img : B' ⊆ Fin.init '' C := by
            rcases hℰ_compat B' hB'ℰ (Fin.init '' C) himg_mem with hsub | hdisj
            · exact hsub
            · exact False.elim (Set.disjoint_left.mp hdisj hzB' ⟨z, hzC, rfl⟩)
          exact ⟨piece C B', ⟨(C, B'), ⟨⟨hC, hB'⟩, hsub_img⟩, rfl⟩, hzC, hzB'⟩
      · intro P hP A hA
        obtain ⟨⟨C, B'⟩, hp, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨hC, hB'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hB'ℰ : B' ∈ ℰ := (Finset.mem_filter.mp hB').1
        have hB'B : B' ⊆ B := (Finset.mem_filter.mp hB').2
        have hSmem : S_of C A ∈ 𝒮 :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(C, A), Finset.mem_product.mpr ⟨hC, hA⟩, rfl⟩))
        rcases hℰ_compat B' hB'ℰ (S_of C A) hSmem with hsubS | hdisjS
        · refine Or.inl fun z ⟨hzC, hzB'⟩ ↦ ?_
          obtain ⟨y₀, hy₀C, hy₀A⟩ := hsubS hzB'
          rcases hraw_spec C hC with ⟨i, rfl⟩ | hband
          · have hzeq : z (Fin.last n) = f i (Fin.init z) := hzC.2
            have hy₀eq : y₀ = f i (Fin.init z) := by simpa using hy₀C.2
            have hz_eq : z = Fin.snoc (Fin.init z) y₀ := by
              rw [hy₀eq, ← hzeq, Fin.snoc_init_self]
            rwa [hz_eq]
          · obtain ⟨hprec, hmiss⟩ := hband (Fin.init z) (hB'B hzB')
            have hdisj_fr : Disjoint {y : ℝ | Fin.snoc (Fin.init z) y ∈ C}
                (frontier {y : ℝ | Fin.snoc (Fin.init z) y ∈ A}) := by
              refine Set.disjoint_left.mpr fun y hyC hyfr ↦ ?_
              have hyF : y ∈ {y : ℝ | Fin.snoc (Fin.init z) y ∈ F} := by
                simp only [F, mem_ofPred_eq, Set.mem_iUnion, exists_prop, Fin.init_snoc,
                  Fin.snoc_last]
                exact ⟨A, hA, hyfr⟩
              rw [hf_range (Fin.init z) (hB'B hzB')] at hyF
              obtain ⟨i, rfl⟩ := hyF
              exact hmiss i hyC
            rcases isPreconnected_subset_or_disjoint_of_disjoint_frontier hprec hdisj_fr with
                hsub_fib | hdisj_fib
            · have hz_mem : z (Fin.last n) ∈ {y : ℝ | Fin.snoc (Fin.init z) y ∈ C} := by
                change Fin.snoc (Fin.init z) (z (Fin.last n)) ∈ C
                rwa [Fin.snoc_init_self]
              have hz_in := hsub_fib hz_mem
              change Fin.snoc (Fin.init z) (z (Fin.last n)) ∈ A at hz_in
              rwa [Fin.snoc_init_self] at hz_in
            · exact False.elim (Set.disjoint_left.mp hdisj_fib hy₀C hy₀A)
        · refine Or.inr (Set.disjoint_left.mpr fun z ⟨hzC, hzB'⟩ hzA ↦ ?_)
          exact Set.disjoint_left.mp hdisjS hzB'
            ⟨z (Fin.last n), by rwa [Fin.snoc_init_self], by rwa [Fin.snoc_init_self]⟩
    choose 𝒞B h𝒞B_cell h𝒞B_disj h𝒞B_cov h𝒞B_compat using fun B : ℬ ↦ hover_B B.1 B.2
    let 𝒞₀ : Finset (Set (Fin (n + 1) → ℝ)) := ℬ.attach.biUnion 𝒞B
    refine ⟨𝒞₀, ?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨B, _, hCB⟩ := Finset.mem_biUnion.mp hC
      exact h𝒞B_cell B C hCB
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨B₁, _, hC₁B⟩ := Finset.mem_biUnion.mp hC₁
      obtain ⟨B₂, _, hC₂B⟩ := Finset.mem_biUnion.mp hC₂
      by_cases hB : B₁ = B₂
      · subst hB; exact h𝒞B_disj B₁ hC₁B hC₂B hne
      · have hsub1 : C₁ ⊆ {z | Fin.init z ∈ B₁.1} :=
          h𝒞B_cov B₁ ▸ Set.subset_biUnion_of_mem (u := fun C ↦ C) hC₁B
        have hsub2 : C₂ ⊆ {z | Fin.init z ∈ B₂.1} :=
          h𝒞B_cov B₂ ▸ Set.subset_biUnion_of_mem (u := fun C ↦ C) hC₂B
        refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        have hBne : B₁.1 ≠ B₂.1 := fun h ↦ hB (Subtype.ext h)
        exact Set.disjoint_left.mp (hℬ_disj B₁.2 B₂.2 hBne) (hsub1 hz1) (hsub2 hz2)
    · ext z
      simp only [𝒞₀, Set.mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and,
        mem_ofPred_eq]
      constructor
      · rintro ⟨C, ⟨B, hCB⟩, hzC⟩
        have hzB : Fin.init z ∈ B.1 := by
          have hmem : z ∈ {w : Fin (n + 1) → ℝ | Fin.init w ∈ B.1} :=
            h𝒞B_cov B ▸ Set.mem_biUnion hCB hzC
          exact hmem
        exact hℬ_cov ▸ Set.mem_biUnion B.2 hzB
      · intro hzB₀
        rw [← hℬ_cov] at hzB₀
        obtain ⟨B, hB, hzB⟩ := Set.mem_iUnion₂.mp hzB₀
        have hzC_cov : z ∈ ⋃ C ∈ 𝒞B ⟨B, hB⟩, C := h𝒞B_cov ⟨B, hB⟩ ▸ hzB
        obtain ⟨C, hCB, hzC⟩ := Set.mem_iUnion₂.mp hzC_cov
        exact ⟨C, ⟨⟨B, hB⟩, hCB⟩, hzC⟩
    · intro C hC A hA
      obtain ⟨B, _, hCB⟩ := Finset.mem_biUnion.mp hC
      exact h𝒞B_compat B C hCB A hA
  choose 𝒞₀ h𝒞₀_cell h𝒞₀_disj h𝒞₀_cov h𝒞₀_compat using fun B₀ : 𝒟₀ ↦ hbase_step B₀.1 B₀.2
  let 𝒟 : Finset (Set (Fin (n + 1) → ℝ)) := 𝒟₀.attach.biUnion 𝒞₀
  refine ⟨𝒟, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro C hC
    obtain ⟨B₀, _, hCB₀⟩ := Finset.mem_biUnion.mp hC
    exact h𝒞₀_cell B₀ C hCB₀
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨B₁, _, hC₁B⟩ := Finset.mem_biUnion.mp hC₁
    obtain ⟨B₂, _, hC₂B⟩ := Finset.mem_biUnion.mp hC₂
    by_cases hB : B₁ = B₂
    · subst hB; exact h𝒞₀_disj B₁ hC₁B hC₂B hne
    · have hsub1 : C₁ ⊆ {z | Fin.init z ∈ B₁.1} :=
        h𝒞₀_cov B₁ ▸ Set.subset_biUnion_of_mem (u := fun C ↦ C) hC₁B
      have hsub2 : C₂ ⊆ {z | Fin.init z ∈ B₂.1} :=
        h𝒞₀_cov B₂ ▸ Set.subset_biUnion_of_mem (u := fun C ↦ C) hC₂B
      refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      have hBne : B₁.1 ≠ B₂.1 := fun h ↦ hB (Subtype.ext h)
      exact Set.disjoint_left.mp (h𝒟₀.2.1 B₁.2 B₂.2 hBne) (hsub1 hz1) (hsub2 hz2)
  · ext z
    simp only [𝒟, Set.mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and,
      mem_univ, iff_true]
    have hx_cov : Fin.init z ∈ ⋃ B₀ ∈ 𝒟₀, B₀ := h𝒟₀.2.2 ▸ Set.mem_univ (Fin.init z)
    obtain ⟨B₀, hB₀, hzB₀⟩ := Set.mem_iUnion₂.mp hx_cov
    have hzC_cov : z ∈ ⋃ C ∈ 𝒞₀ ⟨B₀, hB₀⟩, C := h𝒞₀_cov ⟨B₀, hB₀⟩ ▸ hzB₀
    obtain ⟨C, hCB₀, hzC⟩ := Set.mem_iUnion₂.mp hzC_cov
    exact ⟨C, ⟨⟨B₀, hB₀⟩, hCB₀⟩, hzC⟩
  · intro C hC A hA
    obtain ⟨B₀, _, hCB₀⟩ := Finset.mem_biUnion.mp hC
    exact h𝒞₀_compat B₀ C hCB₀ A hA

/-! ### Inductive Step `(I_{n+1}) + (II'_n)` ⟹ `(II'_{n+1})` -/

private lemma continuousOn_box_of_sep_cont_mono {n : ℕ}
    {B : Set (Fin n → ℝ)} {a b : ℝ} (hBo : IsOpen B)
    {f : (Fin (n + 1) → ℝ) → ℝ}
    (hvert_cont : ∀ x ∈ B, ContinuousOn (fun t : ℝ ↦ f (Fin.snoc x t)) (Set.Ioo a b))
    (hvert_mono : ∀ x ∈ B, MonotoneOn (fun t : ℝ ↦ f (Fin.snoc x t)) (Set.Ioo a b))
    (hhoriz_cont : ∀ t ∈ Set.Ioo a b, ContinuousOn (fun x : Fin n → ℝ ↦ f (Fin.snoc x t)) B) :
    ContinuousOn f {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ a < z (Fin.last n) ∧ z (Fin.last n) < b}
    := by
  let W : Set (Fin (n + 1) → ℝ) := {z | Fin.init z ∈ B ∧ a < z (Fin.last n) ∧ z (Fin.last n) < b}
  intro z₀ hz₀
  have hWo : IsOpen W :=
    (hBo.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc)).inter
      ((isOpen_lt continuous_const (continuous_apply (Fin.last n))).inter
        (isOpen_lt (continuous_apply (Fin.last n)) continuous_const))
  refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  set x₀ : Fin n → ℝ := Fin.init z₀
  set t₀ : ℝ := z₀ (Fin.last n)
  have hx₀B : x₀ ∈ B := hz₀.1
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨hz₀.2.1, hz₀.2.2⟩
  have hf_z₀ : f z₀ = f (Fin.snoc x₀ t₀) := by rw [Fin.snoc_init_self]
  obtain ⟨η₀, hη₀, hvc⟩ := Metric.continuousWithinAt_iff.mp
    (hvert_cont x₀ hx₀B t₀ ht₀) (ε / 2) (by linarith)
  let η : ℝ := min (min (t₀ - a) (b - t₀)) η₀ / 2
  have hη_pos : 0 < η := by
    have h1 : 0 < min (t₀ - a) (b - t₀) := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
    exact div_pos (lt_min h1 hη₀) two_pos
  have hη_le1 : η < t₀ - a := by
    have h1 : min (min (t₀ - a) (b - t₀)) η₀ ≤ t₀ - a := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [η] at hη_pos ⊢; linarith
  have hη_le2 : η < b - t₀ := by
    have h1 : min (min (t₀ - a) (b - t₀)) η₀ ≤ b - t₀ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [η] at hη_pos ⊢; linarith
  have hη_lt0 : η < η₀ := by
    have h1 : min (min (t₀ - a) (b - t₀)) η₀ ≤ η₀ := min_le_right _ _
    dsimp only [η] at hη_pos ⊢; linarith
  let t₁ : ℝ := t₀ - η
  let t₂ : ℝ := t₀ + η
  have ht₁ : t₁ ∈ Set.Ioo a b := ⟨by linarith, by linarith [ht₀.2]⟩
  have ht₂ : t₂ ∈ Set.Ioo a b := ⟨by linarith [ht₀.1], by linarith⟩
  have hft₁ : |f (Fin.snoc x₀ t₁) - f (Fin.snoc x₀ t₀)| < ε / 2 := by
    simpa [Real.dist_eq, t₁, abs_of_pos hη_pos] using hvc ht₁ (by simp [t₁,
      abs_of_pos hη_pos, hη_lt0])
  have hft₂ : |f (Fin.snoc x₀ t₂) - f (Fin.snoc x₀ t₀)| < ε / 2 := by
    simpa [Real.dist_eq, t₂, abs_of_pos hη_pos] using hvc ht₂ (by simp [t₂,
      abs_of_pos hη_pos, hη_lt0])
  obtain ⟨δB, hδB, hballB⟩ := Metric.isOpen_iff.mp hBo x₀ hx₀B
  obtain ⟨δ₁, hδ₁, hhc₁⟩ := Metric.continuousWithinAt_iff.mp
    (hhoriz_cont t₁ ht₁ x₀ hx₀B) (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hhc₂⟩ := Metric.continuousWithinAt_iff.mp
    (hhoriz_cont t₂ ht₂ x₀ hx₀B) (ε / 2) (by linarith)
  let δ : ℝ := min (min δB (min δ₁ δ₂)) η
  have hδ_pos : 0 < δ := lt_min (lt_min hδB (lt_min hδ₁ hδ₂)) hη_pos
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  rw [dist_pi_lt_iff hδ_pos] at hz
  have hx_dist : dist (Fin.init z) x₀ < min δB (min δ₁ δ₂) := by
    rw [dist_pi_lt_iff (lt_min hδB (lt_min hδ₁ hδ₂))]
    intro i
    exact (hz i.castSucc).trans_le (min_le_left _ _)
  have hxB : Fin.init z ∈ B := hballB (hx_dist.trans_le (min_le_left _ _))
  have ht_dist : |z (Fin.last n) - t₀| < η := by
    simpa [Real.dist_eq] using (hz (Fin.last n)).trans_le (min_le_right _ _)
  have ht_Ioo : z (Fin.last n) ∈ Set.Ioo a b := by
    have habs := abs_lt.mp ht_dist
    exact ⟨by linarith, by linarith⟩
  have ht_ge : t₁ ≤ z (Fin.last n) := by linarith [(abs_lt.mp ht_dist).1]
  have ht_le : z (Fin.last n) ≤ t₂ := by linarith [(abs_lt.mp ht_dist).2]
  have hmono1 : f (Fin.snoc (Fin.init z) t₁) ≤ f z := by
    have := hvert_mono (Fin.init z) hxB ht₁ ht_Ioo ht_ge
    dsimp only at this
    rwa [Fin.snoc_init_self] at this
  have hmono2 : f z ≤ f (Fin.snoc (Fin.init z) t₂) := by
    have := hvert_mono (Fin.init z) hxB ht_Ioo ht₂ ht_le
    dsimp only at this
    rwa [Fin.snoc_init_self] at this
  have hh1 : |f (Fin.snoc (Fin.init z) t₁) - f (Fin.snoc x₀ t₁)| < ε / 2 := by
    simpa [Real.dist_eq] using
      hhc₁ hxB (hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hh2 : |f (Fin.snoc (Fin.init z) t₂) - f (Fin.snoc x₀ t₂)| < ε / 2 := by
    simpa [Real.dist_eq] using
      hhc₂ hxB (hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq, hf_z₀, abs_lt]
  have h1 := (abs_lt.mp hft₁).1
  have h2 := (abs_lt.mp hft₂).2
  have h3 := (abs_lt.mp hh1).1
  have h4 := (abs_lt.mp hh2).2
  exact ⟨by linarith, by linarith⟩

private lemma genericCont_succ {D : OMinimalStructure} {n : ℕ}
    (hI : CellDecompProp D (n + 1)) (hII' : GenericContProp D n) :
    GenericContProp D (n + 1) := by
  classical
  intro U f hUo hUne hf
  -- Step 1: Split `U` by existence & sign of the last partial derivative.
  let S_diff : Set (Fin (n + 1) → ℝ) :=
    {z | z ∈ U ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update z (Fin.last n) t))
      (z (Fin.last n))}
  have hS_diff : D.IsDefinable S_diff := IsDefinable.differentiableAt_partial hUo hf (Fin.last n)
  have hpd : D.IsDefinableFun S_diff (partialDeriv (Fin.last n) f) :=
    IsDefinableFun.partialDeriv hUo hf (Fin.last n)
  let S_pos : Set (Fin (n + 1) → ℝ) := {z | z ∈ S_diff ∧ 0 ≤ partialDeriv (Fin.last n) f z}
  let S_neg : Set (Fin (n + 1) → ℝ) := {z | z ∈ S_diff ∧ partialDeriv (Fin.last n) f z ≤ 0}
  have hS_pos : D.IsDefinable S_pos := IsDefinable.le_fun (IsDefinableFun.const hS_diff 0) hpd
  have hS_neg : D.IsDefinable S_neg := IsDefinable.le_fun hpd (IsDefinableFun.const hS_diff 0)
  obtain ⟨𝒟₁, h𝒟₁, hcompat₁⟩ := hI {U, S_diff, S_pos, S_neg} fun A hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hf.definable_domain
    · rcases Finset.mem_insert.mp hA with rfl | hA
      · exact hS_diff
      · rcases Finset.mem_insert.mp hA with rfl | hA
        · exact hS_pos
        · rw [Finset.mem_singleton.mp hA]; exact hS_neg
  obtain ⟨W₀, hW₀𝒟, τ₀, hW₀_cell, hW₀_dim, hW₀U⟩ := h𝒟₁.exists_open_cell_subset_of_isOpen hUo hUne
    fun C hC ↦ hcompat₁ C hC U (Finset.mem_insert_self _ _)
  have hW₀o : IsOpen W₀ := hW₀_cell.isOpen_of_dim_eq hW₀_dim
  -- `W₀ ⊆ S_diff` because a 1D definable function is differentiable off a finite set.
  have hW₀_diff : W₀ ⊆ S_diff := by
    rcases hcompat₁ W₀ hW₀𝒟 S_diff (by simp) with hsub | hdisj
    · exact hsub
    · exfalso
      obtain ⟨z₀, hz₀⟩ := hW₀_cell.nonempty
      obtain ⟨a, b, hab, hz₀box, hboxW₀, _⟩ := exists_box_subset_of_isOpen (D := D) hW₀o hz₀
      let I : Set (Fin 1 → ℝ) := {v | a (Fin.last n) < v 0 ∧ v 0 < b (Fin.last n)}
      have hIo : IsOpen I :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const)
      have hI_def : D.IsDefinable I :=
        (IsDefinable.const_lt_coord D (a (Fin.last n)) (0 : Fin 1)).inter
          (IsDefinable.coord_lt_const D (0 : Fin 1) (b (Fin.last n)))
      let g : ℝ → ℝ := fun t ↦ f (Fin.snoc (Fin.init z₀) t)
      have hg_def : D.IsDefinableFun I (fun v : Fin 1 → ℝ ↦ g (v 0)) := by
        have hmap : D.IsDefinableMap I (fun v : Fin 1 → ℝ ↦ Fin.snoc (Fin.init z₀) (v 0)) := by
          refine ⟨hI_def, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
          · exact (IsDefinableFun.proj hI_def 0).congr fun v _ ↦
              (Fin.snoc_last (α := fun _ ↦ ℝ) (v 0) (Fin.init z₀)).symm
          · exact (IsDefinableFun.const hI_def (Fin.init z₀ i)).congr fun v _ ↦
              (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (v 0) (Fin.init z₀) i).symm
        refine hf.comp_map hmap fun v hv ↦ hW₀U (hboxW₀ fun k _ ↦ ?_)
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simpa [I] using hv
        · simpa [Fin.init] using hz₀box i.castSucc (Set.mem_univ _)
      have hfin_nd : {t : ℝ | ![t] ∈ I ∧ ¬ DifferentiableAt ℝ g t}.Finite :=
        finite_not_differentiableAt_of_isDefinableFun hIo hg_def
      have hinf_Ioo : (Set.Ioo (a (Fin.last n)) (b (Fin.last n))).Infinite :=
        Set.Ioo_infinite (hab (Fin.last n))
      obtain ⟨t, htIoo, ht_diff⟩ := (hinf_Ioo.sdiff hfin_nd).nonempty
      have ht_d : DifferentiableAt ℝ g t := by
        by_contra hnd
        exact ht_diff ⟨htIoo, hnd⟩
      have hsnoc_W₀ : Fin.snoc (Fin.init z₀) t ∈ W₀ := by
        refine hboxW₀ fun k _ ↦ ?_
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simpa using htIoo
        · simpa [Fin.init] using hz₀box i.castSucc (Set.mem_univ _)
      have hsnoc_diff : Fin.snoc (Fin.init z₀) t ∈ S_diff := by
        refine ⟨hW₀U hsnoc_W₀, ?_⟩
        have hEq : (fun s : ℝ ↦ f (Function.update (Fin.snoc (Fin.init z₀) t) (Fin.last n) s)) =
            g := by
          ext s; rw [update_last_eq_snoc_init, Fin.init_snoc]
        rw [hEq, Fin.snoc_last]
        exact ht_d
      exact Set.disjoint_left.mp hdisj hsnoc_W₀ hsnoc_diff
  -- `W₀ ⊆ S_pos ∨ W₀ ⊆ S_neg`.
  have hW₀_sign : W₀ ⊆ S_pos ∨ W₀ ⊆ S_neg := by
    rcases hcompat₁ W₀ hW₀𝒟 S_pos (by simp) with hsub | hdisj
    · exact Or.inl hsub
    · rcases hcompat₁ W₀ hW₀𝒟 S_neg (by simp) with hsub' | hdisj'
      · exact Or.inr hsub'
      · exfalso
        obtain ⟨z₀, hz₀⟩ := hW₀_cell.nonempty
        rcases le_total 0 (partialDeriv (Fin.last n) f z₀) with hge | hle
        · exact Set.disjoint_left.mp hdisj hz₀ ⟨hW₀_diff hz₀, hge⟩
        · exact Set.disjoint_left.mp hdisj' hz₀ ⟨hW₀_diff hz₀, hle⟩
  -- Step 2: Take a box `Box = B × (a, b) ⊆ W₀`, define horizontal discontinuity locus `E`.
  obtain ⟨z₀, hz₀⟩ := hW₀_cell.nonempty
  obtain ⟨a₀, b₀, hab₀, hz₀box, hboxW₀, hbox_def⟩ := exists_box_subset_of_isOpen (D := D) hW₀o hz₀
  let Box : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun k ↦ Set.Ioo (a₀ k) (b₀ k)
  have hBoxo : IsOpen Box := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  let B₀ : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a₀ i.castSucc) (b₀ i.castSucc)
  have hB₀o : IsOpen B₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hBox_eq : Box = {z : Fin (n + 1) → ℝ | Fin.init z ∈ B₀ ∧
      a₀ (Fin.last n) < z (Fin.last n) ∧ z (Fin.last n) < b₀ (Fin.last n)} := by
    ext z
    simp only [Box, B₀, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, mem_ofPred_eq]
    constructor
    · intro hz; exact ⟨fun i ↦ hz i.castSucc, (hz (Fin.last n)).1, (hz (Fin.last n)).2⟩
    · rintro ⟨hx, h1, h2⟩ k
      exact Fin.lastCases ⟨h1, h2⟩ (fun i ↦ hx i) k
  -- Definability of `E := {z ∈ Box | ¬ ContinuousAt (fun x ↦ f (Fin.snoc x (z_n))) (init z)}`.
  let swapLast : Fin (1 + n) → Fin (n + 1) := Fin.addCases (fun _ ↦ Fin.last n) Fin.castSucc
  let unswapLast : Fin (n + 1) → Fin (1 + n) :=
    Fin.lastCases (Fin.castAdd n (0 : Fin 1)) (fun i ↦ Fin.natAdd 1 i)
  have h_unswap_swap : ∀ z : Fin (n + 1) → ℝ, (z ∘ swapLast) ∘ unswapLast = z := fun z ↦ by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
      simp [swapLast, unswapLast, Fin.addCases_left, Fin.addCases_right]
  have h_unswap_append : ∀ (t : ℝ) (x : Fin n → ℝ),
      (Fin.append ![t] x) ∘ unswapLast = Fin.snoc x t := fun t x ↦ by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [unswapLast, Fin.append_left]
    · simp [unswapLast, Fin.append_right]
  have h_splitL_swap : ∀ z : Fin (n + 1) → ℝ,
      splitLeft (p := 1) (n := n) (z ∘ swapLast) = ![z (Fin.last n)] := fun z ↦ by
    ext i; fin_cases i
    change z (swapLast (Fin.castAdd n 0)) = z (Fin.last n)
    simp [swapLast, Fin.addCases_left]
  have h_splitR_swap : ∀ z : Fin (n + 1) → ℝ,
      splitRight (p := 1) (n := n) (z ∘ swapLast) = Fin.init z := fun z ↦ by
    ext i
    change z (swapLast (Fin.natAdd 1 i)) = z i.castSucc
    simp [swapLast, Fin.addCases_right]
  let BoxS : Set (Fin (1 + n) → ℝ) := {w | w ∘ unswapLast ∈ Box}
  have hBoxS_def : D.IsDefinable BoxS := hbox_def.preimage_coord unswapLast
  have hfS_def : D.IsDefinableFun BoxS (fun w ↦ f (w ∘ unswapLast)) := by
    have hmap : D.IsDefinableMap BoxS (fun w ↦ w ∘ unswapLast) :=
      ⟨hBoxS_def, fun k ↦ IsDefinableFun.proj hBoxS_def (unswapLast k)⟩
    exact hf.comp_map hmap fun _ hw ↦ hW₀U (hboxW₀ hw)
  let H_good : Set (Fin (n + 1) → ℝ) :=
    {z | z ∈ Box ∧ ContinuousAt (fun x : Fin n → ℝ ↦ f (Fin.snoc x (z (Fin.last n)))) (Fin.init z)}
  have hH_good_def : D.IsDefinable H_good := by
    have hcf := (IsDefinable.continuousWithinAt_fiber (p := 1) (n := n) hfS_def).preimage_coord
      swapLast
    refine hcf.of_eq (Set.ext fun z ↦ ?_)
    change (z ∘ swapLast ∈ BoxS ∧
      ContinuousWithinAt
        (fun y : Fin n → ℝ ↦ f ((Fin.append (splitLeft (z ∘ swapLast)) y) ∘ unswapLast))
        {y : Fin n → ℝ | Fin.append (splitLeft (z ∘ swapLast)) y ∈ BoxS}
        (splitRight (z ∘ swapLast))) ↔ _
    rw [h_splitL_swap z, h_splitR_swap z]
    have hBoxS_mem : (z ∘ swapLast ∈ BoxS) ↔ z ∈ Box := by
      change (z ∘ swapLast) ∘ unswapLast ∈ Box ↔ z ∈ Box
      rw [h_unswap_swap]
    have hfun_eq : (fun y : Fin n → ℝ ↦ f (Fin.append ![z (Fin.last n)] y ∘ unswapLast)) =
        (fun x : Fin n → ℝ ↦ f (Fin.snoc x (z (Fin.last n)))) := by
      ext y; rw [h_unswap_append]
    rw [hBoxS_mem, hfun_eq]
    refine and_congr_right fun hzBox ↦ ?_
    have hzBox' := hBox_eq ▸ hzBox
    have hfib_eq : {y : Fin n → ℝ | Fin.append ![z (Fin.last n)] y ∈ BoxS} = B₀ := by
      ext y
      change Fin.append ![z (Fin.last n)] y ∘ unswapLast ∈ Box ↔ y ∈ B₀
      rw [h_unswap_append, hBox_eq]
      simp [hzBox'.2.1, hzBox'.2.2]
    rw [hfib_eq]
    exact ⟨fun h ↦ h.continuousAt (hB₀o.mem_nhds hzBox'.1), fun h ↦ h.continuousWithinAt⟩
  let E : Set (Fin (n + 1) → ℝ) := Box \ H_good
  have hE_def : D.IsDefinable E := hbox_def.sdiff hH_good_def
  obtain ⟨W₁, hW₁o, hW₁ne, _, hW₁Box, hW₁case⟩ :=
    open_split_of_cellDecomp hI hBoxo ⟨z₀, hz₀box⟩ hbox_def hE_def
  have hW₁_good : Disjoint W₁ E := by
    rcases hW₁case with hsubE | hdisjE
    · exfalso
      obtain ⟨z₁, hz₁⟩ := hW₁ne
      obtain ⟨a₁, b₁, hab₁, hz₁box, hboxW₁, _⟩ := exists_box_subset_of_isOpen (D := D) hW₁o hz₁
      let B₁ : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a₁ i.castSucc) (b₁ i.castSucc)
      have hB₁o : IsOpen B₁ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      have hB₁_def : D.IsDefinable B₁ :=
        (IsSmoothCell.isSmoothCell_box D 0 fun i ↦ hab₁ i.castSucc).isDefinable
      have hB₁ne : B₁.Nonempty := ⟨Fin.init z₁, fun i _ ↦ hz₁box i.castSucc (Set.mem_univ _)⟩
      let t₀ : ℝ := (a₁ (Fin.last n) + b₁ (Fin.last n)) / 2
      have ht₀ : t₀ ∈ Set.Ioo (a₁ (Fin.last n)) (b₁ (Fin.last n)) :=
        ⟨by dsimp only [t₀]; linarith [hab₁ (Fin.last n)],
          by dsimp only [t₀]; linarith [hab₁ (Fin.last n)]⟩
      have hft₀_def : D.IsDefinableFun B₁ (fun x : Fin n → ℝ ↦ f (Fin.snoc x t₀)) := by
        have hmap : D.IsDefinableMap B₁ (fun x : Fin n → ℝ ↦ Fin.snoc x t₀) := by
          refine ⟨hB₁_def, fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k⟩
          · exact (IsDefinableFun.const hB₁_def t₀).congr fun x _ ↦
              (Fin.snoc_last (α := fun _ ↦ ℝ) t₀ x).symm
          · exact (IsDefinableFun.proj hB₁_def i).congr fun x _ ↦
              (Fin.snoc_castSucc (α := fun _ ↦ ℝ) t₀ x i).symm
        refine hf.comp_map hmap fun x hx ↦ hW₀U (hboxW₀ (hW₁Box (hboxW₁ fun k _ ↦ ?_)))
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simpa using ht₀
        · simpa using hx i (Set.mem_univ _)
      obtain ⟨B₂, hB₂o, ⟨x₂, hx₂⟩, _, hB₂B₁, hB₂cont⟩ := hII' hB₁o hB₁ne hft₀_def
      have hz₂W₁ : Fin.snoc x₂ t₀ ∈ W₁ := by
        refine hboxW₁ fun k _ ↦ ?_
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simpa using ht₀
        · simpa using hB₂B₁ hx₂ i (Set.mem_univ _)
      have hz₂_good : Fin.snoc x₂ t₀ ∈ H_good := by
        refine ⟨hW₁Box hz₂W₁, ?_⟩
        simp only [Fin.snoc_last, Fin.init_snoc]
        exact (hB₂cont x₂ hx₂).continuousAt (hB₂o.mem_nhds hx₂)
      exact (hsubE hz₂W₁).2 hz₂_good
    · exact hdisjE
  -- Step 3: Pick an open box `W = B' × (a', b') ⊆ W₁`, apply monotonicity sandwich.
  obtain ⟨z₂, hz₂⟩ := hW₁ne
  obtain ⟨a', b', hab', hz₂box, hboxW₁, hW_def⟩ := exists_box_subset_of_isOpen (D := D) hW₁o hz₂
  let W : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun k ↦ Set.Ioo (a' k) (b' k)
  let B' : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a' i.castSucc) (b' i.castSucc)
  have hWo : IsOpen W := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hB'o : IsOpen B' := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hW_eq : W = {z : Fin (n + 1) → ℝ | Fin.init z ∈ B' ∧
      a' (Fin.last n) < z (Fin.last n) ∧ z (Fin.last n) < b' (Fin.last n)} := by
    ext z
    simp only [W, B', Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, mem_ofPred_eq]
    constructor
    · intro hz; exact ⟨fun i ↦ hz i.castSucc, (hz (Fin.last n)).1, (hz (Fin.last n)).2⟩
    · rintro ⟨hx, h1, h2⟩ k
      exact Fin.lastCases ⟨h1, h2⟩ (fun i ↦ hx i) k
  have hW_in_W₀ : W ⊆ W₀ := (hboxW₁.trans hW₁Box).trans hboxW₀
  have hW_vert_diff : ∀ x ∈ B', ∀ t ∈ Set.Ioo (a' (Fin.last n)) (b' (Fin.last n)),
      DifferentiableAt ℝ (fun s : ℝ ↦ f (Fin.snoc x s)) t := by
    intro x hx t ht
    have hzW : Fin.snoc x t ∈ W := by rw [hW_eq]; exact ⟨by simpa using hx, by simp [ht.1],
      by simp [ht.2]⟩
    have hd := (hW₀_diff (hW_in_W₀ hzW)).2
    have hEq : (fun s : ℝ ↦ f (Function.update (Fin.snoc x t) (Fin.last n) s)) =
        (fun s : ℝ ↦ f (Fin.snoc x s)) := by
      ext s; rw [update_last_eq_snoc_init, Fin.init_snoc]
    rwa [hEq, Fin.snoc_last] at hd
  have hW_horiz_cont : ∀ t ∈ Set.Ioo (a' (Fin.last n)) (b' (Fin.last n)),
      ContinuousOn (fun x : Fin n → ℝ ↦ f (Fin.snoc x t)) B' := by
    intro t ht x hx
    have hzW : Fin.snoc x t ∈ W := by rw [hW_eq]; exact ⟨by simpa using hx, by simp [ht.1],
      by simp [ht.2]⟩
    have hnotE : Fin.snoc x t ∉ E := Set.disjoint_left.mp hW₁_good (hboxW₁ hzW)
    have hzBox : Fin.snoc x t ∈ Box := hW₁Box (hboxW₁ hzW)
    have hgood : Fin.snoc x t ∈ H_good := by
      by_contra hng; exact hnotE ⟨hzBox, hng⟩
    have hca := hgood.2
    simp only [Fin.snoc_last, Fin.init_snoc] at hca
    exact hca.continuousWithinAt
  have hW_cont : ContinuousOn f W := by
    rw [hW_eq]
    rcases hW₀_sign with hpos | hneg
    · refine continuousOn_box_of_sep_cont_mono hB'o
        (fun x hx t ht ↦ (hW_vert_diff x hx t ht).continuousAt.continuousWithinAt)
        (fun x hx ↦ monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
          (fun t ht ↦ (hW_vert_diff x hx t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hW_vert_diff x hx t (interior_subset ht)).differentiableWithinAt)
          fun t ht ↦ ?_)
        hW_horiz_cont
      have ht' : t ∈ Set.Ioo (a' (Fin.last n)) (b' (Fin.last n)) := interior_subset ht
      have hzW : Fin.snoc x t ∈ W := by rw [hW_eq]; exact ⟨by simpa using hx, by simp [ht'.1],
        by simp [ht'.2]⟩
      have hge := (hpos (hW_in_W₀ hzW)).2
      have hEq : (fun s : ℝ ↦ f (Function.update (Fin.snoc x t) (Fin.last n) s)) =
          (fun s : ℝ ↦ f (Fin.snoc x s)) := by
        ext s; rw [update_last_eq_snoc_init, Fin.init_snoc]
      simpa only [partialDeriv, hEq, Fin.snoc_last] using hge
    · -- Antitone case: apply monotone sandwich to `-f` and negate back.
      have hneg_cont : ContinuousOn (fun z ↦ -f z)
          {z | Fin.init z ∈ B' ∧ a' (Fin.last n) < z (Fin.last n) ∧
            z (Fin.last n) < b' (Fin.last n)} := by
        refine continuousOn_box_of_sep_cont_mono hB'o
          (fun x hx t ht ↦ (hW_vert_diff x hx t ht).continuousAt.neg.continuousWithinAt)
          (fun x hx ↦ ?_)
          (fun t ht ↦ (hW_horiz_cont t ht).neg)
        have hanti : AntitoneOn (fun s : ℝ ↦ f (Fin.snoc x s))
            (Set.Ioo (a' (Fin.last n)) (b' (Fin.last n))) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
            (fun t ht ↦ (hW_vert_diff x hx t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦ (hW_vert_diff x hx t (interior_subset ht)).differentiableWithinAt)
            fun t ht ↦ ?_
          have ht' : t ∈ Set.Ioo (a' (Fin.last n)) (b' (Fin.last n)) := interior_subset ht
          have hzW : Fin.snoc x t ∈ W := by rw [hW_eq]; exact ⟨by simpa using hx, by simp [ht'.1],
            by simp [ht'.2]⟩
          have hle := (hneg (hW_in_W₀ hzW)).2
          have hEq : (fun s : ℝ ↦ f (Function.update (Fin.snoc x t) (Fin.last n) s)) =
              (fun s : ℝ ↦ f (Fin.snoc x s)) := by
            ext s; rw [update_last_eq_snoc_init, Fin.init_snoc]
          simpa only [partialDeriv, hEq, Fin.snoc_last] using hle
        exact fun t₁ ht₁ t₂ ht₂ hle ↦ neg_le_neg (hanti ht₁ ht₂ hle)
      exact hneg_cont.neg.congr fun z _ ↦ (neg_neg (f z)).symm
  exact ⟨W, hWo, ⟨z₂, hz₂box⟩, hW_def, hW_in_W₀.trans hW₀U, hW_cont⟩

/-! ### Simultaneous Induction and Main `C⁰` Cell Decomposition Theorems -/

private lemma cellDecomp_and_genericCont (D : OMinimalStructure) (n : ℕ) :
    CellDecompProp D n ∧ GenericContProp D n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun 𝒜 _ ↦ ⟨{Set.univ}, ⟨fun C hC ↦ ?_, by simp, by simp⟩, fun C hC A _ ↦ ?_⟩,
        fun {U f} hUo hUne hf ↦ ⟨U, hUo, hUne, hf.definable_domain, Subset.rfl, ?_⟩⟩
      · rw [Finset.mem_singleton.mp hC]; exact ⟨.nil, IsSmoothCell.nil⟩
      · rw [Finset.mem_singleton.mp hC]
        by_cases hne : A.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          exact Or.inl fun x _ ↦ (Subsingleton.elim x x₀).symm ▸ hx₀
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact Or.inr (by simp [hne])
      · have hconst : Continuous f :=
          continuous_const.congr fun x ↦ congrArg f (Subsingleton.elim Fin.elim0 x)
        exact hconst.continuousOn
    | succ m =>
      have hI_le : ∀ d ≤ m, CellDecompProp D d := fun d hd ↦
        (ih d (Nat.lt_succ_of_le hd)).1
      have hII'_le : ∀ d ≤ m, GenericContProp D d := fun d hd ↦
        (ih d (Nat.lt_succ_of_le hd)).2
      have hI_succ : CellDecompProp D (m + 1) := cellPartition_succ hI_le hII'_le
      have hII'_succ : GenericContProp D (m + 1) := genericCont_succ hI_succ (hII'_le m le_rfl)
      exact ⟨hI_succ, hII'_succ⟩

/-- **O-Minimal `C⁰` Cell Decomposition Theorem (Sets)**: every finite family `𝒜` of `D`-definable
subsets of `Fin n → ℝ` admits a finite `C⁰` cell partition of `Fin n → ℝ` compatible with every
`A ∈ 𝒜`. -/
theorem exists_cellPartition_zero {D : OMinimalStructure} {n : ℕ}
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition 0 𝒟 ∧
      ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A :=
  (cellDecomp_and_genericCont D n).1 𝒜 h𝒜

/-- **Generic Continuity**: every `D`-definable function on a nonempty open definable set
`U ⊆ Fin n → ℝ` is continuous on some nonempty open definable subset `W ⊆ U`. -/
theorem exists_continuousOn_open_subset {D : OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hf : D.IsDefinableFun U f) :
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ W.Nonempty ∧ D.IsDefinable W ∧ W ⊆ U ∧ ContinuousOn f W :=
  (cellDecomp_and_genericCont D n).2 hUo hUne hf

/-- Partition a single `C⁰` cell `C ⊆ U` into finitely many `C⁰` subcells on each of which a
`D`-definable function `f` is continuous. -/
theorem exists_cellPartition_continuous_on_cell {D : OMinimalStructure} {n : ℕ}
    {τ : CellType n} {C U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hC : D.IsSmoothCell 0 τ C) (hCU : C ⊆ U) (hf : D.IsDefinableFun U f) :
    ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
      (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell 0 σ B) ∧
      (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
      ⋃ B ∈ 𝒞, B = C ∧
      ∀ B ∈ 𝒞, ContinuousOn f B := by
  classical
  have hmain : ∀ d : ℕ, ∀ {τ : CellType n} {C : Set (Fin n → ℝ)},
      τ.dim = d → D.IsSmoothCell 0 τ C → C ⊆ U →
      ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
        (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell 0 σ B) ∧
        (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
        ⋃ B ∈ 𝒞, B = C ∧
        ∀ B ∈ 𝒞, ContinuousOn f B := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro τ C hdim hC hCU
      subst hdim
      let V : Set (Fin τ.dim → ℝ) := τ.openProj '' C
      obtain ⟨hVo, Ψ, hΨ_def, _, hΨ_in, hΨ_inv⟩ := hC.exists_param
      have hV_def : D.IsDefinable V := hΨ_def.1
      let g : (Fin τ.dim → ℝ) → ℝ := fun u ↦ f (Ψ u)
      have hg_def : D.IsDefinableFun V g := hf.comp_map hΨ_def fun u hu ↦ hCU (hΨ_in u hu).1
      let Good : Set (Fin τ.dim → ℝ) := {u | u ∈ V ∧ ContinuousAt g u}
      have hGood_def : D.IsDefinable Good := IsDefinable.continuousAt_of_isOpen hVo hg_def
      let E : Set (Fin τ.dim → ℝ) := V \ Good
      have hE_def : D.IsDefinable E := hV_def.sdiff hGood_def
      have hE_int : interior E = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro u₀ hu₀
        obtain ⟨a, b, hab, hu₀box, hboxE, hbox_def⟩ :=
          exists_box_subset_of_isOpen (D := D) isOpen_interior hu₀
        let Box : Set (Fin τ.dim → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
        have hBoxo : IsOpen Box := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
        have hBoxV : Box ⊆ V := fun u hu ↦ (interior_subset (hboxE hu)).1
        obtain ⟨W, hWo, ⟨u₁, hu₁⟩, _, hWBox, hgW⟩ :=
          exists_continuousOn_open_subset hBoxo ⟨u₀, hu₀box⟩ (hg_def.restrict hbox_def hBoxV)
        have hca : ContinuousAt g u₁ := (hgW u₁ hu₁).continuousAt (hWo.mem_nhds hu₁)
        exact (interior_subset (hboxE (hWBox hu₁))).2 ⟨hBoxV (hWBox hu₁), hca⟩
      obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_zero {V, E} fun S hS ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact hV_def
        · rw [Finset.mem_singleton.mp hS']; exact hE_def
      let 𝒟V : Finset (Set (Fin τ.dim → ℝ)) := 𝒟.filter fun W ↦ W ⊆ V
      have h𝒟V_cov : ⋃ W ∈ 𝒟V, W = V := by
        ext u
        simp only [Set.mem_iUnion, exists_prop, 𝒟V, Finset.mem_filter]
        constructor
        · rintro ⟨W, ⟨_, hWV⟩, huW⟩; exact hWV huW
        · intro huV
          have hu_u : u ∈ ⋃ W ∈ 𝒟, W := h𝒟.2.2 ▸ Set.mem_univ u
          obtain ⟨W, hW𝒟, huW⟩ := Set.mem_iUnion₂.mp hu_u
          rcases hcompat W hW𝒟 V (Finset.mem_insert_self V {E}) with hWV | hdisj
          · exact ⟨W, ⟨hW𝒟, hWV⟩, huW⟩
          · exact False.elim (Set.disjoint_left.mp hdisj huW huV)
      have hpiece : ∀ W ∈ 𝒟V,
          ∃ 𝒞W : Finset (Set (Fin n → ℝ)),
            (∀ B ∈ 𝒞W, ∃ σ : CellType n, D.IsSmoothCell 0 σ B) ∧
            (𝒞W : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
            ⋃ B ∈ 𝒞W, B = Ψ '' W ∧
            ∀ B ∈ 𝒞W, ContinuousOn f B := by
        intro W hW
        have hW𝒟 : W ∈ 𝒟 := (Finset.mem_filter.mp hW).1
        have hWV : W ⊆ V := (Finset.mem_filter.mp hW).2
        obtain ⟨σ, hWcell⟩ := h𝒟.1 W hW𝒟
        obtain ⟨τW, hCW_cell, hdimW⟩ := hC.image_param_cell hΨ_in hΨ_inv hWcell hWV
        have hCW_sub : Ψ '' W ⊆ U := by
          rintro _ ⟨u, huW, rfl⟩; exact hCU (hΨ_in u (hWV huW)).1
        rcases hcompat W hW𝒟 E (Finset.mem_insert_of_mem (Finset.mem_singleton_self E)) with
            hWE | hWdisj
        · have hlt : τW.dim < τ.dim := by
            rw [hdimW]
            refine lt_of_le_of_ne σ.dim_le fun heq ↦ ?_
            have hWopen : IsOpen W := hWcell.isOpen_of_dim_eq heq
            obtain ⟨u₀, hu₀⟩ := hWcell.nonempty
            have hint : u₀ ∈ interior E := (interior_maximal hWE hWopen) hu₀
            rw [hE_int] at hint
            exact hint
          exact ih τW.dim hlt rfl hCW_cell hCW_sub
        · refine ⟨{Ψ '' W}, fun B hB ↦ ?_, by simp, by simp, fun B hB ↦ ?_⟩
          · rw [Finset.mem_singleton.mp hB]; exact ⟨τW, hCW_cell⟩
          · rw [Finset.mem_singleton.mp hB]
            have hg_cont : ContinuousOn g W := fun u huW ↦ by
              have hnotE : u ∉ E := Set.disjoint_left.mp hWdisj huW
              have hgood : u ∈ Good := by by_contra hng; exact hnotE ⟨hWV huW, hng⟩
              exact hgood.2.continuousWithinAt
            have hmaps : Set.MapsTo τ.openProj (Ψ '' W) W := by
              rintro _ ⟨u, huW, rfl⟩; rw [(hΨ_in u (hWV huW)).2]; exact huW
            have hcomp : ContinuousOn (fun x ↦ g (τ.openProj x)) (Ψ '' W) :=
              hg_cont.comp τ.continuous_openProj.continuousOn hmaps
            refine hcomp.congr fun x hx ↦ ?_
            obtain ⟨u, huW, rfl⟩ := hx
            simp [g, (hΨ_in u (hWV huW)).2]
      choose 𝒞W h𝒞W_cell h𝒞W_disj h𝒞W_cov h𝒞W_cont using fun W : 𝒟V ↦ hpiece W.1 W.2
      let 𝒞 : Finset (Set (Fin n → ℝ)) := 𝒟V.attach.biUnion 𝒞W
      have hΨ_disj : ∀ W₁ W₂ : 𝒟V, W₁ ≠ W₂ → Disjoint (Ψ '' W₁.1) (Ψ '' W₂.1) := by
        intro W₁ W₂ hne
        refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        obtain ⟨u₁, hu₁, rfl⟩ := hz1
        obtain ⟨u₂, hu₂, hEq⟩ := hz2
        have hu_eq : u₁ = u₂ := by
          have h1 := (hΨ_in u₁ ((Finset.mem_filter.mp W₁.2).2 hu₁)).2
          have h2 := (hΨ_in u₂ ((Finset.mem_filter.mp W₂.2).2 hu₂)).2
          rw [← h1, ← h2, hEq]
        subst hu_eq
        exact Set.disjoint_left.mp
          (h𝒟.2.1 (Finset.mem_filter.mp W₁.2).1 (Finset.mem_filter.mp W₂.2).1
            fun h ↦ hne (Subtype.ext h)) hu₁ hu₂
      refine ⟨𝒞, ?_, ?_, ?_, ?_⟩
      · intro B hB; obtain ⟨W, _, hBW⟩ := Finset.mem_biUnion.mp hB; exact h𝒞W_cell W B hBW
      · intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨W₁, _, hB₁W⟩ := Finset.mem_biUnion.mp hB₁
        obtain ⟨W₂, _, hB₂W⟩ := Finset.mem_biUnion.mp hB₂
        by_cases hW : W₁ = W₂
        · subst hW; exact h𝒞W_disj W₁ hB₁W hB₂W hne
        · exact (hΨ_disj W₁ W₂ hW).mono
            (h𝒞W_cov W₁ ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hB₁W)
            (h𝒞W_cov W₂ ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hB₂W)
      · ext x
        simp only [𝒞, Set.mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨B, ⟨W, hBW⟩, hxB⟩
          have hxΨ : x ∈ Ψ '' W.1 := h𝒞W_cov W ▸ Set.mem_biUnion hBW hxB
          obtain ⟨u, huW, rfl⟩ := hxΨ
          exact (hΨ_in u ((Finset.mem_filter.mp W.2).2 huW)).1
        · intro hxC
          have huV : τ.openProj x ∈ V := ⟨x, hxC, rfl⟩
          rw [← h𝒟V_cov] at huV
          obtain ⟨W, hW, huW⟩ := Set.mem_iUnion₂.mp huV
          have hxΨ : x ∈ Ψ '' W := ⟨τ.openProj x, huW, hΨ_inv x hxC⟩
          rw [← h𝒞W_cov ⟨W, hW⟩] at hxΨ
          obtain ⟨B, hBW, hxB⟩ := Set.mem_iUnion₂.mp hxΨ
          exact ⟨B, ⟨⟨W, hW⟩, hBW⟩, hxB⟩
      · intro B hB; obtain ⟨W, _, hBW⟩ := Finset.mem_biUnion.mp hB; exact h𝒞W_cont W B hBW
  exact hmain τ.dim rfl hC hCU

/-- **O-Minimal `C⁰` Cell Decomposition Theorem (Finite Family of Sets and Functions)**:
given a finite family `𝒜` of `D`-definable sets and finitely many `D`-definable functions
`ℱ j` on definable domains `U j` in `Fin n → ℝ`, there exists a `C⁰` cell partition `𝒟` of
`Fin n → ℝ` compatible with every `A ∈ 𝒜` and every `U j` such that `ℱ j` is continuous on every
cell `C ∈ 𝒟` contained in `U j`. -/
theorem exists_cellPartition_continuous_fin {D : OMinimalStructure} {n m : ℕ}
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A)
    (U : Fin m → Set (Fin n → ℝ)) (ℱ : Fin m → (Fin n → ℝ) → ℝ)
    (hℱ : ∀ j : Fin m, D.IsDefinableFun (U j) (ℱ j)) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition 0 𝒟 ∧
      (∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A) ∧
      (∀ C ∈ 𝒟, ∀ j : Fin m, C ⊆ U j ∨ Disjoint C (U j)) ∧
      (∀ C ∈ 𝒟, ∀ j : Fin m, C ⊆ U j → ContinuousOn (ℱ j) C) := by
  classical
  induction m generalizing 𝒜 with
  | zero =>
    obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_zero 𝒜 h𝒜
    exact ⟨𝒟, h𝒟, hcompat, fun _ _ j ↦ Fin.elim0 j, fun _ _ j ↦ Fin.elim0 j⟩
  | succ m ih =>
    let 𝒜' : Finset (Set (Fin n → ℝ)) := insert (U (Fin.last m)) 𝒜
    have h𝒜' : ∀ A ∈ 𝒜', D.IsDefinable A := fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact (hℱ (Fin.last m)).definable_domain
      · exact h𝒜 A hA'
    obtain ⟨𝒟₀, h𝒟₀, hcompat₀, hU₀, hcont₀⟩ :=
      ih 𝒜' h𝒜' (fun j ↦ U j.castSucc) (fun j ↦ ℱ j.castSucc) (fun j ↦ hℱ j.castSucc)
    have hrefine : ∀ C ∈ 𝒟₀,
        ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
          (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell 0 σ B) ∧
          (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
          ⋃ B ∈ 𝒞, B = C ∧
          (∀ B ∈ 𝒞, C ⊆ U (Fin.last m) → ContinuousOn (ℱ (Fin.last m)) B) := by
      intro C hC
      by_cases hsub : C ⊆ U (Fin.last m)
      · obtain ⟨τ, hCcell⟩ := h𝒟₀.1 C hC
        obtain ⟨𝒞, h1, h2, h3, h4⟩ :=
          exists_cellPartition_continuous_on_cell hCcell hsub (hℱ (Fin.last m))
        exact ⟨𝒞, h1, h2, h3, fun B hB _ ↦ h4 B hB⟩
      · refine ⟨{C}, fun B hB ↦ ?_, by simp, by simp, fun _ _ h ↦ absurd h hsub⟩
        rw [Finset.mem_singleton.mp hB]; exact h𝒟₀.1 C hC
    choose 𝒞 h𝒞_cell h𝒞_disj h𝒞_cov h𝒞_cont using fun C : 𝒟₀ ↦ hrefine C.1 C.2
    let 𝒟 : Finset (Set (Fin n → ℝ)) := 𝒟₀.attach.biUnion 𝒞
    refine ⟨𝒟, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro B hB; obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB; exact h𝒞_cell C B hBC
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨C₁, _, hB₁C⟩ := Finset.mem_biUnion.mp hB₁
      obtain ⟨C₂, _, hB₂C⟩ := Finset.mem_biUnion.mp hB₂
      by_cases hC : C₁ = C₂
      · subst hC; exact h𝒞_disj C₁ hB₁C hB₂C hne
      · exact (h𝒟₀.2.1 C₁.2 C₂.2 fun h ↦ hC (Subtype.ext h)).mono
          (h𝒞_cov C₁ ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hB₁C)
          (h𝒞_cov C₂ ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hB₂C)
    · ext x
      simp only [𝒟, Set.mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and,
        mem_univ, iff_true]
      have hx : x ∈ ⋃ C ∈ 𝒟₀, C := h𝒟₀.2.2 ▸ Set.mem_univ x
      obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
      have hxC' : x ∈ ⋃ B ∈ 𝒞 ⟨C, hC⟩, B := (h𝒞_cov ⟨C, hC⟩).symm ▸ hxC
      obtain ⟨B, hBC, hxB⟩ := Set.mem_iUnion₂.mp hxC'
      exact ⟨B, ⟨⟨C, hC⟩, hBC⟩, hxB⟩
    · intro B hB A hA
      obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB
      have hsub : B ⊆ C.1 := h𝒞_cov C ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hBC
      rcases hcompat₀ C.1 C.2 A (Finset.mem_insert_of_mem hA) with hCA | hdisj
      · exact Or.inl (hsub.trans hCA)
      · exact Or.inr (hdisj.mono_left hsub)
    · intro B hB j
      obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB
      have hsub : B ⊆ C.1 := h𝒞_cov C ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hBC
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rcases hcompat₀ C.1 C.2 (U (Fin.last m)) (Finset.mem_insert_self _ _) with hCU | hdisj
        · exact Or.inl (hsub.trans hCU)
        · exact Or.inr (hdisj.mono_left hsub)
      · rcases hU₀ C.1 C.2 i with hCU | hdisj
        · exact Or.inl (hsub.trans hCU)
        · exact Or.inr (hdisj.mono_left hsub)
    · intro B hB j hBU
      obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB
      have hsub : B ⊆ C.1 := h𝒞_cov C ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hBC
      obtain ⟨_, hBcell⟩ := h𝒞_cell C B hBC
      obtain ⟨x₀, hx₀⟩ := hBcell.nonempty
      refine Fin.lastCases (fun hBU' ↦ ?_) (fun i hBU' ↦ ?_) j hBU
      · have hCU : C.1 ⊆ U (Fin.last m) := by
          rcases hcompat₀ C.1 C.2 (U (Fin.last m)) (Finset.mem_insert_self _ _) with h | hd
          · exact h
          · exact False.elim (Set.disjoint_left.mp hd (hsub hx₀) (hBU' hx₀))
        exact h𝒞_cont C B hBC hCU
      · have hCU : C.1 ⊆ U i.castSucc := by
          rcases hU₀ C.1 C.2 i with h | hd
          · exact h
          · exact False.elim (Set.disjoint_left.mp hd (hsub hx₀) (hBU' hx₀))
        exact (hcont₀ C.1 C.2 i hCU).mono hsub

/-- **O-Minimal `C⁰` Cell Decomposition Theorem (Sets + Single Function)**. -/
theorem exists_cellPartition_continuous {D : OMinimalStructure} {n : ℕ}
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A)
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun U f) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition 0 𝒟 ∧
      (∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A) ∧
      (∀ C ∈ 𝒟, C ⊆ U ∨ Disjoint C U) ∧
      (∀ C ∈ 𝒟, C ⊆ U → ContinuousOn f C) := by
  obtain ⟨𝒟, h𝒟, h1, h2, h3⟩ :=
    exists_cellPartition_continuous_fin 𝒜 h𝒜 (fun _ : Fin 1 ↦ U) (fun _ ↦ f) (fun _ ↦ hf)
  exact ⟨𝒟, h𝒟, h1, fun C hC ↦ h2 C hC 0, fun C hC hCU ↦ h3 C hC 0 hCU⟩

/-! ### Uniform Bound on Fiber Connected Components -/

/-- **Uniform Connected-Component Bound**: for any `D`-definable parameterized family
`S ⊆ Fin (p + n) → ℝ`, there exists `N : ℕ` such that for every parameter `w : Fin p → ℝ`, the
fiber `S_w = {y | Fin.append w y ∈ S}` has finitely many connected components, at most `N` in
number. -/
theorem exists_uniform_connectedComponent_bound {D : OMinimalStructure} {p n : ℕ}
    {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S) :
    ∃ N : ℕ, ∀ w : Fin p → ℝ,
      let Sw : Set (Fin n → ℝ) := {y | Fin.append w y ∈ S}
      (connectedComponentIn Sw '' Sw).Finite ∧
      (connectedComponentIn Sw '' Sw).ncard ≤ N := by
  classical
  obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_zero {S} fun A hA ↦ by
    rw [Finset.mem_singleton.mp hA]; exact hS
  let 𝒟S : Finset (Set (Fin (p + n) → ℝ)) := 𝒟.filter fun C ↦ C ⊆ S
  refine ⟨𝒟S.card, fun w ↦ ?_⟩
  intro Sw
  let 𝒟Sw : Finset (Set (Fin (p + n) → ℝ)) :=
    𝒟S.filter fun C ↦ ({y : Fin n → ℝ | Fin.append w y ∈ C}).Nonempty
  let pick : Set (Fin (p + n) → ℝ) → Set (Fin n → ℝ) := fun C ↦
    if h : ({y : Fin n → ℝ | Fin.append w y ∈ C}).Nonempty then
      connectedComponentIn Sw h.choose
    else ∅
  have hsub_img : connectedComponentIn Sw '' Sw ⊆ (𝒟Sw.image pick : Set (Set (Fin n → ℝ))) := by
    rintro _ ⟨y, hySw, rfl⟩
    have hmem : Fin.append w y ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ (Fin.append w y)
    obtain ⟨C, hC𝒟, hyC⟩ := Set.mem_iUnion₂.mp hmem
    have hCS : C ⊆ S := by
      rcases hcompat C hC𝒟 S (Finset.mem_singleton_self S) with h | hd
      · exact h
      · exact False.elim (Set.disjoint_left.mp hd hyC hySw)
    have hne : ({y' : Fin n → ℝ | Fin.append w y' ∈ C}).Nonempty := ⟨y, hyC⟩
    have hCmem : C ∈ 𝒟Sw := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC𝒟, hCS⟩, hne⟩
    obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
    have hfib_cell : D.IsSmoothCell 0 τ.rightSuffix {y' : Fin n → ℝ | Fin.append w y' ∈ C} :=
      hCcell.fiber_left w hne
    have hfib_sub : {y' : Fin n → ℝ | Fin.append w y' ∈ C} ⊆ Sw := fun y' hy' ↦ hCS hy'
    have hcomp_eq : connectedComponentIn Sw hne.choose = connectedComponentIn Sw y := by
      have h1 : y ∈ connectedComponentIn Sw hne.choose :=
        hfib_cell.isConnected.isPreconnected.subset_connectedComponentIn
          hne.choose_spec hfib_sub hyC
      exact connectedComponentIn_eq h1
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C, hCmem, ?_⟩)
    dsimp only [pick]
    split_ifs
    exact hcomp_eq
  have hfin : (connectedComponentIn Sw '' Sw).Finite :=
    (𝒟Sw.image pick).finite_toSet.subset hsub_img
  refine ⟨hfin, ?_⟩
  have hle1 : (connectedComponentIn Sw '' Sw).ncard ≤
      ((𝒟Sw.image pick : Finset (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ))).ncard :=
    Set.ncard_le_ncard hsub_img (𝒟Sw.image pick).finite_toSet
  rw [Set.ncard_coe_finset] at hle1
  exact hle1.trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))

end OMinimalStructure

end Real
