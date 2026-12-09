/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/CellSlicing.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/CellSlicing.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.CellGeometry

/-!
# Cell Dimension Comparison, Lifting, Fiber Slicing, and Band Partitions

This module extends `CellGeometry` with structural theorems for `C^k` cells:

1. **Dimension comparison and nowhere-density** (`dim_le_and_eq_of_subset`,
   `interior_closure_eq_empty_of_dim_lt`, `exists_open_cell_subset_of_isOpen`).
2. **Lifting `C^k` cells along a parametrization** (`image_param_cell`).
3. **Parameterized fiber slicing** (`isCellFunOn_fiber_left`, `fiber_left`).
4. **Open boxes and `(2r + 1)`-piece band/graph partitions** over a base cell.
-/

@[expose] public section

open Set Filter Topology

namespace Real

namespace OMinimalStructure

namespace IsSmoothCell

variable {D : OMinimalStructure}

/-! ### Dimension Comparison, Nowhere-Density, and Open Cells -/

/-- If `C' ⊆ C` are `C^0` cells of types `τ', τ`, then `τ'.dim ≤ τ.dim`, and equality forces
`τ' = τ`. -/
theorem dim_le_and_eq_of_subset {n : ℕ} {τ' τ : CellType n} {C' C : Set (Fin n → ℝ)}
    (hC' : D.IsSmoothCell 0 τ' C') (hC : D.IsSmoothCell 0 τ C) (hsub : C' ⊆ C) :
    τ'.dim ≤ τ.dim ∧ (τ'.dim = τ.dim → τ' = τ) := by
  induction n with
  | zero =>
    cases hC'; cases hC; exact ⟨le_rfl, fun _ ↦ rfl⟩
  | succ n ih =>
    have hinit : ∀ {σ : CellType (n + 1)} {S : Set (Fin (n + 1) → ℝ)},
        D.IsSmoothCell 0 σ S →
        ∃ (σB : CellType n) (B : Set (Fin n → ℝ)),
          D.IsSmoothCell 0 σB B ∧ Fin.init '' S = B ∧
          ((σ = .graph σB ∧ ∃ f : (Fin n → ℝ) → ℝ, ∀ z ∈ S, z (Fin.last n) = f (Fin.init z)) ∨
           (σ = .band σB ∧ ∀ x ∈ B, ∃ y₁ y₂, y₁ ≠ y₂ ∧ Fin.snoc x y₁ ∈ S ∧ Fin.snoc x y₂ ∈ S)) := by
      intro σ S hS
      cases hS with
      | @graph _ σB B f hB _ =>
        refine ⟨σB, B, hB, ?_, Or.inl ⟨rfl, f, fun _ hz ↦ hz.2⟩⟩
        ext x
        exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz.1,
          fun hx ↦ ⟨Fin.snoc x (f x), ⟨by simp [hx], by simp⟩, by simp⟩⟩
      | @bandOpen _ σB B hB =>
        refine ⟨σB, B, hB, ?_,
          Or.inr ⟨rfl, fun x hx ↦ ⟨0, 1, zero_ne_one, by simp [hx], by simp [hx]⟩⟩⟩
        ext x; exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun hx ↦ ⟨Fin.snoc x 0, by simp [hx], by simp⟩⟩
      | @bandLower _ σB B f hB _ =>
        refine ⟨σB, B, hB, ?_, Or.inr ⟨rfl, fun x hx ↦ ⟨f x + 1, f x + 2, by linarith,
          ⟨by simp [hx], by simp⟩, ⟨by simp [hx], by simp⟩⟩⟩⟩
        ext x; exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz.1,
          fun hx ↦ ⟨Fin.snoc x (f x + 1), ⟨by simp [hx], by simp⟩, by simp⟩⟩
      | @bandUpper _ σB B g hB _ =>
        refine ⟨σB, B, hB, ?_, Or.inr ⟨rfl, fun x hx ↦ ⟨g x - 1, g x - 2, by linarith,
          ⟨by simp [hx], by simp⟩, ⟨by simp [hx], by simp⟩⟩⟩⟩
        ext x; exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz.1,
          fun hx ↦ ⟨Fin.snoc x (g x - 1), ⟨by simp [hx], by simp⟩, by simp⟩⟩
      | @bandBounded _ σB B f g hB _ _ hfg =>
        refine ⟨σB, B, hB, ?_, Or.inr ⟨rfl, fun x hx ↦
          ⟨(2 * f x + g x) / 3, (f x + 2 * g x) / 3, by linarith [hfg x hx],
            ⟨by simp [hx], by simp; linarith [hfg x hx], by simp; linarith [hfg x hx]⟩,
            ⟨by simp [hx], by simp; linarith [hfg x hx], by simp; linarith [hfg x hx]⟩⟩⟩⟩
        ext x; exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz.1,
          fun hx ↦ ⟨Fin.snoc x ((f x + g x) / 2),
            ⟨by simp [hx], by simp; linarith [hfg x hx], by simp; linarith [hfg x hx]⟩, by simp⟩⟩
    obtain ⟨τ'B, B', hB', hB'eq, hcase'⟩ := hinit hC'
    obtain ⟨τB, B, hB, hBeq, hcase⟩ := hinit hC
    have hsubB : B' ⊆ B := by
      rw [← hB'eq, ← hBeq]; exact Set.image_mono hsub
    obtain ⟨hdimB, heqB⟩ := ih hB' hB hsubB
    rcases hcase' with ⟨rfl, _⟩ | ⟨rfl, htwo⟩ <;> rcases hcase with ⟨rfl, f, hgraph⟩ | ⟨rfl, _⟩
    · exact ⟨hdimB, fun h ↦ congrArg CellType.graph (heqB h)⟩
    · exact ⟨hdimB.trans (Nat.le_succ _), fun h ↦ by
        simp only [CellType.dim_graph, CellType.dim_band] at h; omega⟩
    · exfalso
      obtain ⟨x, hx'⟩ := hB'.nonempty
      obtain ⟨y₁, y₂, hne, h1, h2⟩ := htwo x hx'
      have e1 := hgraph (Fin.snoc x y₁) (hsub h1)
      have e2 := hgraph (Fin.snoc x y₂) (hsub h2)
      simp only [Fin.snoc_last, Fin.init_snoc] at e1 e2
      exact hne (e1.trans e2.symm)
    · exact ⟨Nat.succ_le_succ hdimB, fun h ↦ by
        simp only [CellType.dim_band] at h
        exact congrArg CellType.band (heqB (by omega))⟩

/-- Every cell of dimension strictly less than `n` in `Fin n → ℝ` is nowhere dense:
`interior (closure C) = ∅`. -/
theorem interior_closure_eq_empty_of_dim_lt {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) (hlt : τ.dim < n) : interior (closure C) = ∅ := by
  have hC0 := hC.of_le (Nat.zero_le k)
  clear hC k
  induction hC0 with
  | nil => omega
  | @graph n τ B f hB hf _ =>
    rw [Set.eq_empty_iff_forall_notMem]
    intro z₀ hz₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
    have hball_cl : Metric.ball z₀ r ⊆ closure
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} :=
      hball.trans interior_subset
    have hmeet : (Metric.ball z₀ r ∩
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}).Nonempty :=
      mem_closure_iff.mp (hball_cl (Metric.mem_ball_self hr)) _ Metric.isOpen_ball
        (Metric.mem_ball_self hr)
    obtain ⟨z₁, hz₁_ball, hz₁B, hz₁f⟩ := hmeet
    obtain ⟨s, hs, hs_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z₁ hz₁_ball
    let ε : ℝ := s / 4
    have hε : 0 < ε := by positivity
    have hf_cont := hf.continuousOn (Fin.init z₁) hz₁B
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hf_cont ε hε
    let ρ : ℝ := min δ ε
    have hρ : 0 < ρ := lt_min hδ hε
    let z₂ : Fin (n + 1) → ℝ := Fin.snoc (Fin.init z₁) (z₁ (Fin.last n) + 2 * ε)
    have hsmall : Metric.ball z₂ ρ ⊆ Metric.ball z₁ s := by
      intro w hw
      rw [Metric.mem_ball, dist_pi_lt_iff hs]
      rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hw
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hwj := hw (Fin.last n)
        simp only [z₂, Fin.snoc_last, Real.dist_eq] at hwj ⊢
        have htri := abs_add_le (w (Fin.last n) - (z₁ (Fin.last n) + 2 * ε)) (2 * ε)
        have hrew : w (Fin.last n) - (z₁ (Fin.last n) + 2 * ε) + 2 * ε =
            w (Fin.last n) - z₁ (Fin.last n) := by ring
        rw [hrew, abs_of_pos (by positivity : 0 < 2 * ε)] at htri
        have hρ_le : ρ ≤ ε := min_le_right δ ε
        have hs_eq : s = 4 * ε := by dsimp only [ε]; ring
        linarith
      · have hwj := hw i.castSucc
        simp only [z₂, Fin.snoc_castSucc, Fin.init] at hwj
        exact hwj.trans_le ((min_le_right δ ε).trans (by dsimp only [ε]; linarith))
    have hz₂_cl : z₂ ∈ closure
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} :=
      hball_cl (hs_sub (hsmall (Metric.mem_ball_self hρ)))
    obtain ⟨w, hw_ball, hwB, hwf⟩ :=
      mem_closure_iff.mp hz₂_cl _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
    rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hw_ball
    have hinit_dist : dist (Fin.init w) (Fin.init z₁) < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      have hwi := hw_ball i.castSucc
      simp only [z₂, Fin.snoc_castSucc, Fin.init] at hwi
      exact hwi.trans_le (min_le_left δ ε)
    have hf_close : |f (Fin.init w) - f (Fin.init z₁)| < ε := by
      simpa only [Real.dist_eq] using hδ_cont hwB hinit_dist
    have hlast_close : |w (Fin.last n) - (z₁ (Fin.last n) + 2 * ε)| < ε := by
      have hwn := hw_ball (Fin.last n)
      simp only [z₂, Fin.snoc_last, Real.dist_eq] at hwn
      exact hwn.trans_le (min_le_right δ ε)
    rw [hwf, hz₁f] at hlast_close
    rw [abs_lt] at hf_close hlast_close
    linarith
  | bandOpen hB ih | bandLower hB _ ih | bandUpper hB _ ih | bandBounded hB _ _ _ ih =>
    simp only [CellType.dim_band] at hlt
    have hstep : ∀ {m : ℕ} {B : Set (Fin m → ℝ)} {S : Set (Fin (m + 1) → ℝ)},
        interior (closure B) = ∅ → (∀ z ∈ S, Fin.init z ∈ B) → interior (closure S) = ∅ := by
      intro m B S hB_emp hSsub
      rw [Set.eq_empty_iff_forall_notMem]
      intro z₀ hz₀
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
      have hsub_init : closure S ⊆ Fin.init ⁻¹' closure B :=
        closure_minimal (fun z hz ↦ subset_closure (hSsub z hz))
          (isClosed_closure.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc))
      have hball_sub : Metric.ball (Fin.init z₀) r ⊆ closure B := by
        intro x hx
        have hzx : Fin.snoc x (z₀ (Fin.last m)) ∈ Metric.ball z₀ r := by
          rw [Metric.mem_ball, dist_pi_lt_iff hr]
          rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx
          intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [hr]
          · simpa [Fin.init] using hx i
        simpa using hsub_init (interior_subset (hball hzx))
      have hmem : Fin.init z₀ ∈ interior (closure B) :=
        mem_interior.mpr ⟨Metric.ball (Fin.init z₀) r, hball_sub, Metric.isOpen_ball,
          Metric.mem_ball_self hr⟩
      rw [hB_emp] at hmem
      exact hmem
    exact hstep (ih (by omega)) (fun z hz ↦ by first | exact hz | exact hz.1)

/-- Any nonempty open set cannot be covered by finitely many nowhere-dense sets. -/
theorem exists_mem_sdiff_biUnion_of_interior_closure_empty {α : Type*} [TopologicalSpace α]
    {U : Set α} (hUo : IsOpen U) (hUne : U.Nonempty) (𝒮 : Finset (Set α))
    (hnd : ∀ S ∈ 𝒮, interior (closure S) = ∅) :
    ∃ x ∈ U, ∀ S ∈ 𝒮, x ∉ S := by
  classical
  induction 𝒮 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hUne
    exact ⟨x, hx, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert S 𝒮' hS ih =>
    have hU'o : IsOpen (U \ closure S) := hUo.sdiff isClosed_closure
    have hU'ne : (U \ closure S).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : U ⊆ closure S := fun y hy ↦ by
        by_contra hy'
        have hy'' : y ∈ U \ closure S := ⟨hy, hy'⟩
        rw [hemp] at hy''
        exact hy''
      obtain ⟨x, hx⟩ := hUne
      have hmem : x ∈ interior (closure S) := mem_interior.mpr ⟨U, hsub, hUo, hx⟩
      rw [hnd S (Finset.mem_insert_self S 𝒮')] at hmem
      exact hmem
    obtain ⟨x, hxU', hxrest⟩ := ih hU'o hU'ne (fun T hT ↦ hnd T (Finset.mem_insert_of_mem hT))
    refine ⟨x, hxU'.1, fun T hT ↦ ?_⟩
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact fun hxS ↦ hxU'.2 (subset_closure hxS)
    · exact hxrest T hT'

/-- Any `C^k` cell partition compatible with a nonempty open set `U ⊆ Fin n → ℝ` contains an open
`n`-dimensional cell `W ⊆ U`. -/
theorem _root_.Real.OMinimalStructure.IsSmoothCellPartition.exists_open_cell_subset_of_isOpen
    {k n : ℕ} {𝒟 : Finset (Set (Fin n → ℝ))} (h𝒟 : D.IsSmoothCellPartition k 𝒟)
    {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hcompat : ∀ C ∈ 𝒟, C ⊆ U ∨ Disjoint C U) :
    ∃ C ∈ 𝒟, ∃ τ : CellType n, D.IsSmoothCell k τ C ∧ τ.dim = n ∧ C ⊆ U := by
  classical
  by_contra hno
  push Not at hno
  let 𝒮 : Finset (Set (Fin n → ℝ)) := 𝒟.filter fun C ↦ C ⊆ U
  have hnd : ∀ C ∈ 𝒮, interior (closure C) = ∅ := by
    intro C hC
    have hC𝒟 : C ∈ 𝒟 := (Finset.mem_filter.mp hC).1
    have hCU : C ⊆ U := (Finset.mem_filter.mp hC).2
    obtain ⟨τ, hτ⟩ := h𝒟.1 C hC𝒟
    have hne : τ.dim ≠ n := fun heq ↦ hno C hC𝒟 τ hτ heq hCU
    exact hτ.interior_closure_eq_empty_of_dim_lt (lt_of_le_of_ne τ.dim_le hne)
  obtain ⟨x, hxU, hxnot⟩ := exists_mem_sdiff_biUnion_of_interior_closure_empty hUo hUne 𝒮 hnd
  have hxuniv : x ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ x
  obtain ⟨C, hC𝒟, hxC⟩ := Set.mem_iUnion₂.mp hxuniv
  rcases hcompat C hC𝒟 with hCU | hdisj
  · exact hxnot C (Finset.mem_filter.mpr ⟨hC𝒟, hCU⟩) hxC
  · exact Set.disjoint_left.mp hdisj hxC hxU

/-! ### Lifting `C^k` Cells Along a Cell Parametrization -/

/-- If `C ⊆ Fin n → ℝ` is a `C^k` cell of type `τ` with parametrization `Ψ : (τ.openProj '' C) ≃ C`,
and `W ⊆ τ.openProj '' C` is a `C^k` cell in `Fin τ.dim → ℝ` of type `σ`, then `Ψ '' W` is a `C^k`
cell in `Fin n → ℝ` of some type `τ'` with `τ'.dim = σ.dim`. -/
theorem image_param_cell {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) {Ψ : (Fin τ.dim → ℝ) → (Fin n → ℝ)}
    (hΨ_in : ∀ u ∈ τ.openProj '' C, Ψ u ∈ C ∧ τ.openProj (Ψ u) = u)
    (hΨ_inv : ∀ z ∈ C, Ψ (τ.openProj z) = z)
    {σ : CellType τ.dim} {W : Set (Fin τ.dim → ℝ)}
    (hW : D.IsSmoothCell k σ W) (hWsub : W ⊆ τ.openProj '' C) :
    ∃ τ' : CellType n, D.IsSmoothCell k τ' (Ψ '' W) ∧ τ'.dim = σ.dim := by
  induction hC with
  | nil =>
    cases hW
    have hEq : Ψ '' Set.univ = Set.univ := by
      ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Fin.elim0, trivial, funext fun i ↦ Fin.elim0 i⟩⟩
    exact ⟨.nil, IsSmoothCell.nil.of_eq hEq.symm, rfl⟩
  | @graph n τ B f hB hf ih =>
    obtain ⟨_, ΨB, _, _, hΨB_in, hΨB_inv⟩ := hB.exists_param
    have himg : (CellType.graph τ).openProj ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} =
        τ.openProj '' B := by
      ext u
      exact ⟨fun ⟨z, ⟨hzB, _⟩, h⟩ ↦
          ⟨Fin.init z, hzB, h ▸ (CellType.openProj_graph_eq_init τ z).symm⟩,
        fun ⟨x, hxB, h⟩ ↦ ⟨Fin.snoc x (f x), ⟨by simp [hxB], by simp⟩,
          (CellType.openProj_snoc_graph τ x (f x)).trans h⟩⟩
    rw [himg] at hWsub hΨ_in
    obtain ⟨τ'B, hB', hdim'⟩ := ih hΨB_in hΨB_inv hW hWsub
    have hB'sub : ΨB '' W ⊆ B := by
      rintro _ ⟨u, huW, rfl⟩; exact (hΨB_in u (hWsub huW)).1
    have hf' : D.IsCellFunOn k τ'B (ΨB '' W) f := hB'.isCellFunOn_subset hB'sub hf
    have hΨ_eq : ∀ u ∈ W, Ψ u = Fin.snoc (ΨB u) (f (ΨB u)) := fun u huW ↦ by
      have ⟨⟨hinit, hlast⟩, hproj⟩ := hΨ_in u (hWsub huW)
      have h1 : Fin.init (Ψ u) = ΨB u := by
        rw [CellType.openProj_graph_eq_init] at hproj
        exact (hΨB_inv (Fin.init (Ψ u)) hinit).symm.trans (congrArg ΨB hproj)
      rw [← Fin.snoc_init_self (Ψ u), hlast, h1]
    have hEq : Ψ '' W =
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ ΨB '' W ∧ z (Fin.last n) = f (Fin.init z)} := by
      ext z
      constructor
      · rintro ⟨u, huW, rfl⟩
        rw [hΨ_eq u huW]
        exact ⟨⟨u, huW, by simp⟩, by simp⟩
      · rintro ⟨⟨u, huW, huB⟩, hzf⟩
        refine ⟨u, huW, ?_⟩
        rw [hΨ_eq u huW, huB, ← hzf, Fin.snoc_init_self]
    exact ⟨.graph τ'B, (IsSmoothCell.graph hB' hf').of_eq hEq.symm, hdim'⟩
  | @bandOpen n τ B hB ih | @bandLower n τ B _ hB _ ih | @bandUpper n τ B _ hB _ ih
  | @bandBounded n τ B _ _ hB _ _ _ ih =>
    have hband : ∀ (C' : Set (Fin (n + 1) → ℝ)), (∀ z ∈ C', Fin.init z ∈ B) →
        (∀ u ∈ (CellType.band τ).openProj '' C', Ψ u ∈ C' ∧ (CellType.band τ).openProj (Ψ u) = u) →
        W ⊆ (CellType.band τ).openProj '' C' →
        ∃ τ' : CellType (n + 1), D.IsSmoothCell k τ' (Ψ '' W) ∧ τ'.dim = σ.dim := by
      intro C' hC'sub hΨ_in' hWsub'
      obtain ⟨_, ΨB, _, _, hΨB_in, hΨB_inv⟩ := hB.exists_param
      have hΨ_eq : ∀ u ∈ W, Ψ u = Fin.snoc (ΨB (Fin.init u)) (u (Fin.last τ.dim)) := fun u huW ↦ by
        have ⟨hmem, hproj⟩ := hΨ_in' u (hWsub' huW)
        have hinitB : Fin.init (Ψ u) ∈ B := hC'sub (Ψ u) hmem
        rw [CellType.openProj_band_eq_snoc] at hproj
        have h1 : τ.openProj (Fin.init (Ψ u)) = Fin.init u := by
          simpa using congrArg Fin.init hproj
        have h2 : Ψ u (Fin.last n) = u (Fin.last τ.dim) := by
          simpa using congrFun hproj (Fin.last τ.dim)
        rw [← Fin.snoc_init_self (Ψ u), h2, ← h1, hΨB_inv _ hinitB]
      have hW_proj : ∀ u ∈ W, Fin.init u ∈ τ.openProj '' B := fun u huW ↦ by
        have ⟨hmem, hproj⟩ := hΨ_in' u (hWsub' huW)
        have hinitB : Fin.init (Ψ u) ∈ B := hC'sub (Ψ u) hmem
        rw [CellType.openProj_band_eq_snoc] at hproj
        exact ⟨Fin.init (Ψ u), hinitB, by simpa using congrArg Fin.init hproj⟩
      have hlift_fun : ∀ {σB : CellType τ.dim} {WB : Set (Fin τ.dim → ℝ)} {h : (Fin τ.dim → ℝ) → ℝ}
          {τ'B : CellType n} (hB' : D.IsSmoothCell k τ'B (ΨB '' WB))
          (hWBsub : WB ⊆ τ.openProj '' B)
          (hh : D.IsCellFunOn k σB WB h),
          D.IsCellFunOn k τ'B (ΨB '' WB) (h ∘ τ.openProj) := by
        intro σB WB h τ'B hB' hWBsub ⟨hh_def, gh, hgh_cd, hgh_eq⟩
        obtain ⟨_, Φ, _, hΦ_cd, hΦ_in, hΦ_inv⟩ := hB'.exists_param
        have hmap : D.IsDefinableMap (ΨB '' WB) τ.openProj :=
          CellType.isDefinableMap_openProj D τ hB'.isDefinable
        have hmaps : ∀ x ∈ ΨB '' WB, τ.openProj x ∈ WB := by
          rintro _ ⟨v, hv, rfl⟩; rw [(hΨB_in v (hWBsub hv)).2]; exact hv
        refine ⟨hh_def.comp_map hmap hmaps, gh ∘ σB.openProj ∘ τ.openProj ∘ Φ, ?_, fun x hx ↦ ?_⟩
        · have hcomp1 : ContDiffOn ℝ (k : WithTop ℕ∞) (τ.openProj ∘ Φ)
              (τ'B.openProj '' (ΨB '' WB)) :=
            (τ.contDiff_openProj.of_le le_top).contDiffOn.comp hΦ_cd (mapsTo_univ _ _)
          have hcomp2 : ContDiffOn ℝ (k : WithTop ℕ∞) (σB.openProj ∘ τ.openProj ∘ Φ)
              (τ'B.openProj '' (ΨB '' WB)) :=
            (σB.contDiff_openProj.of_le le_top).contDiffOn.comp hcomp1 (mapsTo_univ _ _)
          exact hgh_cd.comp hcomp2 fun r hr ↦ ⟨τ.openProj (Φ r), hmaps _ (hΦ_in r hr).1, rfl⟩
        · simp only [Function.comp_apply, hΦ_inv x hx]
          exact hgh_eq (τ.openProj x) (hmaps x hx)
      cases hW with
      | @graph _ σB WB h hWB hh =>
        have hWBsub : WB ⊆ τ.openProj '' B := fun v hv ↦ by
          have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (h v) ∈
              {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB ∧ u (Fin.last τ.dim) = h (Fin.init u)} :=
            ⟨by simp [hv], by simp⟩
          simpa using hW_proj _ hmem
        obtain ⟨τ'B, hB', hdim'⟩ := ih hΨB_in hΨB_inv hWB hWBsub
        have hh' := hlift_fun hB' hWBsub hh
        have hEq : Ψ '' {u : Fin (τ.dim + 1) → ℝ |
              Fin.init u ∈ WB ∧ u (Fin.last τ.dim) = h (Fin.init u)} =
            {z : Fin (n + 1) → ℝ |
              Fin.init z ∈ ΨB '' WB ∧ z (Fin.last n) = (h ∘ τ.openProj) (Fin.init z)} := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [hΨ_eq u hu]
            refine ⟨⟨Fin.init u, hu.1, by simp⟩, ?_⟩
            simp only [Fin.snoc_last, Fin.init_snoc, Function.comp_apply,
              (hΨB_in (Fin.init u) (hWBsub hu.1)).2]
            exact hu.2
          · rintro ⟨⟨v, hv, hvx⟩, hzl⟩
            have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (h v) ∈
                {u : Fin (τ.dim + 1) → ℝ |
                  Fin.init u ∈ WB ∧ u (Fin.last τ.dim) = h (Fin.init u)} :=
              ⟨by simp [hv], by simp⟩
            refine ⟨Fin.snoc (α := fun _ ↦ ℝ) v (h v), hmem, ?_⟩
            rw [hΨ_eq _ hmem]
            simp only [Fin.init_snoc, Fin.snoc_last, hvx]
            have hhv : h v = z (Fin.last n) := by
              rw [hzl, Function.comp_apply, ← hvx, (hΨB_in v (hWBsub hv)).2]
            rw [hhv, Fin.snoc_init_self]
        exact ⟨.graph τ'B, (IsSmoothCell.graph hB' hh').of_eq hEq.symm, hdim'⟩
      | @bandOpen _ σB WB hWB =>
        have hWBsub : WB ⊆ τ.openProj '' B := fun v hv ↦ by
          have hmem : Fin.snoc (α := fun _ ↦ ℝ) v 0 ∈
              {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB} := by simp [hv]
          simpa using hW_proj _ hmem
        obtain ⟨τ'B, hB', hdim'⟩ := ih hΨB_in hΨB_inv hWB hWBsub
        have hEq : Ψ '' {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB} =
            {z : Fin (n + 1) → ℝ | Fin.init z ∈ ΨB '' WB} := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩; rw [hΨ_eq u hu]; exact ⟨Fin.init u, hu, by simp⟩
          · rintro ⟨v, hv, hvx⟩
            have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)) ∈
                {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB} := by simp [hv]
            refine ⟨Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)), hmem, ?_⟩
            rw [hΨ_eq _ hmem]; simp [hvx, Fin.snoc_init_self]
        exact ⟨.band τ'B, (IsSmoothCell.bandOpen hB').of_eq hEq.symm, congrArg (· + 1) hdim'⟩
      | @bandLower _ σB WB h hWB hh =>
        have hWBsub : WB ⊆ τ.openProj '' B := fun v hv ↦ by
          have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (h v + 1) ∈
              {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB ∧ h (Fin.init u) < u (Fin.last τ.dim)} :=
            ⟨by simp [hv], by simp⟩
          simpa using hW_proj _ hmem
        obtain ⟨τ'B, hB', hdim'⟩ := ih hΨB_in hΨB_inv hWB hWBsub
        have hh' := hlift_fun hB' hWBsub hh
        have hEq : Ψ '' {u : Fin (τ.dim + 1) → ℝ |
              Fin.init u ∈ WB ∧ h (Fin.init u) < u (Fin.last τ.dim)} =
            {z : Fin (n + 1) → ℝ |
              Fin.init z ∈ ΨB '' WB ∧ (h ∘ τ.openProj) (Fin.init z) < z (Fin.last n)} := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [hΨ_eq u hu]
            refine ⟨⟨Fin.init u, hu.1, by simp⟩, ?_⟩
            simp only [Fin.snoc_last, Fin.init_snoc, Function.comp_apply,
              (hΨB_in (Fin.init u) (hWBsub hu.1)).2]
            exact hu.2
          · rintro ⟨⟨v, hv, hvx⟩, hlt⟩
            have hvlt : h v < z (Fin.last n) := by
              rwa [← hvx, Function.comp_apply, (hΨB_in v (hWBsub hv)).2] at hlt
            have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)) ∈
                {u : Fin (τ.dim + 1) → ℝ |
                  Fin.init u ∈ WB ∧ h (Fin.init u) < u (Fin.last τ.dim)} :=
              ⟨by simp [hv], by simp [hvlt]⟩
            refine ⟨Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)), hmem, ?_⟩
            rw [hΨ_eq _ hmem]; simp [hvx, Fin.snoc_init_self]
        exact ⟨.band τ'B, (IsSmoothCell.bandLower hB' hh').of_eq hEq.symm, congrArg (· + 1) hdim'⟩
      | @bandUpper _ σB WB h hWB hh =>
        have hWBsub : WB ⊆ τ.openProj '' B := fun v hv ↦ by
          have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (h v - 1) ∈
              {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB ∧ u (Fin.last τ.dim) < h (Fin.init u)} :=
            ⟨by simp [hv], by simp⟩
          simpa using hW_proj _ hmem
        obtain ⟨τ'B, hB', hdim'⟩ := ih hΨB_in hΨB_inv hWB hWBsub
        have hh' := hlift_fun hB' hWBsub hh
        have hEq : Ψ '' {u : Fin (τ.dim + 1) → ℝ |
              Fin.init u ∈ WB ∧ u (Fin.last τ.dim) < h (Fin.init u)} =
            {z : Fin (n + 1) → ℝ |
              Fin.init z ∈ ΨB '' WB ∧ z (Fin.last n) < (h ∘ τ.openProj) (Fin.init z)} := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [hΨ_eq u hu]
            refine ⟨⟨Fin.init u, hu.1, by simp⟩, ?_⟩
            simp only [Fin.snoc_last, Fin.init_snoc, Function.comp_apply,
              (hΨB_in (Fin.init u) (hWBsub hu.1)).2]
            exact hu.2
          · rintro ⟨⟨v, hv, hvx⟩, hlt⟩
            have hvlt : z (Fin.last n) < h v := by
              rwa [← hvx, Function.comp_apply, (hΨB_in v (hWBsub hv)).2] at hlt
            have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)) ∈
                {u : Fin (τ.dim + 1) → ℝ |
                  Fin.init u ∈ WB ∧ u (Fin.last τ.dim) < h (Fin.init u)} :=
              ⟨by simp [hv], by simp [hvlt]⟩
            refine ⟨Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)), hmem, ?_⟩
            rw [hΨ_eq _ hmem]; simp [hvx, Fin.snoc_init_self]
        exact ⟨.band τ'B, (IsSmoothCell.bandUpper hB' hh').of_eq hEq.symm, congrArg (· + 1) hdim'⟩
      | @bandBounded _ σB WB h₁ h₂ hWB hh₁ hh₂ hlt12 =>
        have hWBsub : WB ⊆ τ.openProj '' B := fun v hv ↦ by
          have hmem : Fin.snoc (α := fun _ ↦ ℝ) v ((h₁ v + h₂ v) / 2) ∈
              {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB ∧ h₁ (Fin.init u) < u (Fin.last τ.dim) ∧
                u (Fin.last τ.dim) < h₂ (Fin.init u)} :=
            ⟨by simp [hv], by simp; linarith [hlt12 v hv], by simp; linarith [hlt12 v hv]⟩
          simpa using hW_proj _ hmem
        obtain ⟨τ'B, hB', hdim'⟩ := ih hΨB_in hΨB_inv hWB hWBsub
        have hh₁' := hlift_fun hB' hWBsub hh₁
        have hh₂' := hlift_fun hB' hWBsub hh₂
        have hlt' : ∀ x ∈ ΨB '' WB, (h₁ ∘ τ.openProj) x < (h₂ ∘ τ.openProj) x := by
          rintro _ ⟨v, hv, rfl⟩
          simp only [Function.comp_apply, (hΨB_in v (hWBsub hv)).2]
          exact hlt12 v hv
        have hEq : Ψ '' {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB ∧
              h₁ (Fin.init u) < u (Fin.last τ.dim) ∧ u (Fin.last τ.dim) < h₂ (Fin.init u)} =
            {z : Fin (n + 1) → ℝ | Fin.init z ∈ ΨB '' WB ∧
              (h₁ ∘ τ.openProj) (Fin.init z) < z (Fin.last n) ∧
              z (Fin.last n) < (h₂ ∘ τ.openProj) (Fin.init z)} := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [hΨ_eq u hu]
            refine ⟨⟨Fin.init u, hu.1, by simp⟩, ?_, ?_⟩
            · simp only [Fin.snoc_last, Fin.init_snoc, Function.comp_apply,
                (hΨB_in (Fin.init u) (hWBsub hu.1)).2]; exact hu.2.1
            · simp only [Fin.snoc_last, Fin.init_snoc, Function.comp_apply,
                (hΨB_in (Fin.init u) (hWBsub hu.1)).2]; exact hu.2.2
          · rintro ⟨⟨v, hv, hvx⟩, h1, h2⟩
            have hv1 : h₁ v < z (Fin.last n) := by
              rwa [← hvx, Function.comp_apply, (hΨB_in v (hWBsub hv)).2] at h1
            have hv2 : z (Fin.last n) < h₂ v := by
              rwa [← hvx, Function.comp_apply, (hΨB_in v (hWBsub hv)).2] at h2
            have hmem : Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)) ∈
                {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ WB ∧
                  h₁ (Fin.init u) < u (Fin.last τ.dim) ∧ u (Fin.last τ.dim) < h₂ (Fin.init u)} :=
              ⟨by simp [hv], by simp [hv1], by simp [hv2]⟩
            refine ⟨Fin.snoc (α := fun _ ↦ ℝ) v (z (Fin.last n)), hmem, ?_⟩
            rw [hΨ_eq _ hmem]; simp [hvx, Fin.snoc_init_self]
        exact ⟨.band τ'B, (IsSmoothCell.bandBounded hB' hh₁' hh₂' hlt').of_eq hEq.symm,
          congrArg (· + 1) hdim'⟩
    exact hband _ (fun _ hz ↦ by first | exact hz | exact hz.1) hΨ_in hWsub

/-! ### Parameterized Fiber Slicing of `C^k` Cells -/

/-- Restricting a `C^k` cell function `f` on `B ⊆ Fin (p + n) → ℝ` to a fixed left parameter
`w : Fin p → ℝ` gives a `C^k` cell function on the fiber `B_w ⊆ Fin n → ℝ` of type
`CellType.rightSuffix τ`. -/
theorem isCellFunOn_fiber_left {k p n : ℕ} {τ : CellType (p + n)} {B : Set (Fin (p + n) → ℝ)}
    {f : (Fin (p + n) → ℝ) → ℝ} (hf : D.IsCellFunOn k τ B f) (w : Fin p → ℝ) :
    D.IsCellFunOn k (CellType.rightSuffix (p := p) (n := n) τ)
      {y : Fin n → ℝ | Fin.append w y ∈ B}
      (fun y ↦ f (Fin.append w y)) := by
  obtain ⟨hf_def, g, hg_cd, hgf⟩ := hf
  have hBdef : D.IsDefinable {y : Fin n → ℝ | Fin.append w y ∈ B} :=
    hf_def.definable_domain.fiber_left w
  have hmap : D.IsDefinableMap {y : Fin n → ℝ | Fin.append w y ∈ B} (Fin.append w) := by
    refine ⟨hBdef, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
    · exact (IsDefinableFun.const hBdef (w i)).congr fun y _ ↦ (Fin.append_left w y i).symm
    · exact (IsDefinableFun.proj hBdef j).congr fun y _ ↦ (Fin.append_right w y j).symm
  let e : (Fin (CellType.rightSuffix (p := p) (n := n) τ).dim → ℝ) → (Fin τ.dim → ℝ) :=
    fun u ↦ Fin.append ((CellType.leftPrefix (p := p) (n := n) τ).openProj w) u ∘
      Fin.cast (CellType.dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ)
  have he_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) e := by
    refine contDiff_pi.mpr fun j ↦ ?_
    change ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun u ↦ Fin.append ((CellType.leftPrefix (p := p) (n := n) τ).openProj w) u
        (Fin.cast (CellType.dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ) j))
    refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_)
      (Fin.cast (CellType.dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ) j)
    · simpa [Fin.append_left] using contDiff_const
    · simpa [Fin.append_right] using contDiff_coord l
  have he_eq : ∀ y : Fin n → ℝ,
      e ((CellType.rightSuffix (p := p) (n := n) τ).openProj y) =
        τ.openProj (Fin.append (m := p) (n := n) w y) := by
    intro y
    have h := CellType.openProj_append (p := p) (n := n) τ w y
    ext j
    have hj := congrFun h (Fin.cast (CellType.dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ) j)
    simpa [e] using hj.symm
  refine ⟨hf_def.comp_map hmap fun _ hy ↦ hy, g ∘ e, ?_, fun y hy ↦ ?_⟩
  · refine hg_cd.comp (he_cd.of_le le_top).contDiffOn ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨Fin.append w y, hy, (he_eq y).symm⟩
  · simp only [Function.comp_apply, he_eq y]
    exact hgf (Fin.append w y) hy

/-- Every nonempty fiber `C_w = {y : Fin n → ℝ | Fin.append w y ∈ C}` of a `C^k` cell
`C ⊆ Fin (p + n) → ℝ` of type `τ` is a `C^k` cell of type `CellType.rightSuffix τ`. -/
theorem fiber_left {k p n : ℕ} {τ : CellType (p + n)} {C : Set (Fin (p + n) → ℝ)}
    (hC : D.IsSmoothCell k τ C) (w : Fin p → ℝ)
    (hne : {y : Fin n → ℝ | Fin.append w y ∈ C}.Nonempty) :
    D.IsSmoothCell k (CellType.rightSuffix (p := p) (n := n) τ)
      {y : Fin n → ℝ | Fin.append w y ∈ C} := by
  induction n with
  | zero =>
    have hEq : {y : Fin 0 → ℝ | Fin.append w y ∈ C} = Set.univ := by
      obtain ⟨y₀, hy₀⟩ := hne
      ext y
      exact ⟨fun _ ↦ trivial, fun _ ↦ (Subsingleton.elim y₀ y) ▸ hy₀⟩
    exact hEq ▸ .nil
  | succ n ih =>
    have hinit_ap : ∀ z : Fin (n + 1) → ℝ,
        Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) =
          Fin.append (m := p) (n := n) w (Fin.init z) := init_append w
    have hlast_ap : ∀ z : Fin (n + 1) → ℝ,
        Fin.append (m := p) (n := n + 1) w z (Fin.last (p + n)) = z (Fin.last n) := append_last w
    cases hC with
    | @graph _ τB B f hB hf =>
      have hBne : {y : Fin n → ℝ | Fin.append w y ∈ B}.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        have hz1 : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B := hz.1
        rw [hinit_ap z] at hz1
        exact ⟨Fin.init z, hz1⟩
      have hBf := ih hB hBne
      have hff := isCellFunOn_fiber_left hf w
      refine (IsSmoothCell.graph hBf hff).of_eq (Set.ext fun z ↦ ?_)
      change (Fin.append w (Fin.init z) ∈ B ∧ z (Fin.last n) = f (Fin.append w (Fin.init z))) ↔
        (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B ∧
          Fin.append (m := p) (n := n + 1) w z (Fin.last (p + n)) =
            f (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z)))
      rw [hinit_ap z, hlast_ap z]
    | @bandOpen _ τB B hB =>
      have hBne : {y : Fin n → ℝ | Fin.append w y ∈ B}.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        have hz1 : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B := hz
        rw [hinit_ap z] at hz1
        exact ⟨Fin.init z, hz1⟩
      refine (IsSmoothCell.bandOpen (ih hB hBne)).of_eq (Set.ext fun z ↦ ?_)
      change Fin.append w (Fin.init z) ∈ B ↔
        Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B
      rw [hinit_ap z]
    | @bandLower _ τB B f hB hf =>
      have hBne : {y : Fin n → ℝ | Fin.append w y ∈ B}.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        have hz1 : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B := hz.1
        rw [hinit_ap z] at hz1
        exact ⟨Fin.init z, hz1⟩
      refine (IsSmoothCell.bandLower (ih hB hBne) (isCellFunOn_fiber_left hf w)).of_eq
        (Set.ext fun z ↦ ?_)
      change (Fin.append w (Fin.init z) ∈ B ∧ f (Fin.append w (Fin.init z)) < z (Fin.last n)) ↔
        (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B ∧
          f (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z)) <
            Fin.append (m := p) (n := n + 1) w z (Fin.last (p + n)))
      rw [hinit_ap z, hlast_ap z]
    | @bandUpper _ τB B g hB hg =>
      have hBne : {y : Fin n → ℝ | Fin.append w y ∈ B}.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        have hz1 : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B := hz.1
        rw [hinit_ap z] at hz1
        exact ⟨Fin.init z, hz1⟩
      refine (IsSmoothCell.bandUpper (ih hB hBne) (isCellFunOn_fiber_left hg w)).of_eq
        (Set.ext fun z ↦ ?_)
      change (Fin.append w (Fin.init z) ∈ B ∧ z (Fin.last n) < g (Fin.append w (Fin.init z))) ↔
        (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B ∧
          Fin.append (m := p) (n := n + 1) w z (Fin.last (p + n)) <
            g (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z)))
      rw [hinit_ap z, hlast_ap z]
    | @bandBounded _ τB B f g hB hf hg hfg =>
      have hBne : {y : Fin n → ℝ | Fin.append w y ∈ B}.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        have hz1 : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B := hz.1
        rw [hinit_ap z] at hz1
        exact ⟨Fin.init z, hz1⟩
      refine (IsSmoothCell.bandBounded (ih hB hBne) (isCellFunOn_fiber_left hf w)
        (isCellFunOn_fiber_left hg w) (fun y hy ↦ hfg _ hy)).of_eq (Set.ext fun z ↦ ?_)
      change (Fin.append w (Fin.init z) ∈ B ∧
          f (Fin.append w (Fin.init z)) < z (Fin.last n) ∧
          z (Fin.last n) < g (Fin.append w (Fin.init z))) ↔
        (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) ∈ B ∧
          f (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z)) <
            Fin.append (m := p) (n := n + 1) w z (Fin.last (p + n)) ∧
          Fin.append (m := p) (n := n + 1) w z (Fin.last (p + n)) <
            g (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z)))
      rw [hinit_ap z, hlast_ap z]

/-! ### Open Boxes and Band-Graph Partitions Over a Base Cell -/

/-- Every nonempty open box `Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))` is a `C^k` cell of
type `CellType.allBand n`. -/
theorem isSmoothCell_box (D : OMinimalStructure) (k : ℕ) :
    ∀ {n : ℕ} {a b : Fin n → ℝ}, (∀ i, a i < b i) →
      D.IsSmoothCell k (CellType.allBand n) (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))
  | 0, a, b, _ => by
    have hEq : (Set.pi Set.univ fun i : Fin 0 ↦ Set.Ioo (a i) (b i)) = Set.univ := by
      ext x; simp
    exact IsSmoothCell.nil.of_eq hEq.symm
  | n + 1, a, b, hab => by
    have hB := isSmoothCell_box D k (a := Fin.init a) (b := Fin.init b) fun i ↦ hab i.castSucc
    have hcell := IsSmoothCell.bandBounded hB
      (IsCellFunOn.const hB.isDefinable (a (Fin.last n)))
      (IsCellFunOn.const hB.isDefinable (b (Fin.last n)))
      (fun _ _ ↦ hab (Fin.last n))
    refine hcell.of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo]
    constructor
    · rintro ⟨hinit, hlo, hhi⟩ j
      refine Fin.lastCases ⟨hlo, hhi⟩ (fun i ↦ hinit i) j
    · intro h
      exact ⟨fun i ↦ h i.castSucc, (h (Fin.last n)).1, (h (Fin.last n)).2⟩

/-- Given a `C^k` cell `B ⊆ Fin n → ℝ` of type `τ` and `r` strictly ordered `C^k` cell functions
`f 0 < f 1 < ... < f (r - 1)` on `B`, there is a finite pairwise-disjoint collection `𝒞` of `C^k`
cells partitioning `{z : Fin (n + 1) → ℝ | Fin.init z ∈ B}` such that every cell `C ∈ 𝒞` is either
one of the graphs `{z | Fin.init z ∈ B ∧ z (Fin.last n) = f i (Fin.init z)}` or a band disjoint
from all `r` graphs. -/
theorem exists_band_partition_over_cell {k n r : ℕ} {τ : CellType n} {B : Set (Fin n → ℝ)}
    (hB : D.IsSmoothCell k τ B) (f : Fin r → (Fin n → ℝ) → ℝ)
    (hf : ∀ i : Fin r, D.IsCellFunOn k τ B (f i))
    (hord : ∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ B, f i x < f j x) :
    ∃ 𝒞 : Finset (Set (Fin (n + 1) → ℝ)),
      (∀ C ∈ 𝒞, ∃ σ : CellType (n + 1), D.IsSmoothCell k σ C) ∧
      (𝒞 : Set (Set (Fin (n + 1) → ℝ))).PairwiseDisjoint id ∧
      ⋃ C ∈ 𝒞, C = {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} ∧
      ∀ C ∈ 𝒞,
        (∃ i : Fin r,
          C = {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f i (Fin.init z)}) ∨
        (∀ x ∈ B, IsPreconnected {y : ℝ | Fin.snoc x y ∈ C} ∧
          ∀ i : Fin r, Fin.snoc x (f i x) ∉ C) := by
  classical
  cases r with
  | zero =>
    let C₀ : Set (Fin (n + 1) → ℝ) := {z | Fin.init z ∈ B}
    refine ⟨{C₀}, fun C hC ↦ ?_, by simp, by simp [C₀], fun C hC ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hC]; exact ⟨.band τ, .bandOpen hB⟩
    · rw [Finset.mem_singleton.mp hC]
      refine Or.inr fun x hx ↦ ⟨?_, fun i ↦ Fin.elim0 i⟩
      have hEq : {y : ℝ | Fin.snoc x y ∈ C₀} = Set.univ := by ext y; simp [C₀, hx]
      rw [hEq]; exact isPreconnected_univ
  | succ m =>
    let G : Fin (m + 1) → Set (Fin (n + 1) → ℝ) :=
      fun i ↦ {z | Fin.init z ∈ B ∧ z (Fin.last n) = f i (Fin.init z)}
    let B₀ : Set (Fin (n + 1) → ℝ) :=
      {z | Fin.init z ∈ B ∧ z (Fin.last n) < f 0 (Fin.init z)}
    let Btop : Set (Fin (n + 1) → ℝ) :=
      {z | Fin.init z ∈ B ∧ f (Fin.last m) (Fin.init z) < z (Fin.last n)}
    let Bmid : Fin m → Set (Fin (n + 1) → ℝ) := fun i ↦
      {z | Fin.init z ∈ B ∧ f i.castSucc (Fin.init z) < z (Fin.last n) ∧
        z (Fin.last n) < f i.succ (Fin.init z)}
    let pieces : Fin ((m + 1) + 1 + 1 + m) → Set (Fin (n + 1) → ℝ) :=
      Fin.addCases
        (Fin.addCases
          (Fin.addCases G (fun _ : Fin 1 ↦ B₀))
          (fun _ : Fin 1 ↦ Btop))
        Bmid
    let 𝒞 : Finset (Set (Fin (n + 1) → ℝ)) := Finset.univ.image pieces
    have hcell_G : ∀ i : Fin (m + 1), D.IsSmoothCell k (.graph τ) (G i) :=
      fun i ↦ .graph hB (hf i)
    have hcell_B0 : D.IsSmoothCell k (.band τ) B₀ := .bandUpper hB (hf 0)
    have hcell_Btop : D.IsSmoothCell k (.band τ) Btop := .bandLower hB (hf (Fin.last m))
    have hcell_Bmid : ∀ i : Fin m, D.IsSmoothCell k (.band τ) (Bmid i) := fun i ↦
      .bandBounded hB (hf i.castSucc) (hf i.succ)
        (hord (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    have hdisj_G : ∀ i j : Fin (m + 1), i ≠ j → Disjoint (G i) (G j) := fun i j hij ↦
      Set.disjoint_left.mpr fun z hzi hzj ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact ne_of_lt (hord hlt _ hzi.1) (hzi.2.symm.trans hzj.2)
        · exact ne_of_gt (hord hlt _ hzi.1) (hzi.2.symm.trans hzj.2)
    have hdisj_G_B0 : ∀ i : Fin (m + 1), Disjoint (G i) B₀ := fun i ↦
      Set.disjoint_left.mpr fun z hzi hz0 ↦ by
        have hle : f 0 (Fin.init z) ≤ f i (Fin.init z) := by
          rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
          · exact le_rfl
          · exact (hord hlt _ hzi.1).le
        linarith [hzi.2, hz0.2]
    have hdisj_G_Btop : ∀ i : Fin (m + 1), Disjoint (G i) Btop := fun i ↦
      Set.disjoint_left.mpr fun z hzi hzt ↦ by
        have hle : f i (Fin.init z) ≤ f (Fin.last m) (Fin.init z) := by
          rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
          · exact le_rfl
          · exact (hord hlt _ hzi.1).le
        linarith [hzi.2, hzt.2]
    have hdisj_G_Bmid : ∀ (i : Fin (m + 1)) (j : Fin m), Disjoint (G i) (Bmid j) := fun i j ↦
      Set.disjoint_left.mpr fun z hzi hzj ↦ by
        by_cases h : i ≤ j.castSucc
        · have hle : f i (Fin.init z) ≤ f j.castSucc (Fin.init z) := by
            rcases eq_or_lt_of_le h with rfl | hlt
            · exact le_rfl
            · exact (hord hlt _ hzi.1).le
          linarith [hzi.2, hzj.2.1]
        · have hle : f j.succ (Fin.init z) ≤ f i (Fin.init z) := by
            have hge : j.succ ≤ i := by
              change j.1 + 1 ≤ i.1
              have : ¬ i.1 ≤ j.1 := h
              omega
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact le_rfl
            · exact (hord hlt _ hzi.1).le
          linarith [hzi.2, hzj.2.2]
    have hdisj_B0_Btop : Disjoint B₀ Btop := Set.disjoint_left.mpr fun z hz0 hzt ↦ by
      have hle : f 0 (Fin.init z) ≤ f (Fin.last m) (Fin.init z) := by
        rcases eq_or_lt_of_le (Fin.zero_le (Fin.last m)) with h0 | hlt
        · rw [← h0]
        · exact (hord hlt _ hz0.1).le
      linarith [hz0.2, hzt.2]
    have hdisj_B0_Bmid : ∀ j : Fin m, Disjoint B₀ (Bmid j) := fun j ↦
      Set.disjoint_left.mpr fun z hz0 hzj ↦ by
        have hle : f 0 (Fin.init z) ≤ f j.castSucc (Fin.init z) := by
          rcases eq_or_lt_of_le (Fin.zero_le j.castSucc) with h0 | hlt
          · rw [← h0]
          · exact (hord hlt _ hz0.1).le
        linarith [hz0.2, hzj.2.1]
    have hdisj_Btop_Bmid : ∀ j : Fin m, Disjoint Btop (Bmid j) := fun j ↦
      Set.disjoint_left.mpr fun z hzt hzj ↦ by
        have hle : f j.succ (Fin.init z) ≤ f (Fin.last m) (Fin.init z) := by
          rcases eq_or_lt_of_le (Fin.le_last j.succ) with h0 | hlt
          · rw [h0]
          · exact (hord hlt _ hzt.1).le
        linarith [hzt.2, hzj.2.2]
    have hdisj_Bmid : ∀ i j : Fin m, i ≠ j → Disjoint (Bmid i) (Bmid j) := fun i j hij ↦
      Set.disjoint_left.mpr fun z hzi hzj ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hle : f i.succ (Fin.init z) ≤ f j.castSucc (Fin.init z) := by
            have hle' : i.succ ≤ j.castSucc := by change i.1 + 1 ≤ j.1; omega
            rcases eq_or_lt_of_le hle' with h0 | hlt'
            · rw [h0]
            · exact (hord hlt' _ hzi.1).le
          linarith [hzi.2.2, hzj.2.1]
        · have hle : f j.succ (Fin.init z) ≤ f i.castSucc (Fin.init z) := by
            have hle' : j.succ ≤ i.castSucc := by change j.1 + 1 ≤ i.1; omega
            rcases eq_or_lt_of_le hle' with h0 | hlt'
            · rw [h0]
            · exact (hord hlt' _ hzi.1).le
          linarith [hzj.2.2, hzi.2.1]
    have hdisj_pieces : ∀ a b, pieces a = pieces b ∨ Disjoint (pieces a) (pieces b) := by
      intro a b
      refine Fin.addCases (fun a1 ↦ Fin.addCases (fun b1 ↦ ?_) (fun b2 ↦ ?_) b)
        (fun a2 ↦ Fin.addCases (fun b1 ↦ ?_) (fun b2 ↦ ?_) b) a
      · refine Fin.addCases (fun a11 ↦ Fin.addCases (fun b11 ↦ ?_) (fun b12 ↦ ?_) b1)
          (fun a12 ↦ Fin.addCases (fun b11 ↦ ?_) (fun b12 ↦ ?_) b1) a1
        · refine Fin.addCases (fun a111 ↦ Fin.addCases (fun b111 ↦ ?_) (fun b112 ↦ ?_) b11)
            (fun a112 ↦ Fin.addCases (fun b111 ↦ ?_) (fun b112 ↦ ?_) b11) a11
          · simp only [pieces, Fin.addCases_left]
            by_cases h : a111 = b111
            · exact Or.inl (by subst h; rfl)
            · exact Or.inr (hdisj_G a111 b111 h)
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_G_B0 a111)
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_G_B0 b111).symm
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inl trivial
        · refine Fin.addCases (fun a111 ↦ ?_) (fun a112 ↦ ?_) a11
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_G_Btop a111)
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr hdisj_B0_Btop
        · refine Fin.addCases (fun b111 ↦ ?_) (fun b112 ↦ ?_) b11
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_G_Btop b111).symm
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr hdisj_B0_Btop.symm
        · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
          exact Or.inl trivial
      · refine Fin.addCases (fun a11 ↦ ?_) (fun a12 ↦ ?_) a1
        · refine Fin.addCases (fun a111 ↦ ?_) (fun a112 ↦ ?_) a11
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_G_Bmid a111 b2)
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_B0_Bmid b2)
        · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
          exact Or.inr (hdisj_Btop_Bmid b2)
      · refine Fin.addCases (fun b11 ↦ ?_) (fun b12 ↦ ?_) b1
        · refine Fin.addCases (fun b111 ↦ ?_) (fun b112 ↦ ?_) b11
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_G_Bmid b111 a2).symm
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            exact Or.inr (hdisj_B0_Bmid a2).symm
        · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
          exact Or.inr (hdisj_Btop_Bmid a2).symm
      · simp only [pieces, Fin.addCases_right]
        by_cases h : a2 = b2
        · exact Or.inl (by subst h; rfl)
        · exact Or.inr (hdisj_Bmid a2 b2 h)
    refine ⟨𝒞, ?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hC
      refine Fin.addCases (fun a1 ↦ ?_) (fun a2 ↦ ?_) idx
      · refine Fin.addCases (fun a11 ↦ ?_) (fun a12 ↦ ?_) a1
        · refine Fin.addCases (fun a111 ↦ ?_) (fun a112 ↦ ?_) a11
          · simpa only [pieces, Fin.addCases_left] using ⟨.graph τ, hcell_G a111⟩
          · simpa only [pieces, Fin.addCases_left, Fin.addCases_right] using ⟨.band τ, hcell_B0⟩
        · simpa only [pieces, Fin.addCases_left, Fin.addCases_right] using ⟨.band τ, hcell_Btop⟩
      · simpa only [pieces, Fin.addCases_right] using ⟨.band τ, hcell_Bmid a2⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hC₂
      exact (hdisj_pieces a b).resolve_left hne
    · ext z
      simp only [Set.mem_iUnion, exists_prop, 𝒞, Finset.mem_image, Finset.mem_univ, true_and,
        mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨idx, rfl⟩, hz⟩
        revert hz
        refine Fin.addCases (fun a1 ↦ ?_) (fun a2 ↦ ?_) idx
        · refine Fin.addCases (fun a11 ↦ ?_) (fun a12 ↦ ?_) a1
          · refine Fin.addCases (fun a111 ↦ ?_) (fun a112 ↦ ?_) a11
            · intro hz; simp only [pieces, Fin.addCases_left] at hz; exact hz.1
            · intro hz
              simp only [pieces, Fin.addCases_left, Fin.addCases_right] at hz
              exact hz.1
          · intro hz
            simp only [pieces, Fin.addCases_left, Fin.addCases_right] at hz
            exact hz.1
        · intro hz; simp only [pieces, Fin.addCases_right] at hz; exact hz.1
      · intro hzB
        by_cases hlt0 : z (Fin.last n) < f 0 (Fin.init z)
        · exact ⟨B₀, ⟨Fin.castAdd m (Fin.castAdd 1 (Fin.natAdd (m + 1) (0 : Fin 1))), by
            simp [pieces, Fin.addCases_left, Fin.addCases_right]⟩, hzB, hlt0⟩
        · by_cases hgt : f (Fin.last m) (Fin.init z) < z (Fin.last n)
          · exact ⟨Btop, ⟨Fin.castAdd m (Fin.natAdd ((m + 1) + 1) (0 : Fin 1)), by
              simp [pieces, Fin.addCases_left, Fin.addCases_right]⟩, hzB, hgt⟩
          · by_cases heq : ∃ i : Fin (m + 1), z (Fin.last n) = f i (Fin.init z)
            · obtain ⟨i, hi⟩ := heq
              exact ⟨G i, ⟨Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 i)), by
                simp [pieces, Fin.addCases_left]⟩, hzB, hi⟩
            · push Not at hlt0 hgt heq
              have hlt_last : z (Fin.last n) < f (Fin.last m) (Fin.init z) :=
                lt_of_le_of_ne hgt (heq (Fin.last m))
              let S : Finset (Fin (m + 1)) :=
                Finset.univ.filter fun i ↦ f i (Fin.init z) < z (Fin.last n)
              have hS0 : (0 : Fin (m + 1)) ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hlt0 (heq 0).symm⟩
              let imax : Fin (m + 1) := S.max' ⟨0, hS0⟩
              have himax_lt : f imax (Fin.init z) < z (Fin.last n) :=
                (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, hS0⟩)).2
              have himax_ne : imax ≠ Fin.last m := fun h ↦ by
                rw [h] at himax_lt; linarith
              have himax_lt_m : imax.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp imax.2)
                fun h ↦ himax_ne (Fin.ext h)
              let j : Fin m := ⟨imax.1, himax_lt_m⟩
              have hj_cast : j.castSucc = imax := Fin.ext rfl
              have hj_succ : z (Fin.last n) < f j.succ (Fin.init z) := by
                by_contra hle
                push Not at hle
                have hstrict : f j.succ (Fin.init z) < z (Fin.last n) :=
                  lt_of_le_of_ne hle (heq j.succ).symm
                have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict⟩
                have hle_max := Finset.le_max' S j.succ hmem
                have : j.1 + 1 ≤ j.1 := hle_max
                omega
              refine ⟨Bmid j, ⟨Fin.natAdd ((m + 1) + 1 + 1) j, by simp [pieces]⟩, hzB, ?_, hj_succ⟩
              rw [hj_cast]; exact himax_lt
    · intro C hC
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hC
      refine Fin.addCases (fun a1 ↦ ?_) (fun a2 ↦ ?_) idx
      · refine Fin.addCases (fun a11 ↦ ?_) (fun a12 ↦ ?_) a1
        · refine Fin.addCases (fun a111 ↦ ?_) (fun a112 ↦ ?_) a11
          · simp only [pieces, Fin.addCases_left]; exact Or.inl ⟨a111, rfl⟩
          · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
            refine Or.inr fun x hx ↦ ⟨?_, fun i hmem ↦
              Set.disjoint_left.mp (hdisj_G_B0 i) (by simp [G, hx]) hmem⟩
            have hEq : {y : ℝ | Fin.snoc x y ∈ B₀} = Set.Iio (f 0 x) := by
              ext y; simp [B₀, hx]
            rw [hEq]; exact isPreconnected_Iio
        · simp only [pieces, Fin.addCases_left, Fin.addCases_right]
          refine Or.inr fun x hx ↦ ⟨?_, fun i hmem ↦
            Set.disjoint_left.mp (hdisj_G_Btop i) (by simp [G, hx]) hmem⟩
          have hEq : {y : ℝ | Fin.snoc x y ∈ Btop} = Set.Ioi (f (Fin.last m) x) := by
            ext y; simp [Btop, hx]
          rw [hEq]; exact isPreconnected_Ioi
      · simp only [pieces, Fin.addCases_right]
        refine Or.inr fun x hx ↦ ⟨?_, fun i hmem ↦
          Set.disjoint_left.mp (hdisj_G_Bmid i a2) (by simp [G, hx]) hmem⟩
        have hEq : {y : ℝ | Fin.snoc x y ∈ Bmid a2} =
            Set.Ioo (f a2.castSucc x) (f a2.succ x) := by
          ext y; simp [Bmid, hx]
        rw [hEq]; exact isPreconnected_Ioo

end IsSmoothCell

end OMinimalStructure

end Real
