/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/SmoothCell.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/SmoothCell.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.CellDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth (`C¹`/`C²`) Cell Decomposition

This module upgrades the `C⁰` Cell Decomposition Theorem (`CellDecomposition`) to `C¹` and `C²`
cell decompositions for arbitrary geometric o-minimal structures `D : Real.OMinimalStructure`:

1. **Cell-type uniqueness and fiber partial derivatives**:
   - `IsSmoothCell.eq_type`: the `CellType` of a smooth cell is uniquely determined by the set.
   - `IsDefinableFun.partialDeriv_right`: partial derivatives along fiber coordinates on sets with
     open fibers are definable.
2. **Generic `C¹`/`C²` smoothness on open definable sets**:
   - `exists_contDiffOn_one_open_subset`, `exists_open_dense_contDiffOn`: every `D`-definable
     function on an open definable set is `C^k` (`k ≤ 2`) on an open definable dense subset.
3. **Smooth (`C^k`, `k ≤ 2`) Cell Decomposition Theorem**:
   - `exists_cellPartition_smooth_on_cell`, `exists_cellPartition_smooth_fin`,
     `exists_cellPartition_smooth`: finite `C^k` cell partitions compatible with finite families
     of definable sets and making finitely many definable functions `C^k` cell functions.
-/

@[expose] public section

open Set Filter Topology

namespace Real

namespace OMinimalStructure

/-! ### Cell-Type Uniqueness and Fiber Partial Derivatives -/

private lemma init_image_eq_of_isSmoothCell {n : ℕ}
    {B : Set (Fin n → ℝ)} {C : Set (Fin (n + 1) → ℝ)}
    (h1 : ∀ z ∈ C, Fin.init z ∈ B) (h2 : ∀ x ∈ B, ∃ y : ℝ, Fin.snoc x y ∈ C) :
    Fin.init '' C = B := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact h1 z hz
  · intro hx; obtain ⟨y, hy⟩ := h2 x hx; exact ⟨Fin.snoc x y, hy, by simp⟩

private lemma exists_two_in_fiber_of_band {D : OMinimalStructure} {k n : ℕ} {τ : CellType n}
    {C : Set (Fin (n + 1) → ℝ)} (hC : D.IsSmoothCell k (.band τ) C) :
    ∀ x ∈ Fin.init '' C, ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧ Fin.snoc x y₁ ∈ C ∧ Fin.snoc x y₂ ∈ C := by
  cases hC with
  | @bandOpen _ _ B hB =>
    intro x hx
    have hxB : x ∈ B := by obtain ⟨z, hz, rfl⟩ := hx; exact hz
    exact ⟨0, 1, zero_ne_one, by simpa using hxB, by simpa using hxB⟩
  | @bandLower _ _ B f hB hf =>
    intro x hx
    have hxB : x ∈ B := by obtain ⟨z, hz, rfl⟩ := hx; exact hz.1
    refine ⟨f x + 1, f x + 2, by linarith, ?_, ?_⟩
    · simp [hxB]
    · simp [hxB]
  | @bandUpper _ _ B g hB hg =>
    intro x hx
    have hxB : x ∈ B := by obtain ⟨z, hz, rfl⟩ := hx; exact hz.1
    refine ⟨g x - 1, g x - 2, by linarith, ?_, ?_⟩
    · simp [hxB]
    · simp [hxB]
  | @bandBounded _ _ B f g hB hf hg hlt =>
    intro x hx
    have hxB : x ∈ B := by obtain ⟨z, hz, rfl⟩ := hx; exact hz.1
    have hfg : f x < g x := hlt x hxB
    refine ⟨(2 * f x + g x) / 3, (f x + 2 * g x) / 3, by linarith, ?_, ?_⟩
    · simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨hxB, by linarith, by linarith⟩
    · simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨hxB, by linarith, by linarith⟩

private lemma fiber_subsingleton_of_graph {D : OMinimalStructure} {k n : ℕ} {τ : CellType n}
    {C : Set (Fin (n + 1) → ℝ)} (hC : D.IsSmoothCell k (.graph τ) C) :
    ∀ (x : Fin n → ℝ) (y₁ y₂ : ℝ), Fin.snoc x y₁ ∈ C → Fin.snoc x y₂ ∈ C → y₁ = y₂ := by
  cases hC with
  | @graph _ _ B f hB hf =>
    intro x y₁ y₂ h1 h2
    have h1' : y₁ = f x := by simpa using h1.2
    have h2' : y₂ = f x := by simpa using h2.2
    exact h1'.trans h2'.symm

private lemma init_cell_of_isSmoothCell {D : OMinimalStructure} {k n : ℕ}
    {σ : CellType (n + 1)} {C : Set (Fin (n + 1) → ℝ)} (hC : D.IsSmoothCell k σ C) :
    match σ with
    | .graph τ => D.IsSmoothCell k τ (Fin.init '' C)
    | .band τ => D.IsSmoothCell k τ (Fin.init '' C) := by
  cases hC with
  | @graph _ τ B f hB hf =>
    have hEq : Fin.init ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} = B :=
      init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1)
        (fun x hx ↦ ⟨f x, by simp [hx]⟩)
    exact hB.of_eq hEq.symm
  | @bandOpen _ τ B hB =>
    have hEq : Fin.init '' {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} = B :=
      init_image_eq_of_isSmoothCell (fun _ hz ↦ hz) (fun x hx ↦ ⟨0, by simpa using hx⟩)
    exact hB.of_eq hEq.symm
  | @bandLower _ τ B f hB hf =>
    have hEq : Fin.init ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} = B :=
      init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨f x + 1, by simp [hx]⟩)
    exact hB.of_eq hEq.symm
  | @bandUpper _ τ B g hB hg =>
    have hEq : Fin.init ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) < g (Fin.init z)} = B :=
      init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨g x - 1, by simp [hx]⟩)
    exact hB.of_eq hEq.symm
  | @bandBounded _ τ B f g hB hf hg hlt =>
    have hEq : Fin.init '' {z : Fin (n + 1) → ℝ |
        Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)} = B :=
      init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1)
        (fun x hx ↦ ⟨(f x + g x) / 2, by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hx, by linarith [hlt x hx], by linarith [hlt x hx]⟩⟩)
    exact hB.of_eq hEq.symm

/-- The `CellType` of a smooth cell is uniquely determined by the underlying set `C`,
independently of smoothness order. -/
theorem IsSmoothCell.eq_type {D : OMinimalStructure} {k₁ k₂ n : ℕ}
    {τ₁ τ₂ : CellType n} {C : Set (Fin n → ℝ)}
    (h₁ : D.IsSmoothCell k₁ τ₁ C) (h₂ : D.IsSmoothCell k₂ τ₂ C) : τ₁ = τ₂ := by
  induction n with
  | zero =>
    cases τ₁; cases τ₂; rfl
  | succ n ih =>
    cases τ₁ with
    | graph σ₁ =>
      cases τ₂ with
      | graph σ₂ =>
        exact congrArg CellType.graph
          (ih (init_cell_of_isSmoothCell h₁) (init_cell_of_isSmoothCell h₂))
      | band σ₂ =>
        exfalso
        obtain ⟨z, hz⟩ := h₁.nonempty
        obtain ⟨y₁, y₂, hne, hy₁, hy₂⟩ := exists_two_in_fiber_of_band h₂ (Fin.init z) ⟨z, hz, rfl⟩
        exact hne (fiber_subsingleton_of_graph h₁ (Fin.init z) y₁ y₂ hy₁ hy₂)
    | band σ₁ =>
      cases τ₂ with
      | graph σ₂ =>
        exfalso
        obtain ⟨z, hz⟩ := h₁.nonempty
        obtain ⟨y₁, y₂, hne, hy₁, hy₂⟩ := exists_two_in_fiber_of_band h₁ (Fin.init z) ⟨z, hz, rfl⟩
        exact hne (fiber_subsingleton_of_graph h₂ (Fin.init z) y₁ y₂ hy₁ hy₂)
      | band σ₂ =>
        exact congrArg CellType.band
          (ih (init_cell_of_isSmoothCell h₁) (init_cell_of_isSmoothCell h₂))

/-- Partial derivative along a right fiber coordinate `Fin.natAdd p j` of a definable function on a
definable set `V ⊆ Fin (p + m) → ℝ` whose right fibers are open is definable on `V`. -/
theorem IsDefinableFun.partialDeriv_right {D : OMinimalStructure} {p m : ℕ}
    {V : Set (Fin (p + m) → ℝ)} {f : (Fin (p + m) → ℝ) → ℝ}
    (hVo : ∀ w : Fin p → ℝ, IsOpen {u : Fin m → ℝ | Fin.append w u ∈ V})
    (hf : D.IsDefinableFun V f) (j : Fin m)
    (hdiff : ∀ z ∈ V, DifferentiableAt ℝ
      (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p j) t)) (z (Fin.natAdd p j))) :
    D.IsDefinableFun V (OMinimalStructure.partialDeriv (Fin.natAdd p j) f) := by
  classical
  let fext : (Fin (p + m) → ℝ) → ℝ := fun z ↦ if z ∈ V then f z else 0
  have hfext : D.IsDefinableFun Set.univ fext := by
    have hV : D.IsDefinable V := hf.definable_domain
    have hcov : V ∪ Vᶜ = Set.univ := Set.union_compl_self V
    rw [← hcov]
    exact IsDefinableFun.glue hf (IsDefinableFun.const hV.compl 0)
      (fun z hz ↦ by simp [fext, hz]) (fun z hz ↦ by simp [fext, hz.2])
  have hev : ∀ z ∈ V,
      (fun t : ℝ ↦ fext (Function.update z (Fin.natAdd p j) t)) =ᶠ[𝓝 (z (Fin.natAdd p j))]
      (fun t : ℝ ↦ f (Function.update z (Fin.natAdd p j) t)) := by
    intro z hzV
    let w : Fin p → ℝ := splitLeft (p := p) (n := m) z
    let u : Fin m → ℝ := splitRight (p := p) (n := m) z
    have hzwu : Fin.append w u = z := append_splitLeft_splitRight z
    have huV : u ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V} := by simpa [hzwu] using hzV
    have hcont : Continuous (fun t : ℝ ↦ Function.update u j t) :=
      continuous_pi fun i ↦ by
        by_cases h : i = j
        · subst h; simpa using continuous_id'
        · simp only [Function.update_of_ne h]; exact continuous_const
    have hnhds : {t : ℝ | Function.update u j t ∈ {u' : Fin m → ℝ | Fin.append w u' ∈ V}} ∈
        𝓝 (z (Fin.natAdd p j)) := by
      have h0 : Function.update u j (z (Fin.natAdd p j)) = u := by
        have hzj : z (Fin.natAdd p j) = u j := by
          rw [← hzwu]; simp [Fin.append_right]
        rw [hzj, Function.update_eq_self]
      exact hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact (hVo w).mem_nhds huV)
    filter_upwards [hnhds] with t ht
    have hupd : Function.update z (Fin.natAdd p j) t = Fin.append w (Function.update u j t) := by
      rw [← hzwu]
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · have hne : Fin.castAdd m i ≠ Fin.natAdd p j := by
          intro heq
          have h1 := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
          omega
        simp [Function.update_of_ne hne, Fin.append_left]
      · by_cases hi : i = j
        · subst hi; simp [Fin.append_right]
        · have hne : Fin.natAdd p i ≠ Fin.natAdd p j := by
            intro h
            apply hi
            apply Fin.ext
            have h1 := congrArg Fin.val h
            simp only [Fin.val_natAdd] at h1
            omega
          simp [Function.update_of_ne hne, Function.update_of_ne hi, Fin.append_right]
    have htV : Function.update z (Fin.natAdd p j) t ∈ V := by rw [hupd]; exact ht
    simp [fext, htV]
  have hpd_ext := IsDefinableFun.partialDeriv isOpen_univ hfext (Fin.natAdd p j)
  have hsub : V ⊆ {z : Fin (p + m) → ℝ | z ∈ Set.univ ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ fext (Function.update z (Fin.natAdd p j) t))
        (z (Fin.natAdd p j))} := fun z hz ↦
    ⟨Set.mem_univ _, (hdiff z hz).congr_of_eventuallyEq (hev z hz)⟩
  refine (hpd_ext.restrict hf.definable_domain hsub).congr fun z hz ↦ ?_
  exact (hev z hz).deriv_eq

/-! ### Generic `C¹`/`C²` Smoothness on Open Definable Sets -/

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

private lemma hasDerivAt_update_single {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  classical
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases h : j = i
  · subst h
    simpa using hasDerivAt_id' (x j)
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const (x i) (x j)

private lemma partialDeriv_and_continuousOn_of_contDiffOn_one {n : ℕ} {W : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hWo : IsOpen W) (hf : ContDiffOn ℝ 1 f W) (i : Fin n) :
    (∀ x ∈ W, DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)) ∧
    ContinuousOn (partialDeriv i f) W := by
  have hfd : ∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x := fun x hx ↦
    ((hf.contDiffAt (hWo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hpd : ∀ x ∈ W, HasDerivAt (fun t : ℝ ↦ f (Function.update x i t))
      (fderiv ℝ f x (Pi.single i (1 : ℝ))) (x i) := fun x hx ↦ by
    have hfd' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact hfd x hx
    exact hfd'.comp_hasDerivAt (x i) (hasDerivAt_update_single x i)
  refine ⟨fun x hx ↦ (hpd x hx).differentiableAt, ?_⟩
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) W :=
    (hf.continuousOn_fderivWithin hWo.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hWo hx).symm
  have heval : ContinuousOn (fun x ↦ fderiv ℝ f x (Pi.single i (1 : ℝ))) W :=
    hfderiv_cont.clm_apply continuousOn_const
  exact heval.congr fun x hx ↦ (hpd x hx).deriv

/-- **Generic `C¹` Smoothness**: every `D`-definable function on a nonempty open definable set
`U ⊆ Fin n → ℝ` is `C¹` on some nonempty open definable subset `W ⊆ U`. -/
theorem exists_contDiffOn_one_open_subset {D : OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hf : D.IsDefinableFun U f) :
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ W.Nonempty ∧ D.IsDefinable W ∧ W ⊆ U ∧
      ContDiffOn ℝ 1 f W := by
  classical
  let S : Fin n → Set (Fin n → ℝ) := fun i ↦
    {x | x ∈ U ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)}
  have hS_def : ∀ i : Fin n, D.IsDefinable (S i) := fun i ↦
    IsDefinable.differentiableAt_partial hUo hf i
  have hpd_def : ∀ i : Fin n, D.IsDefinableFun (S i) (partialDeriv i f) := fun i ↦
    IsDefinableFun.partialDeriv hUo hf i
  obtain ⟨𝒟, h𝒟, hcompatU, hcompatS, hcontS⟩ :=
    exists_cellPartition_continuous_fin {U} (fun A hA ↦ by
      rw [Finset.mem_singleton.mp hA]; exact hf.definable_domain)
      S (fun i ↦ partialDeriv i f) hpd_def
  obtain ⟨W, hW𝒟, τ, hWcell, hWdim, hWU⟩ := h𝒟.exists_open_cell_subset_of_isOpen hUo hUne
    fun C hC ↦ hcompatU C hC U (Finset.mem_singleton_self U)
  have hWo : IsOpen W := hWcell.isOpen_of_dim_eq hWdim
  have hWS : ∀ i : Fin n, W ⊆ S i := fun i ↦ by
    rcases hcompatS W hW𝒟 i with hsub | hdisj
    · exact hsub
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hWcell.nonempty
      obtain ⟨a, b, hab, hx₀box, hboxW, _⟩ := exists_box_subset_of_isOpen (D := D) hWo hx₀
      let I : Set (Fin 1 → ℝ) := {v | a i < v 0 ∧ v 0 < b i}
      have hIo : IsOpen I :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const)
      have hI_def : D.IsDefinable I :=
        (IsDefinable.const_lt_coord D (a i) (0 : Fin 1)).inter
          (IsDefinable.coord_lt_const D (0 : Fin 1) (b i))
      let g : ℝ → ℝ := fun t ↦ f (Function.update x₀ i t)
      have hg_def : D.IsDefinableFun I (fun v : Fin 1 → ℝ ↦ g (v 0)) := by
        have hmap : D.IsDefinableMap I (fun v : Fin 1 → ℝ ↦ Function.update x₀ i (v 0)) := by
          refine ⟨hI_def, fun j ↦ ?_⟩
          by_cases hji : j = i
          · subst hji; exact (IsDefinableFun.proj hI_def 0).congr fun v _ ↦ by simp
          · exact (IsDefinableFun.const hI_def (x₀ j)).congr fun v _ ↦ by
              simp [Function.update_of_ne hji]
        refine hf.comp_map hmap fun v hv ↦ hWU (hboxW fun j _ ↦ ?_)
        by_cases hji : j = i
        · subst hji; simpa [I] using hv
        · simpa [Function.update_of_ne hji] using hx₀box j (Set.mem_univ _)
      have hfin_nd : {t : ℝ | ![t] ∈ I ∧ ¬ DifferentiableAt ℝ g t}.Finite :=
        finite_not_differentiableAt_of_isDefinableFun hIo hg_def
      obtain ⟨t, htIoo, ht_diff⟩ := ((Set.Ioo_infinite (hab i)).sdiff hfin_nd).nonempty
      have ht_d : DifferentiableAt ℝ g t := by
        by_contra hnd; exact ht_diff ⟨htIoo, hnd⟩
      have hupdW : Function.update x₀ i t ∈ W := by
        refine hboxW fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simpa using htIoo
        · simpa [Function.update_of_ne hji] using hx₀box j (Set.mem_univ _)
      have hupdS : Function.update x₀ i t ∈ S i := by
        refine ⟨hWU hupdW, ?_⟩
        have hEq : (fun s : ℝ ↦ f (Function.update (Function.update x₀ i t) i s)) = g := by
          ext s; simp [g]
        rw [hEq, Function.update_self]
        exact ht_d
      exact Set.disjoint_left.mp hdisj hupdW hupdS
  have hWcd : ContDiffOn ℝ 1 f W :=
    contDiffOn_one_of_continuousOn_partialDeriv hWo
      (fun x hx i ↦ (hWS i hx).2.hasDerivAt)
      (fun i ↦ hcontS W hW𝒟 i (hWS i))
  exact ⟨W, hWo, hWcell.nonempty, hWcell.isDefinable, hWU, hWcd⟩

private lemma interior_sdiff_inter_eq_empty {α : Type*} [TopologicalSpace α]
    {V U₁ U₂ : Set α} (hU₁o : IsOpen U₁)
    (h1 : interior (V \ U₁) = ∅) (h2 : interior (V \ U₂) = ∅) :
    interior (V \ (U₁ ∩ U₂)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  let O : Set α := interior (V \ (U₁ ∩ U₂))
  have hOo : IsOpen O := isOpen_interior
  have hOne : O.Nonempty := ⟨x, hx⟩
  have hOU₁ : (O ∩ U₁).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : O ⊆ V \ U₁ := fun y hy ↦
      ⟨(interior_subset hy).1, fun hyU₁ ↦ Set.notMem_empty y (hemp ▸ ⟨hy, hyU₁⟩)⟩
    have hx' : x ∈ interior (V \ U₁) := interior_maximal hsub hOo hx
    rw [h1] at hx'
    exact hx'
  obtain ⟨y, hyO, hyU₁⟩ := hOU₁
  have hsub2 : O ∩ U₁ ⊆ V \ U₂ := fun z ⟨hzO, hzU₁⟩ ↦
    ⟨(interior_subset hzO).1, fun hzU₂ ↦ (interior_subset hzO).2 ⟨hzU₁, hzU₂⟩⟩
  have hy' : y ∈ interior (V \ U₂) := interior_maximal hsub2 (hOo.inter hU₁o) ⟨hyO, hyU₁⟩
  rw [h2] at hy'
  exact hy'

private lemma interior_sdiff_iInter_fin_eq_empty {α : Type*} [TopologicalSpace α]
    {d : ℕ} {V : Set α} {U : Fin d → Set α}
    (hUo : ∀ i : Fin d, IsOpen (U i))
    (hnd : ∀ i : Fin d, interior (V \ U i) = ∅) :
    interior (V \ (V ∩ ⋂ i : Fin d, U i)) = ∅ := by
  induction d with
  | zero =>
    have hEq : V \ (V ∩ ⋂ i : Fin 0, U i) = ∅ := by ext x; simp
    rw [hEq, interior_empty]
  | succ d ih =>
    let W₀ : Set α := V ∩ ⋂ i : Fin d, U i.castSucc
    have hW₀o : IsOpen (⋂ i : Fin d, U i.castSucc) := isOpen_iInter_of_finite fun i ↦ hUo _
    have h1 : interior (V \ W₀) = ∅ := ih (fun i ↦ hUo i.castSucc) (fun i ↦ hnd i.castSucc)
    have hEq : V \ (V ∩ ⋂ i : Fin (d + 1), U i) = V \ ((⋂ i : Fin d, U i.castSucc) ∩ U (Fin.last d))
        := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ']
      tauto
    have h1' : interior (V \ ⋂ i : Fin d, U i.castSucc) = ∅ := by
      have hEq1 : V \ W₀ = V \ ⋂ i : Fin d, U i.castSucc := by ext x; simp [W₀]
      rwa [← hEq1]
    rw [hEq]
    exact interior_sdiff_inter_eq_empty hW₀o h1' (hnd (Fin.last d))

private lemma exists_open_dense_contDiffOn_one {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hVo : IsOpen V) (hf : D.IsDefinableFun V f) :
    ∃ W : Set (Fin d → ℝ), IsOpen W ∧ D.IsDefinable W ∧ W ⊆ V ∧
      ContDiffOn ℝ 1 f W ∧ interior (V \ W) = ∅ := by
  let S : Fin d → Set (Fin d → ℝ) := fun i ↦
    {x | x ∈ V ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)}
  let U : Fin d → Set (Fin d → ℝ) := fun i ↦ interior (S i)
  have hUo : ∀ i : Fin d, IsOpen (U i) := fun _ ↦ isOpen_interior
  have hU_def : ∀ i : Fin d, D.IsDefinable (U i) := fun i ↦
    (IsDefinable.differentiableAt_partial hVo hf i).interior
  have hpd_U : ∀ i : Fin d, D.IsDefinableFun (U i) (partialDeriv i f) := fun i ↦
    (IsDefinableFun.partialDeriv hVo hf i).restrict (hU_def i) interior_subset
  let G : Fin d → Set (Fin d → ℝ) := fun i ↦
    interior {x | x ∈ U i ∧ ContinuousAt (partialDeriv i f) x}
  have hGo : ∀ i : Fin d, IsOpen (G i) := fun _ ↦ isOpen_interior
  have hG_def : ∀ i : Fin d, D.IsDefinable (G i) := fun i ↦
    (IsDefinable.continuousAt_of_isOpen (hUo i) (hpd_U i)).interior
  let W : Set (Fin d → ℝ) := V ∩ ⋂ i : Fin d, G i
  have hWo : IsOpen W := hVo.inter (isOpen_iInter_of_finite hGo)
  have hW_def : D.IsDefinable W := hf.definable_domain.inter (IsDefinable.iInter_fin hG_def)
  have hWV : W ⊆ V := Set.inter_subset_left
  have hWcd : ContDiffOn ℝ 1 f W := by
    refine contDiffOn_one_of_continuousOn_partialDeriv (g := fun i ↦ partialDeriv i f) hWo
      (fun x hx i ↦ ?_) (fun i x hx ↦ ?_)
    · have hxGi : x ∈ G i := (Set.mem_iInter.mp hx.2) i
      exact (interior_subset (interior_subset hxGi).1).2.hasDerivAt
    · have hxGi : x ∈ G i := (Set.mem_iInter.mp hx.2) i
      exact (interior_subset hxGi).2.continuousWithinAt
  have hWint : interior (V \ W) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    obtain ⟨a, b, hab, hx₀box, hboxE, hbox_def⟩ :=
      exists_box_subset_of_isOpen (D := D) isOpen_interior hx₀
    let Box : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
    have hBoxo : IsOpen Box := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hBoxV : Box ⊆ V := fun x hx ↦ (interior_subset (hboxE hx)).1
    obtain ⟨W', hW'o, ⟨x₁, hx₁⟩, _, hW'Box, hW'cd⟩ :=
      exists_contDiffOn_one_open_subset hBoxo ⟨x₀, hx₀box⟩ (hf.restrict hbox_def hBoxV)
    have hW'W : W' ⊆ W := by
      refine Set.subset_inter (hW'Box.trans hBoxV) (Set.subset_iInter fun i ↦ ?_)
      obtain ⟨hdiff, hcont⟩ := partialDeriv_and_continuousOn_of_contDiffOn_one hW'o hW'cd i
      have hW'Ui : W' ⊆ U i := interior_maximal
        (fun x hx ↦ ⟨hBoxV (hW'Box hx), hdiff x hx⟩) hW'o
      exact interior_maximal
        (fun x hx ↦ ⟨hW'Ui hx, (hcont x hx).continuousAt (hW'o.mem_nhds hx)⟩) hW'o
    exact (interior_subset (hboxE (hW'Box hx₁))).2 (hW'W hx₁)
  exact ⟨W, hWo, hW_def, hWV, hWcd, hWint⟩

/-- **Dense `C^k` Smoothness (`k ≤ 2`)**: for any `k ≤ 2` and any `D`-definable function `f` on an
open definable set `V ⊆ Fin d → ℝ`, there exists an open definable subset `W ⊆ V` such that
`ContDiffOn ℝ k f W` and `interior (V \ W) = ∅`. -/
theorem exists_open_dense_contDiffOn {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hVo : IsOpen V) (hf : D.IsDefinableFun V f) {k : ℕ} (hk : k ≤ 2) :
    ∃ W : Set (Fin d → ℝ), IsOpen W ∧ D.IsDefinable W ∧ W ⊆ V ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) f W ∧ interior (V \ W) = ∅ := by
  match k with
  | 0 =>
    let W : Set (Fin d → ℝ) := interior {x | x ∈ V ∧ ContinuousAt f x}
    have hWo : IsOpen W := isOpen_interior
    have hW_def : D.IsDefinable W := (IsDefinable.continuousAt_of_isOpen hVo hf).interior
    have hWV : W ⊆ V := fun x hx ↦ (interior_subset hx).1
    have hWcd : ContDiffOn ℝ (0 : ℕ) f W := by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx ↦ (interior_subset hx).2.continuousWithinAt
    have hWint : interior (V \ W) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x₀ hx₀
      obtain ⟨a, b, hab, hx₀box, hboxE, hbox_def⟩ :=
        exists_box_subset_of_isOpen (D := D) isOpen_interior hx₀
      let Box : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
      have hBoxo : IsOpen Box := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      have hBoxV : Box ⊆ V := fun x hx ↦ (interior_subset (hboxE hx)).1
      obtain ⟨W', hW'o, ⟨x₁, hx₁⟩, _, hW'Box, hW'cont⟩ :=
        exists_continuousOn_open_subset hBoxo ⟨x₀, hx₀box⟩ (hf.restrict hbox_def hBoxV)
      have hW'W : W' ⊆ W := interior_maximal
        (fun x hx ↦ ⟨hBoxV (hW'Box hx), (hW'cont x hx).continuousAt (hW'o.mem_nhds hx)⟩) hW'o
      exact (interior_subset (hboxE (hW'Box hx₁))).2 (hW'W hx₁)
    exact ⟨W, hWo, hW_def, hWV, hWcd, hWint⟩
  | 1 =>
    simpa only [Nat.cast_one] using exists_open_dense_contDiffOn_one hVo hf
  | 2 =>
    obtain ⟨W₁, hW₁o, hW₁_def, hW₁V, hW₁cd, hW₁int⟩ := exists_open_dense_contDiffOn_one hVo hf
    have hpd_def : ∀ i : Fin d, D.IsDefinableFun W₁ (partialDeriv i f) := fun i ↦ by
      have hsub : W₁ ⊆ {x | x ∈ V ∧
          DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)} := fun x hx ↦
        ⟨hW₁V hx, (partialDeriv_and_continuousOn_of_contDiffOn_one hW₁o hW₁cd i).1 x hx⟩
      exact (IsDefinableFun.partialDeriv hVo hf i).restrict hW₁_def hsub
    choose W₂ hW₂o hW₂_def hW₂sub hW₂cd hW₂int using
      fun i : Fin d ↦ exists_open_dense_contDiffOn_one hW₁o (hpd_def i)
    let W : Set (Fin d → ℝ) := W₁ ∩ ⋂ i : Fin d, W₂ i
    have hWo : IsOpen W := hW₁o.inter (isOpen_iInter_of_finite hW₂o)
    have hW_def : D.IsDefinable W := hW₁_def.inter (IsDefinable.iInter_fin hW₂_def)
    have hWV : W ⊆ V := Set.inter_subset_left.trans hW₁V
    have hWcd : ContDiffOn ℝ 2 f W :=
      contDiffOn_two_of_contDiffOn_one_partialDeriv hWo
        (fun x hx i ↦
          ((partialDeriv_and_continuousOn_of_contDiffOn_one hW₁o hW₁cd i).1 x hx.1).hasDerivAt)
        (fun i ↦ (hW₂cd i).mono (Set.inter_subset_right.trans (Set.iInter_subset W₂ i)))
    have hW₁_sdiff : interior (W₁ \ W) = ∅ :=
      interior_sdiff_iInter_fin_eq_empty hW₂o hW₂int
    have hV_sdiff : interior (V \ W) = ∅ := by
      have hEq : V \ W = V \ (W₁ ∩ ⋂ i : Fin d, W₂ i) := rfl
      rw [hEq]
      have h2 : interior (V \ (⋂ i : Fin d, W₂ i)) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        let O : Set (Fin d → ℝ) := interior (V \ ⋂ i : Fin d, W₂ i)
        have hOU : (O ∩ W₁).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hsub : O ⊆ V \ W₁ := fun y hy ↦
            ⟨(interior_subset hy).1, fun hy1 ↦ Set.notMem_empty y (hemp ▸ ⟨hy, hy1⟩)⟩
          have hx' : x ∈ interior (V \ W₁) := interior_maximal hsub isOpen_interior hx
          rw [hW₁int] at hx'; exact hx'
        obtain ⟨y, hyO, hyW₁⟩ := hOU
        have hsub : O ∩ W₁ ⊆ W₁ \ W := fun z ⟨hzO, hzW₁⟩ ↦
          ⟨hzW₁, fun hzW ↦ (interior_subset hzO).2 hzW.2⟩
        have hy' : y ∈ interior (W₁ \ W) :=
          interior_maximal hsub (isOpen_interior.inter hW₁o) ⟨hyO, hyW₁⟩
        rw [hW₁_sdiff] at hy'; exact hy'
      exact interior_sdiff_inter_eq_empty hW₁o hW₁int h2
    exact ⟨W, hWo, hW_def, hWV, by simpa using hWcd, hV_sdiff⟩
  | _ + 3 => omega

/-! ### Smooth (`C^k`, `k ≤ 2`) Cell Decomposition Theorem -/

private def SmoothSetsProp (D : OMinimalStructure) (k n : ℕ) : Prop :=
  ∀ (𝒜 : Finset (Set (Fin n → ℝ))), (∀ A ∈ 𝒜, D.IsDefinable A) →
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition k 𝒟 ∧
      ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A

private lemma refine_cell_isCellFunOn_of_smoothSets {D : OMinimalStructure} {k n : ℕ}
    (hk : k ≤ 2) (hSets : ∀ d ≤ n, SmoothSetsProp D k d)
    {τ : CellType n} {C U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hC : D.IsSmoothCell k τ C) (hCU : C ⊆ U) (hf : D.IsDefinableFun U f) :
    ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
      (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell k σ B) ∧
      (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
      ⋃ B ∈ 𝒞, B = C ∧
      ∀ B ∈ 𝒞, ∀ σ : CellType n, D.IsSmoothCell k σ B → D.IsCellFunOn k σ B f := by
  classical
  have hmain : ∀ d : ℕ, d ≤ n → ∀ {τ : CellType n} {C : Set (Fin n → ℝ)},
      τ.dim = d → D.IsSmoothCell k τ C → C ⊆ U →
      ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
        (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell k σ B) ∧
        (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
        ⋃ B ∈ 𝒞, B = C ∧
        ∀ B ∈ 𝒞, ∀ σ : CellType n, D.IsSmoothCell k σ B → D.IsCellFunOn k σ B f := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd τ C hdim hC hCU
      subst hdim
      let V : Set (Fin τ.dim → ℝ) := τ.openProj '' C
      obtain ⟨hVo, Ψ, hΨ_def, _, hΨ_in, hΨ_inv⟩ := hC.exists_param
      have hV_def : D.IsDefinable V := hΨ_def.1
      let g : (Fin τ.dim → ℝ) → ℝ := fun u ↦ f (Ψ u)
      have hg_def : D.IsDefinableFun V g := hf.comp_map hΨ_def fun u hu ↦ hCU (hΨ_in u hu).1
      obtain ⟨Ugood, _, hUgood_def, hUgoodV, hg_cd, hE_int⟩ :=
        exists_open_dense_contDiffOn hVo hg_def hk
      let E : Set (Fin τ.dim → ℝ) := V \ Ugood
      have hE_def : D.IsDefinable E := hV_def.sdiff hUgood_def
      obtain ⟨𝒟, h𝒟, hcompat⟩ := hSets τ.dim hd {V, E} fun S hS ↦ by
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
            (∀ B ∈ 𝒞W, ∃ σ : CellType n, D.IsSmoothCell k σ B) ∧
            (𝒞W : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
            ⋃ B ∈ 𝒞W, B = Ψ '' W ∧
            ∀ B ∈ 𝒞W, ∀ σ : CellType n, D.IsSmoothCell k σ B → D.IsCellFunOn k σ B f := by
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
          exact ih τW.dim hlt (hlt.le.trans hd) rfl hCW_cell hCW_sub
        · refine ⟨{Ψ '' W}, fun B hB ↦ ?_, by simp, by simp, fun B hB σ' hBcell ↦ ?_⟩
          · rw [Finset.mem_singleton.mp hB]; exact ⟨τW, hCW_cell⟩
          · rw [Finset.mem_singleton.mp hB] at hBcell ⊢
            have hσeq : σ' = τW := hBcell.eq_type hCW_cell
            subst hσeq
            obtain ⟨_, ΨW, _, hΨW_cd, hΨW_in, hΨW_inv⟩ := hCW_cell.exists_param
            refine ⟨hf.restrict hCW_cell.isDefinable hCW_sub,
              fun u ↦ g (τ.openProj (ΨW u)), ?_, ?_⟩
            · have hmaps1 : Set.MapsTo ΨW (σ'.openProj '' (Ψ '' W)) (Ψ '' W) :=
                fun u hu ↦ (hΨW_in u hu).1
              have hmaps2 : Set.MapsTo τ.openProj (Ψ '' W) Ugood := by
                rintro _ ⟨u, huW, rfl⟩
                rw [(hΨ_in u (hWV huW)).2]
                by_contra hng
                exact Set.disjoint_left.mp hWdisj huW ⟨hWV huW, hng⟩
              exact hg_cd.comp
                ((τ.contDiff_openProj.of_le le_top).contDiffOn.comp hΨW_cd hmaps1)
                (hmaps2.comp hmaps1)
            · intro x hx
              dsimp only
              rw [hΨW_inv x hx]
              obtain ⟨u, huW, rfl⟩ := hx
              simp [g, (hΨ_in u (hWV huW)).2]
      choose 𝒞W h𝒞W_cell h𝒞W_disj h𝒞W_cov h𝒞W_fun using fun W : 𝒟V ↦ hpiece W.1 W.2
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
          have hxΨ' : x ∈ ⋃ B ∈ 𝒞W ⟨W, hW⟩, B := (h𝒞W_cov ⟨W, hW⟩).symm ▸ hxΨ
          obtain ⟨B, hBW, hxB⟩ := Set.mem_iUnion₂.mp hxΨ'
          exact ⟨B, ⟨⟨W, hW⟩, hBW⟩, hxB⟩
      · intro B hB σ' hBcell
        obtain ⟨W, _, hBW⟩ := Finset.mem_biUnion.mp hB
        exact h𝒞W_fun W B hBW σ' hBcell
  exact hmain τ.dim τ.dim_le rfl hC hCU

private lemma smoothCellFin_of_smoothSets {D : OMinimalStructure} {k n : ℕ}
    (hk : k ≤ 2) (hSets : ∀ d ≤ n, SmoothSetsProp D k d)
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A)
    {m : ℕ} (U : Fin m → Set (Fin n → ℝ)) (ℱ : Fin m → (Fin n → ℝ) → ℝ)
    (hℱ : ∀ j : Fin m, D.IsDefinableFun (U j) (ℱ j)) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition k 𝒟 ∧
      (∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A) ∧
      (∀ C ∈ 𝒟, ∀ j : Fin m, C ⊆ U j ∨ Disjoint C (U j)) ∧
      (∀ C ∈ 𝒟, ∀ τ : CellType n, D.IsSmoothCell k τ C →
        ∀ j : Fin m, C ⊆ U j → D.IsCellFunOn k τ C (ℱ j)) := by
  classical
  induction m generalizing 𝒜 with
  | zero =>
    obtain ⟨𝒟, h𝒟, hcompat⟩ := hSets n le_rfl 𝒜 h𝒜
    exact ⟨𝒟, h𝒟, hcompat, fun _ _ j ↦ Fin.elim0 j, fun _ _ _ _ j ↦ Fin.elim0 j⟩
  | succ m ih =>
    let 𝒜' : Finset (Set (Fin n → ℝ)) := insert (U (Fin.last m)) 𝒜
    have h𝒜' : ∀ A ∈ 𝒜', D.IsDefinable A := fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact (hℱ (Fin.last m)).definable_domain
      · exact h𝒜 A hA'
    obtain ⟨𝒟₀, h𝒟₀, hcompat₀, hU₀, hfun₀⟩ :=
      ih 𝒜' h𝒜' (fun j ↦ U j.castSucc) (fun j ↦ ℱ j.castSucc) (fun j ↦ hℱ j.castSucc)
    have hrefine : ∀ C ∈ 𝒟₀,
        ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
          (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell k σ B) ∧
          (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
          ⋃ B ∈ 𝒞, B = C ∧
          (∀ B ∈ 𝒞, ∀ σ : CellType n, D.IsSmoothCell k σ B →
            C ⊆ U (Fin.last m) → D.IsCellFunOn k σ B (ℱ (Fin.last m))) := by
      intro C hC
      by_cases hsub : C ⊆ U (Fin.last m)
      · obtain ⟨τ, hCcell⟩ := h𝒟₀.1 C hC
        obtain ⟨𝒞, h1, h2, h3, h4⟩ :=
          refine_cell_isCellFunOn_of_smoothSets hk hSets hCcell hsub (hℱ (Fin.last m))
        exact ⟨𝒞, h1, h2, h3, fun B hB σ hBcell _ ↦ h4 B hB σ hBcell⟩
      · refine ⟨{C}, fun B hB ↦ ?_, by simp, by simp, fun _ _ _ _ h ↦ absurd h hsub⟩
        rw [Finset.mem_singleton.mp hB]; exact h𝒟₀.1 C hC
    choose 𝒞 h𝒞_cell h𝒞_disj h𝒞_cov h𝒞_fun using fun C : 𝒟₀ ↦ hrefine C.1 C.2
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
    · intro B hB σ hBcell j hBU
      obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB
      have hsub : B ⊆ C.1 := h𝒞_cov C ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hBC
      obtain ⟨x₀, hx₀⟩ := hBcell.nonempty
      refine Fin.lastCases (fun hBU' ↦ ?_) (fun i hBU' ↦ ?_) j hBU
      · have hCU : C.1 ⊆ U (Fin.last m) := by
          rcases hcompat₀ C.1 C.2 (U (Fin.last m)) (Finset.mem_insert_self _ _) with h | hd
          · exact h
          · exact False.elim (Set.disjoint_left.mp hd (hsub hx₀) (hBU' hx₀))
        exact h𝒞_fun C B hBC σ hBcell hCU
      · have hCU : C.1 ⊆ U i.castSucc := by
          rcases hU₀ C.1 C.2 i with h | hd
          · exact h
          · exact False.elim (Set.disjoint_left.mp hd (hsub hx₀) (hBU' hx₀))
        obtain ⟨τC, hCcell⟩ := h𝒟₀.1 C.1 C.2
        exact hBcell.isCellFunOn_subset hsub (hfun₀ C.1 C.2 τC hCcell i hCU)

private lemma smooth_boundary_data_of_cell0 {D : OMinimalStructure} {k n : ℕ}
    {σ : CellType (n + 1)} {C : Set (Fin (n + 1) → ℝ)} (hC : D.IsSmoothCell 0 σ C) :
    ∃ (B : Set (Fin n → ℝ)) (f₁ f₂ : (Fin n → ℝ) → ℝ),
      B = Fin.init '' C ∧ D.IsDefinableFun B f₁ ∧ D.IsDefinableFun B f₂ ∧
      ∀ {τ' : CellType n} {B' : Set (Fin n → ℝ)},
        D.IsSmoothCell k τ' B' → B' ⊆ B →
        D.IsCellFunOn k τ' B' f₁ → D.IsCellFunOn k τ' B' f₂ →
        ∃ σ' : CellType (n + 1), D.IsSmoothCell k σ' (C ∩ {z | Fin.init z ∈ B'}) := by
  cases hC with
  | @graph _ τ B f hB hf =>
    have hEq : B = Fin.init ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} := by
      symm
      exact init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨f x, by simp [hx]⟩)
    refine ⟨B, f, fun _ ↦ 0, hEq, hf.1, IsDefinableFun.const hB.isDefinable 0,
      fun hB' hsub hf₁ _ ↦ ⟨.graph _, (IsSmoothCell.graph hB' hf₁).of_eq ?_⟩⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  | @bandOpen _ τ B hB =>
    have hEq : B = Fin.init '' {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} := by
      symm
      exact init_image_eq_of_isSmoothCell (fun _ hz ↦ hz) (fun x hx ↦ ⟨0, by simpa using hx⟩)
    refine ⟨B, fun _ ↦ 0, fun _ ↦ 0, hEq, IsDefinableFun.const hB.isDefinable 0,
      IsDefinableFun.const hB.isDefinable 0,
      fun hB' hsub _ _ ↦ ⟨.band _, (IsSmoothCell.bandOpen hB').of_eq ?_⟩⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h1 ↦ ⟨hsub h1, h1⟩, fun ⟨_, h1⟩ ↦ h1⟩
  | @bandLower _ τ B f hB hf =>
    have hEq : B = Fin.init ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} := by
      symm
      exact init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨f x + 1, by simp [hx]⟩)
    refine ⟨B, f, fun _ ↦ 0, hEq, hf.1, IsDefinableFun.const hB.isDefinable 0,
      fun hB' hsub hf₁ _ ↦ ⟨.band _, (IsSmoothCell.bandLower hB' hf₁).of_eq ?_⟩⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  | @bandUpper _ τ B g hB hg =>
    have hEq : B = Fin.init ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) < g (Fin.init z)} := by
      symm
      exact init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨g x - 1, by simp [hx]⟩)
    refine ⟨B, fun _ ↦ 0, g, hEq, IsDefinableFun.const hB.isDefinable 0, hg.1,
      fun hB' hsub _ hg₂ ↦ ⟨.band _, (IsSmoothCell.bandUpper hB' hg₂).of_eq ?_⟩⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  | @bandBounded _ τ B f g hB hf hg hlt =>
    have hEq : B = Fin.init '' {z : Fin (n + 1) → ℝ |
        Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)} := by
      symm
      exact init_image_eq_of_isSmoothCell (fun _ hz ↦ hz.1)
        (fun x hx ↦ ⟨(f x + g x) / 2, by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hx, by linarith [hlt x hx], by linarith [hlt x hx]⟩⟩)
    refine ⟨B, f, g, hEq, hf.1, hg.1,
      fun hB' hsub hf₁ hg₂ ↦
        ⟨.band _, (IsSmoothCell.bandBounded hB' hf₁ hg₂ fun x hx ↦ hlt x (hsub hx)).of_eq ?_⟩⟩
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hsub h1, h2, h3⟩, h1⟩, fun ⟨⟨_, h2, h3⟩, h1⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma smoothSets_all (D : OMinimalStructure) {k : ℕ} (hk : k ≤ 2) (n : ℕ) :
    SmoothSetsProp D k n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro 𝒜 _
      refine ⟨{Set.univ}, ⟨fun C hC ↦ ?_, by simp, by simp⟩, fun C hC A _ ↦ ?_⟩
      · rw [Finset.mem_singleton.mp hC]; exact ⟨.nil, IsSmoothCell.nil⟩
      · rw [Finset.mem_singleton.mp hC]
        by_cases hne : A.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          exact Or.inl fun x _ ↦ (Subsingleton.elim x x₀).symm ▸ hx₀
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact Or.inr (by simp [hne])
    | succ m =>
      intro 𝒜 h𝒜
      obtain ⟨𝒟₀, h𝒟₀, hcompat₀⟩ := exists_cellPartition_zero 𝒜 h𝒜
      have hdata : ∀ C ∈ 𝒟₀,
          ∃ (B : Set (Fin m → ℝ)) (f₁ f₂ : (Fin m → ℝ) → ℝ),
            B = Fin.init '' C ∧ D.IsDefinableFun B f₁ ∧ D.IsDefinableFun B f₂ ∧
            ∀ {τ' : CellType m} {B' : Set (Fin m → ℝ)},
              D.IsSmoothCell k τ' B' → B' ⊆ B →
              D.IsCellFunOn k τ' B' f₁ → D.IsCellFunOn k τ' B' f₂ →
              ∃ σ' : CellType (m + 1), D.IsSmoothCell k σ' (C ∩ {z | Fin.init z ∈ B'}) := by
        intro C hC
        obtain ⟨σ, hCcell⟩ := h𝒟₀.1 C hC
        exact smooth_boundary_data_of_cell0 hCcell
      choose BC f₁ f₂ hBC_eq hf₁ hf₂ hlift using fun C : 𝒟₀ ↦ hdata C.1 C.2
      let e : Fin 𝒟₀.card ≃ 𝒟₀ := (𝒟₀.equivFin).symm
      let Uall : Fin (𝒟₀.card + 𝒟₀.card) → Set (Fin m → ℝ) :=
        Fin.addCases (fun i ↦ BC (e i)) (fun i ↦ BC (e i))
      let ℱall : Fin (𝒟₀.card + 𝒟₀.card) → (Fin m → ℝ) → ℝ :=
        Fin.addCases (fun i ↦ f₁ (e i)) (fun i ↦ f₂ (e i))
      have hℱall : ∀ j : Fin (𝒟₀.card + 𝒟₀.card), D.IsDefinableFun (Uall j) (ℱall j) := fun j ↦
        Fin.addCases
          (fun i ↦ by
            simp only [Uall, ℱall, Fin.addCases_left]
            exact hf₁ (e i))
          (fun i ↦ by
            simp only [Uall, ℱall, Fin.addCases_right]
            exact hf₂ (e i)) j
      obtain ⟨ℬ, hℬ, _, hℬU, hℬfun⟩ :=
        smoothCellFin_of_smoothSets hk (fun d hd ↦ ih d (Nat.lt_succ_of_le hd))
          ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) Uall ℱall hℱall
      let piece : Set (Fin (m + 1) → ℝ) → Set (Fin m → ℝ) → Set (Fin (m + 1) → ℝ) :=
        fun C B' ↦ C ∩ {z | Fin.init z ∈ B'}
      let pairs : Finset (Set (Fin (m + 1) → ℝ) × Set (Fin m → ℝ)) :=
        (𝒟₀ ×ˢ ℬ).filter fun p ↦ p.2 ⊆ Fin.init '' p.1
      let 𝒟 : Finset (Set (Fin (m + 1) → ℝ)) := pairs.image fun p ↦ piece p.1 p.2
      refine ⟨𝒟, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro P hP
        obtain ⟨⟨C, B'⟩, hp, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨hCB', hsub_img⟩ := Finset.mem_filter.mp hp
        obtain ⟨hC, hB'⟩ := Finset.mem_product.mp hCB'
        obtain ⟨τ', hB'cell⟩ := hℬ.1 B' hB'
        let i : Fin 𝒟₀.card := e.symm ⟨C, hC⟩
        have hei : e i = ⟨C, hC⟩ := e.apply_symm_apply ⟨C, hC⟩
        have hsubBC : B' ⊆ BC ⟨C, hC⟩ := by rwa [hBC_eq ⟨C, hC⟩]
        have hsub1 : B' ⊆ Uall (Fin.castAdd 𝒟₀.card i) := by
          simp only [Uall, Fin.addCases_left, hei]; exact hsubBC
        have hsub2 : B' ⊆ Uall (Fin.natAdd 𝒟₀.card i) := by
          simp only [Uall, Fin.addCases_right, hei]; exact hsubBC
        have hcf1 : D.IsCellFunOn k τ' B' (f₁ ⟨C, hC⟩) := by
          have h := hℬfun B' hB' τ' hB'cell (Fin.castAdd 𝒟₀.card i) hsub1
          simpa only [ℱall, Fin.addCases_left, hei] using h
        have hcf2 : D.IsCellFunOn k τ' B' (f₂ ⟨C, hC⟩) := by
          have h := hℬfun B' hB' τ' hB'cell (Fin.natAdd 𝒟₀.card i) hsub2
          simpa only [ℱall, Fin.addCases_right, hei] using h
        exact hlift ⟨C, hC⟩ hB'cell hsubBC hcf1 hcf2
      · intro P₁ hP₁ P₂ hP₂ hne
        obtain ⟨⟨C₁, B₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨⟨C₂, B₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hP₂
        obtain ⟨hC₁, hB₁⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
        obtain ⟨hC₂, hB₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
        refine Set.disjoint_left.mpr fun z ⟨hzC₁, hzB₁⟩ ⟨hzC₂, hzB₂⟩ ↦ ?_
        have hCeq : C₁ = C₂ := by
          by_contra hCne; exact Set.disjoint_left.mp (h𝒟₀.2.1 hC₁ hC₂ hCne) hzC₁ hzC₂
        have hBeq : B₁ = B₂ := by
          by_contra hBne; exact Set.disjoint_left.mp (hℬ.2.1 hB₁ hB₂ hBne) hzB₁ hzB₂
        exact hne (by rw [hCeq, hBeq])
      · ext z
        simp only [𝒟, pairs, piece, Set.mem_iUnion, exists_prop, Finset.mem_image,
          Finset.mem_filter, Finset.mem_product, mem_univ, iff_true]
        have hzC_u : z ∈ ⋃ C ∈ 𝒟₀, C := h𝒟₀.2.2 ▸ Set.mem_univ z
        obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hzC_u
        have hxB_u : Fin.init z ∈ ⋃ B' ∈ ℬ, B' := hℬ.2.2 ▸ Set.mem_univ (Fin.init z)
        obtain ⟨B', hB', hzB'⟩ := Set.mem_iUnion₂.mp hxB_u
        let i : Fin 𝒟₀.card := e.symm ⟨C, hC⟩
        have hei : e i = ⟨C, hC⟩ := e.apply_symm_apply ⟨C, hC⟩
        have hsub_img : B' ⊆ Fin.init '' C := by
          rcases hℬU B' hB' (Fin.castAdd 𝒟₀.card i) with hsub | hdisj
          · have hsub' : B' ⊆ BC ⟨C, hC⟩ := by
              simpa [Uall, Fin.addCases_left, hei] using hsub
            rwa [hBC_eq ⟨C, hC⟩] at hsub'
          · exfalso
            have hmem : Fin.init z ∈ Uall (Fin.castAdd 𝒟₀.card i) := by
              simp only [Uall, Fin.addCases_left, hei, hBC_eq ⟨C, hC⟩]
              exact ⟨z, hzC, rfl⟩
            exact Set.disjoint_left.mp hdisj hzB' hmem
        exact ⟨piece C B', ⟨(C, B'), ⟨⟨hC, hB'⟩, hsub_img⟩, rfl⟩, hzC, hzB'⟩
      · intro P hP A hA
        obtain ⟨⟨C, B'⟩, hp, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨hC, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        rcases hcompat₀ C hC A hA with hCA | hdisj
        · exact Or.inl (Set.inter_subset_left.trans hCA)
        · exact Or.inr (hdisj.mono_left Set.inter_subset_left)

/-- **O-Minimal Smooth (`C^k`, `k ≤ 2`) Cell Decomposition Theorem (Sets and Finite Family of
Functions)**: for any `k ≤ 2`, any finite definable family `𝒜`, and finitely many definable
functions `ℱ j` on `U j` in `Fin n → ℝ`, there exists a `C^k` cell partition `𝒟` of `Fin n → ℝ`
compatible with every `A ∈ 𝒜` and `U j` such that `ℱ j` is a `C^k` cell function on every cell
`C ∈ 𝒟` contained in `U j`. -/
theorem exists_cellPartition_smooth_fin {D : OMinimalStructure} {k n m : ℕ} (hk : k ≤ 2)
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A)
    (U : Fin m → Set (Fin n → ℝ)) (ℱ : Fin m → (Fin n → ℝ) → ℝ)
    (hℱ : ∀ j : Fin m, D.IsDefinableFun (U j) (ℱ j)) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition k 𝒟 ∧
      (∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A) ∧
      (∀ C ∈ 𝒟, ∀ j : Fin m, C ⊆ U j ∨ Disjoint C (U j)) ∧
      (∀ C ∈ 𝒟, ∀ τ : CellType n, D.IsSmoothCell k τ C →
        ∀ j : Fin m, C ⊆ U j → D.IsCellFunOn k τ C (ℱ j)) :=
  smoothCellFin_of_smoothSets hk (fun d _ ↦ smoothSets_all D hk d) 𝒜 h𝒜 U ℱ hℱ

/-- **O-Minimal Smooth (`C^k`, `k ≤ 2`) Cell Decomposition Theorem (Sets Only)**. -/
theorem exists_cellPartition_smooth {D : OMinimalStructure} {k n : ℕ} (hk : k ≤ 2)
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition k 𝒟 ∧
      ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A :=
  smoothSets_all D hk n 𝒜 h𝒜


end OMinimalStructure

end Real
