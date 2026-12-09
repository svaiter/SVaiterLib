/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/Closure/CurveSelection.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/Closure/CurveSelection.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.Selector
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Global
import SVaiterLib.PaperLib.ModelTheory.OMinimality.RealClosedField
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Definable Curve Selection, Ordered-Field Specializations, and Witnesses

Definable curve selection (`FirstOrder.Language.exists_definable_curve_selection`) and continuous
definable curve selection over arbitrary finite index types
(`FirstOrder.Language.exists_continuousOn_definable_curve_selection`) in densely ordered o-minimal
expansions of `2`-divisible ordered abelian groups, together with parameter-free specializations to
o-minimal ordered fields in `Language.ring.sum Language.order` and nontrivial witnesses for
pregeometries, midpoint-endpoint selection, and curve selection.

## Main declarations

- `FirstOrder.Language.exists_definable_curve_selection`,
  `FirstOrder.Language.exists_continuousOn_definable_curve_selection_of_finite_discontinuities`,
  `FirstOrder.Language.exists_continuousOn_definable_curve_selection`.
- `FirstOrder.Language.exists_definableMap_skolem_orderedField`,
  `FirstOrder.Language.exists_definable_curve_selection_orderedField`,
  `FirstOrder.Language.exists_continuousOn_definable_curve_selection_orderedField`.
- `FirstOrder.Language.exists_nontrivial_isPregeometry_dcl`,
  `FirstOrder.Language.exists_nontrivial_midpointEndpointSelector_mem`,
  `FirstOrder.Language.exists_nontrivial_definable_curve_selection`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section CurveSelection

/-- **Definable Curve Selection**: let `M` be a densely ordered o-minimal structure expanding a
`2`-divisible ordered abelian group equipped with its order topology, let `X ⊆ M^n` be
`M`-definable, and let `x₀ ∈ closure X \ X` in the product topology on `Fin n → M`. Then there
exist `δ : M` with `0 < δ` and an `M`-definable curve `γ : M → (Fin n → M)` such that
`γ t ∈ X` for all `t ∈ Set.Ioo 0 δ` and `Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀)`. -/
theorem exists_definable_curve_selection {L : Language} {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [AddCommGroup M] [IsOrderedAddMonoid M]
    [TopologicalSpace M] [OrderTopology M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    {n : ℕ} {X : Set (Fin n → M)} (hX : (Set.univ : Set M).Definable L X)
    {x₀ : Fin n → M} (hx₀ : x₀ ∈ closure X \ X) :
    ∃ (δ : M) (γ : M → (Fin n → M)), 0 < δ ∧
      (Set.univ : Set M).DefinableMap L (fun v : Fin 1 → M ↦ γ (v 0)) ∧
      (∀ t ∈ Set.Ioo 0 δ, γ t ∈ X) ∧
      Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
  obtain ⟨y_wit, hy_wit⟩ := closure_nonempty_iff.mp ⟨x₀, hx₀.1⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h_eq : y_wit = x₀ ↦ hx₀.2 (h_eq ▸ hy_wit))
  obtain ⟨e, he_pos⟩ : ∃ e : M, 0 < e := (lt_or_gt_of_ne hi₀).elim
    (fun hlt ↦ ⟨x₀ i₀ - y_wit i₀, sub_pos.mpr hlt⟩)
    (fun hgt ↦ ⟨y_wit i₀ - x₀ i₀, sub_pos.mpr hgt⟩)
  let R : Set (Fin 1 ⊕ Fin n → M) :=
    {w | 0 < w (.inl 0)} ∩ ((fun w : Fin 1 ⊕ Fin n → M ↦ w ∘ Sum.inr) ⁻¹' X) ∩
      ⋂ i : Fin n, ({w | x₀ i - w (.inl 0) < w (.inr i)} ∩ {w | w (.inr i) < x₀ i + w (.inl 0)})
  have hR_def : (Set.univ : Set M).Definable L R := by
    have ht_proj : (Set.univ : Set M).DefinableFun L
        (fun w : Fin 1 ⊕ Fin n → M ↦ w (.inl 0)) := Set.DefinableFun.proj L
    have ht_pos := (L.definableFun_const _ (mem_univ (0 : M))).definable_lt ht_proj
    have hbox : (Set.univ : Set M).Definable L
        (⋂ i : Fin n, ({w : Fin 1 ⊕ Fin n → M | x₀ i - w (.inl 0) < w (.inr i)} ∩
          {w | w (.inr i) < x₀ i + w (.inl 0)})) :=
      Set.definable_iInter_of_finite fun i ↦ by
        have hx₀_i := L.definableFun_const (Fin 1 ⊕ Fin n) (mem_univ (x₀ i))
        have hy_i : (Set.univ : Set M).DefinableFun L
            (fun w : Fin 1 ⊕ Fin n → M ↦ w (.inr i)) := Set.DefinableFun.proj L
        exact ((definableFun_sub_of_definableFun hadd hx₀_i ht_proj).definable_lt hy_i).inter
          (hy_i.definable_lt (definableFun_add_of_definableFun hadd hx₀_i ht_proj))
    exact (ht_pos.inter (hX.preimage_comp Sum.inr)).inter hbox
  obtain ⟨s, hs_def, hs_mem⟩ := exists_definableMap_skolem hadd hdiv2
    ⟨e, (L.dcl M).le_closure Set.univ (mem_univ e), he_pos⟩ n hR_def
  let γ : M → (Fin n → M) := fun t ↦ s ![t]
  have hγ_def : (Set.univ : Set M).DefinableMap L (fun v : Fin 1 → M ↦ γ (v 0)) := fun i ↦ by
    have hv_eq : (fun v : Fin 1 → M ↦ γ (v 0) i) = (fun v : Fin 1 → M ↦ s v i) :=
      funext fun v ↦ congr_arg (fun u ↦ s u i) (funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl)
    exact hv_eq ▸ hs_def i
  have hγ_R : ∀ t : M, 0 < t → Sum.elim ![t] (γ t) ∈ R := fun t ht ↦ by
    apply hs_mem ![t]
    let U : Set (Fin n → M) := Set.pi Set.univ fun i : Fin n ↦ Set.Ioo (x₀ i - t) (x₀ i + t)
    obtain ⟨y, hyU, hyX⟩ := mem_closure_iff.mp hx₀.1 U
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
      (fun i _ ↦ ⟨sub_lt_self (x₀ i) ht, lt_add_of_pos_right (x₀ i) ht⟩)
    exact ⟨y, ⟨⟨ht, hyX⟩, mem_iInter.mpr fun i ↦ hyU i (mem_univ i)⟩⟩
  refine ⟨e, γ, he_pos, hγ_def, fun t ht ↦ (hγ_R t ht.1).1.2, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hlow : Filter.Tendsto (fun t : M ↦ x₀ i - t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (x₀ i)) := by
    have hc : Continuous (fun t : M ↦ x₀ i - t) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhigh : Filter.Tendsto (fun t : M ↦ x₀ i + t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (x₀ i)) := by
    have hc : Continuous (fun t : M ↦ x₀ i + t) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_pos : ∀ᶠ t in nhdsWithin (0 : M) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hev_pos.mono fun t ht ↦ (mem_iInter.mp (hγ_R t ht).2 i).1.le)
    (hev_pos.mono fun t ht ↦ (mem_iInter.mp (hγ_R t ht).2 i).2.le)

/-- **Continuous Definable Curve Selection** (given finite coordinate discontinuity loci): if
every unary `M`-definable function `f : M → M` has finitely many discontinuity points, then for any
`M`-definable `X ⊆ M^n` and `x₀ ∈ closure X \ X`, there exist `δ > 0` and an `M`-definable curve
`γ : M → (Fin n → M)` continuous on `Set.Ioo 0 δ` mapping `Set.Ioo 0 δ` into `X` with
`Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀)`. -/
theorem exists_continuousOn_definable_curve_selection_of_finite_discontinuities
    {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [AddCommGroup M] [IsOrderedAddMonoid M] [TopologicalSpace M] [OrderTopology M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    (hdisc : ∀ f : M → M, (Set.univ : Set M).DefinableFun L (fun v : Fin 1 → M ↦ f (v 0)) →
      {t : M | ¬ ContinuousAt f t}.Finite)
    {n : ℕ} {X : Set (Fin n → M)} (hX : (Set.univ : Set M).Definable L X)
    {x₀ : Fin n → M} (hx₀ : x₀ ∈ closure X \ X) :
    ∃ (δ : M) (γ : M → (Fin n → M)), 0 < δ ∧
      (Set.univ : Set M).DefinableMap L (fun v : Fin 1 → M ↦ γ (v 0)) ∧
      ContinuousOn γ (Set.Ioo 0 δ) ∧
      (∀ t ∈ Set.Ioo 0 δ, γ t ∈ X) ∧
      Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
  classical
  obtain ⟨e, γ, he_pos, hγ_def, hγ_X, hγ_lim⟩ :=
    exists_definable_curve_selection hadd hdiv2 hX hx₀
  let D : Set M := {e} ∪ ((⋃ i : Fin n, {t : M | ¬ ContinuousAt (fun s ↦ γ s i) t}) ∩ Set.Ioo 0 e)
  have hD_fin : D.Finite := (finite_singleton e).union
    ((finite_iUnion fun i ↦ hdisc (fun s ↦ γ s i) (hγ_def i)).inter_of_left _)
  have hD_ne : hD_fin.toFinset.Nonempty := ⟨e, hD_fin.mem_toFinset.mpr (Or.inl (mem_singleton e))⟩
  let δ : M := hD_fin.toFinset.min' hD_ne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ D := hD_fin.mem_toFinset.mp (Finset.min'_mem _ hD_ne)
    exact hmem.elim (fun h ↦ (mem_singleton_iff.mp h).symm ▸ he_pos) (fun ⟨_, ht_Ioo⟩ ↦ ht_Ioo.1)
  have hδ_le_e : δ ≤ e := Finset.min'_le _ e (hD_fin.mem_toFinset.mpr (Or.inl (mem_singleton e)))
  have hcont : ContinuousOn γ (Set.Ioo 0 δ) :=
    continuousOn_pi.mpr fun i t ht ↦ ContinuousAt.continuousWithinAt <| by
      by_contra hnot_cont
      have ht_D : t ∈ D := Or.inr ⟨mem_iUnion.mpr ⟨i, hnot_cont⟩, ht.1, ht.2.trans_le hδ_le_e⟩
      exact ht.2.not_ge (Finset.min'_le _ t (hD_fin.mem_toFinset.mpr ht_D))
  exact ⟨δ, γ, hδ_pos, hγ_def, hcont, fun t ht ↦ hγ_X t ⟨ht.1, ht.2.trans_le hδ_le_e⟩, hγ_lim⟩

/-- **Continuous Definable Curve Selection**: for any finite index type `α`, any `M`-definable
subset `X ⊆ M^α`, and any `x₀ ∈ closure X \ X` in the product order topology on `α → M`, there
exist `δ > 0` and an `M`-definable curve `γ : M → (α → M)` continuous on `Set.Ioo 0 δ` mapping
`Set.Ioo 0 δ` into `X` with `Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀)`. -/
theorem exists_continuousOn_definable_curve_selection
    {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [AddCommGroup M] [IsOrderedAddMonoid M] [TopologicalSpace M] [OrderTopology M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    (hadd : (∅ : Set M).DefinableFun L (fun v : Fin 2 → M ↦ v 0 + v 1))
    (hdiv2 : ∀ z : M, ∃ w : M, w + w = z)
    {α : Type*} [Finite α] {X : Set (α → M)} (hX : (Set.univ : Set M).Definable L X)
    {x₀ : α → M} (hx₀ : x₀ ∈ closure X \ X) :
    ∃ (δ : M) (γ : M → (α → M)), 0 < δ ∧
      (Set.univ : Set M).DefinableMap L (fun v : Fin 1 → M ↦ γ (v 0)) ∧
      ContinuousOn γ (Set.Ioo 0 δ) ∧
      (∀ t ∈ Set.Ioo 0 δ, γ t ∈ X) ∧
      Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let E : (α → M) ≃ₜ (Fin n → M) :=
    { toFun := fun y j ↦ y (e.symm j)
      invFun := fun u i ↦ u (e i)
      left_inv := fun y ↦ funext fun i ↦ by simp
      right_inv := fun u ↦ funext fun j ↦ by simp
      continuous_toFun := continuous_pi fun j ↦ continuous_apply (e.symm j)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i) }
  have hEx₀ : E x₀ ∈ closure (E.symm ⁻¹' X) \ (E.symm ⁻¹' X) :=
    ⟨mem_closure_iff.mpr fun U hU hxU ↦
      let ⟨y, hyU, hyX⟩ := mem_closure_iff.mp hx₀.1 (E ⁻¹' U) (hU.preimage E.continuous) hxU
      ⟨E y, hyU, by simpa [E] using hyX⟩,
     fun hmem ↦ hx₀.2 (by simpa [E] using hmem)⟩
  obtain ⟨δ, γ₀, hδ_pos, hγ₀_def, hγ₀_cont, hγ₀_X, hγ₀_lim⟩ :=
    exists_continuousOn_definable_curve_selection_of_finite_discontinuities hadd hdiv2
      (fun _ hf ↦ finite_not_continuousAt_of_definableFun hf) (hX.preimage_comp e) hEx₀
  have hlim : Filter.Tendsto (fun t ↦ E.symm (γ₀ t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
    simpa only [Function.comp_def, E.symm_apply_apply] using
      (E.symm.continuous.tendsto (E x₀)).comp hγ₀_lim
  exact ⟨δ, fun t ↦ E.symm (γ₀ t), hδ_pos, fun i ↦ hγ₀_def (e i),
    E.symm.continuous.comp_continuousOn hγ₀_cont, hγ₀_X, hlim⟩

end CurveSelection

section OrderedFieldSpecializationAndWitnesses

private lemma definableFun_add_orderedRing {R : Type*} [Ring R] [Ring.CompatibleRing R]
    [Language.order.Structure R] :
    (∅ : Set R).DefinableFun (Language.ring.sum Language.order)
      (fun v : Fin 2 → R ↦ v 0 + v 1) := by
  let f_add : (Language.ring.sum Language.order).Functions 2 := Sum.inl Ring.addFunc
  have hsym := Set.DefinableFun.fun_symbol (M := R) f_add
  have : (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).IsExpansionOn R :=
    LHom.sumInl_isExpansionOn R
  convert hsym using 1; ext v
  change v 0 + v 1 = Structure.funMap (LHom.sumInl.onFunction Ring.addFunc) v
  rw [LHom.IsExpansionOn.map_onFunction, Ring.CompatibleRing.funMap_add]

/-- Specialization of **Definable Skolem Functions** to o-minimal ordered fields in
`Language.ring.sum Language.order`: since `1 ∈ dcl ∅` with `0 < 1` and every `z` equals
`(z / 2) + (z / 2)`, definable Skolem functions exist over every parameter set `A ⊆ K` without
extra hypotheses. -/
theorem exists_definableMap_skolem_orderedField {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Ring.CompatibleRing K] [Language.order.Structure K]
    [(Language.ring.sum Language.order).OrderedStructure K]
    [(Language.ring.sum Language.order).IsOMinimal K]
    (A : Set K) {α : Type*} (n : ℕ) {R : Set (α ⊕ Fin n → K)}
    (hR : A.Definable (Language.ring.sum Language.order) R) :
    ∃ s : (α → K) → (Fin n → K), A.DefinableMap (Language.ring.sum Language.order) s ∧
      ∀ x : α → K, (∃ y : Fin n → K, Sum.elim x y ∈ R) → Sum.elim x (s x) ∈ R := by
  have h1_dcl : (1 : K) ∈ (Language.ring.sum Language.order).dcl K A := by
    let c1 : (Language.ring.sum Language.order).Constants := Sum.inl Ring.oneFunc
    have : (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).IsExpansionOn K :=
      LHom.sumInl_isExpansionOn K
    have h1_fun : A.DefinableFun (Language.ring.sum Language.order)
        (fun _ : Fin 1 → K ↦ (1 : K)) := by
      have h0_c1 := (Set.DefinableFun.fun_symbol (M := K) c1).mono (empty_subset A)
      have hmap0 : A.DefinableMap (Language.ring.sum Language.order)
          (fun _ : Fin 1 → K ↦ (finZeroElim : Fin 0 → K)) := fun i ↦ Fin.elim0 i
      convert h0_c1.comp hmap0 using 1
      ext _; change (1 : K) = Structure.funMap (LHom.sumInl.onFunction Ring.oneFunc) finZeroElim
      rw [LHom.IsExpansionOn.map_onFunction, Ring.CompatibleRing.funMap_one]
    rw [mem_dcl_iff, Set.Definable₁]
    convert (Set.DefinableFun.proj (Language.ring.sum Language.order) (i := (0 : Fin 1))).ofPred_eq
      h1_fun using 1
    ext v; simp
  exact exists_definableMap_skolem definableFun_add_orderedRing
    (fun z ↦ ⟨z / 2, add_halves z⟩) ⟨1, h1_dcl, one_pos⟩ n hR

/-- Specialization of **Definable Curve Selection** to o-minimal ordered fields in
`Language.ring.sum Language.order`. -/
theorem exists_definable_curve_selection_orderedField {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    [Ring.CompatibleRing K] [Language.order.Structure K]
    [(Language.ring.sum Language.order).OrderedStructure K]
    [(Language.ring.sum Language.order).IsOMinimal K]
    {n : ℕ} {X : Set (Fin n → K)}
    (hX : (Set.univ : Set K).Definable (Language.ring.sum Language.order) X)
    {x₀ : Fin n → K} (hx₀ : x₀ ∈ closure X \ X) :
    ∃ (δ : K) (γ : K → (Fin n → K)), 0 < δ ∧
      (Set.univ : Set K).DefinableMap (Language.ring.sum Language.order)
        (fun v : Fin 1 → K ↦ γ (v 0)) ∧
      (∀ t ∈ Set.Ioo 0 δ, γ t ∈ X) ∧
      Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) :=
  exists_definable_curve_selection definableFun_add_orderedRing
    (fun z ↦ ⟨z / 2, add_halves z⟩) hX hx₀

/-- Specialization of **Continuous Definable Curve Selection** over arbitrary finite index types
to o-minimal ordered fields in `Language.ring.sum Language.order`. -/
theorem exists_continuousOn_definable_curve_selection_orderedField {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    [Ring.CompatibleRing K] [Language.order.Structure K]
    [(Language.ring.sum Language.order).OrderedStructure K]
    [(Language.ring.sum Language.order).IsOMinimal K]
    {α : Type*} [Finite α] {X : Set (α → K)}
    (hX : (Set.univ : Set K).Definable (Language.ring.sum Language.order) X)
    {x₀ : α → K} (hx₀ : x₀ ∈ closure X \ X) :
    ∃ (δ : K) (γ : K → (α → K)), 0 < δ ∧
      (Set.univ : Set K).DefinableMap (Language.ring.sum Language.order)
        (fun v : Fin 1 → K ↦ γ (v 0)) ∧
      ContinuousOn γ (Set.Ioo 0 δ) ∧
      (∀ t ∈ Set.Ioo 0 δ, γ t ∈ X) ∧
      Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) :=
  exists_continuousOn_definable_curve_selection definableFun_add_orderedRing
    (fun z ↦ ⟨z / 2, add_halves z⟩) hX hx₀

/-- Nontrivial witness for `FirstOrder.Language.isPregeometry_dcl` and `acl_eq_dcl` on `(ℚ, ≤)`. -/
theorem exists_nontrivial_isPregeometry_dcl :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : LinearOrder M) (_ : DenselyOrdered M)
      (_ : L.Structure M) (_ : L.IsOrdered) (_ : L.OrderedStructure M) (_ : L.IsOMinimal M),
      Nontrivial M ∧ L.acl M = L.dcl M ∧ (L.dcl M).IsPregeometry := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact ⟨Language.order, ℚ, inferInstance, inferInstance, orderStructure ℚ, inferInstance,
    orderedStructure_orderStructure ℚ, isOMinimal_rat_order, inferInstance,
    acl_eq_dcl Language.order ℚ, isPregeometry_dcl⟩

/-- Nontrivial witness for `FirstOrder.Language.midpointEndpointSelector_mem` on `ℚ` with step
`e = 1` and `S = Set.Ioo 1 3`. -/
theorem exists_nontrivial_midpointEndpointSelector_mem :
    ∃ (M : Type) (_ : LinearOrder M) (_ : DenselyOrdered M) (_ : AddCommGroup M)
      (_ : IsOrderedAddMonoid M) (hdiv2 : ∀ z : M, ∃ w : M, w + w = z) (e : M) (S : Set M),
      Nontrivial M ∧ 0 < e ∧ midpointEndpointSelector hdiv2 e S ∈ S ∧
      midpointEndpointSelector hdiv2 e S ≠ 0 := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := orderedStructure_orderStructure ℚ
  have _ : Language.order.IsOMinimal ℚ := isOMinimal_rat_order
  let hdiv2 : ∀ z : ℚ, ∃ w : ℚ, w + w = z := fun z ↦ ⟨z / 2, add_halves z⟩
  have hS_def : (Set.univ : Set ℚ).Definable₁ Language.order (Set.Ioo (1 : ℚ) 3) :=
    ((Language.order.definableFun_const (Fin 1) (mem_univ (1 : ℚ))).definable_lt
      (Set.DefinableFun.proj Language.order)).inter
      ((Set.DefinableFun.proj Language.order).definable_lt
        (Language.order.definableFun_const (Fin 1) (mem_univ (3 : ℚ))))
  have hmem : midpointEndpointSelector hdiv2 1 (Set.Ioo (1 : ℚ) 3) ∈ Set.Ioo (1 : ℚ) 3 :=
    midpointEndpointSelector_mem (L := Language.order) hdiv2 one_pos hS_def ⟨2, by norm_num⟩
  exact ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance, hdiv2, 1, Set.Ioo 1 3,
    inferInstance, one_pos, hmem, ne_of_gt (zero_lt_one.trans hmem.1)⟩

/-- Nontrivial witness for `FirstOrder.Language.exists_definable_curve_selection` on `ℝ` in the
language of ordered rings `Language.ring.sum Language.order` for `X = {v : Fin 1 → ℝ | 0 < v 0}`
and `x₀ = ![0] ∈ closure X \ X`. -/
theorem exists_nontrivial_definable_curve_selection :
    ∃ (n : ℕ) (X : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) (δ : ℝ) (γ : ℝ → (Fin n → ℝ)),
      0 < δ ∧ x₀ ∈ closure X \ X ∧ ContinuousOn γ (Set.Ioo 0 δ) ∧
      (∀ t ∈ Set.Ioo 0 δ, γ t ∈ X) ∧
      Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := orderStructure ℝ
  have _ : (Language.ring.sum Language.order).IsOMinimal ℝ := isOMinimal_real_orderedRing
  let X : Set (Fin 1 → ℝ) := {v | 0 < v 0}
  have hX_def : (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order) X :=
    ((Language.ring.sum Language.order).definableFun_const (Fin 1) (mem_univ (0 : ℝ))).definable_lt
      (Set.DefinableFun.proj (Language.ring.sum Language.order))
  let x₀ : Fin 1 → ℝ := ![0]
  have hx₀ : x₀ ∈ closure X \ X := by
    refine ⟨mem_closure_iff.mpr fun U hU hx₀U ↦ ?_, by simp [X, x₀]⟩
    have hcont : Continuous (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) :=
      continuous_pi fun i ↦ by rw [Subsingleton.elim i 0]; exact continuous_id
    have hpre_open : IsOpen ((fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) ⁻¹' U) := hU.preimage hcont
    have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) ⁻¹' U := by
      change (![(0 : ℝ)] : Fin 1 → ℝ) ∈ U
      exact (rfl : (![(0 : ℝ)] : Fin 1 → ℝ) = x₀) ▸ hx₀U
    obtain ⟨t, ht_U, ht_pos⟩ := nonempty_nhds_inter_Ioi (hpre_open.mem_nhds h0_mem)
      (not_isMax_iff.mpr ⟨1, zero_lt_one⟩)
    exact ⟨![t], ht_U, ht_pos⟩
  obtain ⟨δ, γ, hδ, _, hγ_cont, hγ_X, hγ_lim⟩ :=
    exists_continuousOn_definable_curve_selection_orderedField hX_def hx₀
  exact ⟨1, X, x₀, δ, γ, hδ, hx₀, hγ_cont, hγ_X, hγ_lim⟩

end OrderedFieldSpecializationAndWitnesses

end FirstOrder.Language
