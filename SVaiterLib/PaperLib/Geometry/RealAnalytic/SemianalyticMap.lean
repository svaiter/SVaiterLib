/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Geometry/RealAnalytic/SemianalyticMap.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Geometry/RealAnalytic/SemianalyticMap.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import TauCeti.Geometry.RealAnalytic.Semianalytic.Manifold

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Topology.Instances.Irrational
import TauCeti.Geometry.RealAnalytic.Semianalytic.Real

/-!
# Products, Slices, and Semianalytic Maps

This module develops Cartesian product, coordinate-slice, and manifold locally finite union
stability for semianalytic sets, introduces local-domain and global semianalytic maps on real
normed spaces and charted spaces via their graphs, establishes their structural and algebraic
calculus together with real-analytic and semialgebraic bridges, and constructs the canonical
piecewise-analytic examples (`abs`, `max`, `min`), Dirichlet's rational indicator counterexample,
and the discrete hyperbola lattice witnessing failure of semianalyticity under unbounded linear
projection.

## Main declarations

* `TauCeti.IsAnalyticBooleanCombination.prod`, `TauCeti.SemianalyticAt.prod`,
  `TauCeti.IsSemianalytic.prod`, `TauCeti.isSemianalytic_prod_iff`: Cartesian products and
  coordinate slices (`preimage_prodMk_left`, `preimage_prodMk_right`) of semianalytic sets.
* `TauCeti.MSemianalyticAt.biUnion`, `TauCeti.MSemianalyticAt.biInter`,
  `TauCeti.IsMSemianalytic.biUnion`, `TauCeti.IsMSemianalytic.biInter`,
  `LocallyFinite.isMSemianalytic_iUnion`, `TauCeti.MSemianalyticAt.prod`,
  `TauCeti.IsMSemianalytic.prod`: finite set-indexed operations, unconditional locally finite
  unions, and boundaryless products for manifold semianalytic sets.
* `TauCeti.IsSemianalyticOn`, `TauCeti.IsSemianalyticMap`, `TauCeti.IsMSemianalyticOn`,
  `TauCeti.IsMSemianalyticMap`: semianalytic maps on domains and globally on real normed spaces and
  charted spaces via `Set.graphOn`.
* `TauCeti.IsSemianalyticOn.glue`, `TauCeti.IsMSemianalyticOn.glue`,
  `LocallyFinite.isSemianalyticOn_iUnion`, `TauCeti.IsSemianalyticOn.neg`,
  `TauCeti.IsSemianalyticOn.const_smul_of_ne_zero`, `TauCeti.IsSemianalyticOn.prodMk`,
  `TauCeti.IsSemianalyticOn.pi`, `TauCeti.IsSemianalyticMap.comp_analyticOnNhd`: piecewise gluing,
  locally finite domain unions, and graph-pullback operations on semianalytic maps.
* `AnalyticOnNhd.isSemianalyticOn`, `AnalyticOnNhd.isSemianalyticMap`,
  `ContinuousLinearMap.isSemianalyticMap`, `TauCeti.IsSemianalyticOn.const_smul`,
  `TauCeti.IsSemialgebraicOn.isSemianalyticOn`, `TauCeti.IsSemialgebraicMap.isSemianalyticMap`:
  bridges from real-analytic maps into finite-dimensional targets and from semialgebraic maps.
* `TauCeti.isSemianalyticMap_abs`, `TauCeti.isSemianalyticMap_max`,
  `TauCeti.isSemianalyticMap_min`, `TauCeti.not_analyticAt_abs_zero`,
  `TauCeti.not_isSemianalyticMap_ratIndicator`, `TauCeti.hyperbolaLatticeSet`,
  `TauCeti.isSemianalytic_hyperbolaLatticeSet`,
  `TauCeti.not_semianalyticAt_fst_image_hyperbolaLatticeSet`,
  `TauCeti.exists_isSemianalytic_graphOn_and_not_isSemianalytic`: piecewise-linear semianalytic
  maps, non-semianalyticity of `ℚ`'s indicator, and the discrete hyperbola lattice counterexample.
-/

public section

open Filter IsManifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Products, slices, and semianalytic maps on real normed spaces -/

section NormedSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Cartesian product of finite Boolean combinations of real-analytic sign conditions on `U₁`
and `U₂` is a finite Boolean combination of real-analytic sign conditions on `U₁ ×ˢ U₂`. -/
theorem IsAnalyticBooleanCombination.prod {U₁ t₁ : Set E} {U₂ t₂ : Set F}
    (ht₁ : IsAnalyticBooleanCombination U₁ t₁) (ht₂ : IsAnalyticBooleanCombination U₂ t₂) :
    IsAnalyticBooleanCombination (U₁ ×ˢ U₂) (t₁ ×ˢ t₂) := by
  have hprod : t₁ ×ˢ t₂ = Prod.fst ⁻¹' t₁ ∩ Prod.snd ⁻¹' t₂ := rfl
  rw [hprod]
  exact (ht₁.preimage ((ContinuousLinearMap.fst ℝ E F).analyticOnNhd (U₁ ×ˢ U₂))
      fun _ hp ↦ hp.1).inter
    (ht₂.preimage ((ContinuousLinearMap.snd ℝ E F).analyticOnNhd (U₁ ×ˢ U₂)) fun _ hp ↦ hp.2)

/-- If `s₁ ⊆ E` is semianalytic at `x₁` and `s₂ ⊆ F` is semianalytic at `x₂`, then `s₁ ×ˢ s₂` is
semianalytic at `(x₁, x₂)`. -/
theorem SemianalyticAt.prod {s₁ : Set E} {s₂ : Set F} {x₁ : E} {x₂ : F}
    (hs₁ : SemianalyticAt s₁ x₁) (hs₂ : SemianalyticAt s₂ x₂) :
    SemianalyticAt (s₁ ×ˢ s₂) (x₁, x₂) := by
  obtain ⟨U₁, hU₁, t₁, ht₁, h₁⟩ := semianalyticAt_def.1 hs₁
  obtain ⟨U₂, hU₂, t₂, ht₂, h₂⟩ := semianalyticAt_def.1 hs₂
  refine semianalyticAt_def.2 ⟨U₁ ×ˢ U₂, prod_mem_nhds hU₁ hU₂, t₁ ×ˢ t₂, ht₁.prod ht₂, ?_⟩
  rw [prod_inter_prod, h₁, h₂, prod_inter_prod]

/-- The Cartesian product of two semianalytic sets in real normed spaces is semianalytic. -/
protected theorem IsSemianalytic.prod {s₁ : Set E} {s₂ : Set F}
    (hs₁ : IsSemianalytic s₁) (hs₂ : IsSemianalytic s₂) : IsSemianalytic (s₁ ×ˢ s₂) :=
  isSemianalytic_iff.2 fun p ↦ (hs₁.semianalyticAt p.1).prod (hs₂.semianalyticAt p.2)

/-- If `s ⊆ E × F` is semianalytic at `(x₁, x₂)`, then `{y : F | (x₁, y) ∈ s}` is semianalytic at
`x₂`. -/
theorem SemianalyticAt.preimage_prodMk_left {s : Set (E × F)} {x₁ : E} {x₂ : F}
    (hs : SemianalyticAt s (x₁, x₂)) : SemianalyticAt {y : F | (x₁, y) ∈ s} x₂ :=
  hs.preimage (g := fun y : F ↦ (x₁, y)) (analyticAt_const.prod analyticAt_id)

/-- If `s ⊆ E × F` is semianalytic at `(x₁, x₂)`, then `{x : E | (x, x₂) ∈ s}` is semianalytic at
`x₁`. -/
theorem SemianalyticAt.preimage_prodMk_right {s : Set (E × F)} {x₁ : E} {x₂ : F}
    (hs : SemianalyticAt s (x₁, x₂)) : SemianalyticAt {x : E | (x, x₂) ∈ s} x₁ :=
  hs.preimage (g := fun x : E ↦ (x, x₂)) (analyticAt_id.prod analyticAt_const)

/-- Every vertical slice `{y : F | (x₁, y) ∈ s}` of a semianalytic subset `s ⊆ E × F` is
semianalytic in `F`. -/
protected theorem IsSemianalytic.preimage_prodMk_left {s : Set (E × F)}
    (hs : IsSemianalytic s) (x₁ : E) : IsSemianalytic {y : F | (x₁, y) ∈ s} :=
  isSemianalytic_iff.2 fun x₂ ↦ (hs.semianalyticAt (x₁, x₂)).preimage_prodMk_left

/-- Every horizontal slice `{x : E | (x, x₂) ∈ s}` of a semianalytic subset `s ⊆ E × F` is
semianalytic in `E`. -/
protected theorem IsSemianalytic.preimage_prodMk_right {s : Set (E × F)}
    (hs : IsSemianalytic s) (x₂ : F) : IsSemianalytic {x : E | (x, x₂) ∈ s} :=
  isSemianalytic_iff.2 fun x₁ ↦ (hs.semianalyticAt (x₁, x₂)).preimage_prodMk_right

/-- For nonempty subsets `s₁ ⊆ E` and `s₂ ⊆ F`, the product `s₁ ×ˢ s₂` is semianalytic if and only
if both `s₁` and `s₂` are semianalytic. -/
theorem isSemianalytic_prod_iff {s₁ : Set E} {s₂ : Set F}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) :
    IsSemianalytic (s₁ ×ˢ s₂) ↔ IsSemianalytic s₁ ∧ IsSemianalytic s₂ := by
  obtain ⟨x₁, hx₁⟩ := hs₁
  obtain ⟨x₂, hx₂⟩ := hs₂
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩
  · simpa [hx₂] using h.preimage_prodMk_right x₂
  · simpa [hx₁] using h.preimage_prodMk_left x₁

/-- A map `f : E → F` between real normed spaces is *semianalytic on* `s ⊆ E` if both its domain
`s` and its restricted graph `s.graphOn f ⊆ E × F` are semianalytic. -/
def IsSemianalyticOn (f : E → F) (s : Set E) : Prop :=
  IsSemianalytic s ∧ IsSemianalytic (s.graphOn f)

/-- Unfolding characterization of `IsSemianalyticOn`. -/
theorem isSemianalyticOn_def {f : E → F} {s : Set E} :
    IsSemianalyticOn f s ↔ IsSemianalytic s ∧ IsSemianalytic (s.graphOn f) := Iff.rfl

/-- If `f` is semianalytic on `s`, then `s` is a semianalytic set. -/
theorem IsSemianalyticOn.isSemianalytic_domain {f : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) : IsSemianalytic s := hf.1

/-- If `f` is semianalytic on `s`, then its restricted graph `s.graphOn f` is semianalytic. -/
theorem IsSemianalyticOn.isSemianalytic_graphOn {f : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) : IsSemianalytic (s.graphOn f) := hf.2

/-- A map `f : E → F` between real normed spaces is a *semianalytic map* if its global graph
`univ.graphOn f ⊆ E × F` is semianalytic. -/
def IsSemianalyticMap (f : E → F) : Prop :=
  IsSemianalytic (univ.graphOn f)

/-- Unfolding characterization of `IsSemianalyticMap`. -/
theorem isSemianalyticMap_def {f : E → F} :
    IsSemianalyticMap f ↔ IsSemianalytic (univ.graphOn f) := Iff.rfl

/-- Semianalyticity on `univ` is equivalent to being a global semianalytic map. -/
@[simp, grind =]
theorem isSemianalyticOn_univ {f : E → F} : IsSemianalyticOn f univ ↔ IsSemianalyticMap f := by
  simp [isSemianalyticOn_def, isSemianalyticMap_def]

/-- The global graph `univ.graphOn f` of a semianalytic map `f` is semianalytic. -/
theorem IsSemianalyticMap.isSemianalytic_graphOn {f : E → F}
    (hf : IsSemianalyticMap f) : IsSemianalytic (univ.graphOn f) := hf

/-- Every map between real normed spaces is semianalytic on the empty set. -/
@[simp]
theorem isSemianalyticOn_empty (f : E → F) : IsSemianalyticOn f ∅ := by
  simp [isSemianalyticOn_def]

/-- Restricting a map semianalytic on `s` to any semianalytic subset `t ⊆ s` preserves
semianalyticity. -/
theorem IsSemianalyticOn.mono {f : E → F} {s t : Set E}
    (hf : IsSemianalyticOn f s) (ht : IsSemianalytic t) (hts : t ⊆ s) : IsSemianalyticOn f t := by
  refine ⟨ht, ?_⟩
  have hgraph : t.graphOn f = s.graphOn f ∩ (t ×ˢ univ) := by
    ext ⟨x, y⟩; simp only [mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hxt, hfy⟩ ↦ ⟨⟨hts hxt, hfy⟩, hxt⟩, fun ⟨⟨_, hfy⟩, hxt⟩ ↦ ⟨hxt, hfy⟩⟩
  exact hgraph ▸ hf.isSemianalytic_graphOn.inter (ht.prod isSemianalytic_univ)

/-- A global semianalytic map is semianalytic on every semianalytic subset `s ⊆ E`. -/
theorem IsSemianalyticMap.isSemianalyticOn {f : E → F}
    (hf : IsSemianalyticMap f) {s : Set E} (hs : IsSemianalytic s) : IsSemianalyticOn f s :=
  (isSemianalyticOn_univ.2 hf).mono hs (subset_univ s)

/-- Semianalyticity of a map on `s` depends only on its values on `s`. -/
theorem IsSemianalyticOn.congr {f g : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) (h : s.EqOn f g) : IsSemianalyticOn g s :=
  ⟨hf.isSemianalytic_domain, Set.graphOn_inj.2 h ▸ hf.isSemianalytic_graphOn⟩

/-- Two maps agreeing on `s` have the same semianalyticity on `s`. -/
theorem isSemianalyticOn_congr {f g : E → F} {s : Set E} (h : s.EqOn f g) :
    IsSemianalyticOn f s ↔ IsSemianalyticOn g s :=
  ⟨fun hf ↦ hf.congr h, fun hg ↦ hg.congr h.symm⟩

/-- Piecewise gluing of semianalytic maps: if `f` is semianalytic on `s ∩ t`, `g` is semianalytic
on `s \ t`, and `h` agrees with `f` on `s ∩ t` and with `g` on `s \ t`, then `h` is semianalytic
on `s`. -/
theorem IsSemianalyticOn.glue {f g h : E → F} {s t : Set E}
    (hf : IsSemianalyticOn f (s ∩ t)) (hg : IsSemianalyticOn g (s \ t))
    (hft : (s ∩ t).EqOn h f) (hgt : (s \ t).EqOn h g) : IsSemianalyticOn h s := by
  have hh₁ := hf.congr hft.symm
  have hh₂ := hg.congr hgt.symm
  have hst : s = (s ∩ t) ∪ (s \ t) := (inter_union_sdiff s t).symm
  refine ⟨hst ▸ hh₁.isSemianalytic_domain.union hh₂.isSemianalytic_domain, ?_⟩
  rw [hst, Set.graphOn_union]
  exact hh₁.isSemianalytic_graphOn.union hh₂.isSemianalytic_graphOn

/-- If `(s i)` is a locally finite family of subsets of `E` and `f : E → F` is semianalytic on
every `s i`, then `f` is semianalytic on `⋃ i, s i`. -/
theorem _root_.LocallyFinite.isSemianalyticOn_iUnion {ι : Type*} {s : ι → Set E}
    (hfin : LocallyFinite s) {f : E → F} (hf : ∀ i, IsSemianalyticOn f (s i)) :
    IsSemianalyticOn f (⋃ i, s i) := by
  refine ⟨hfin.isSemianalytic_iUnion fun i ↦ (hf i).isSemianalytic_domain, ?_⟩
  have hgraph : (⋃ i, s i).graphOn f = ⋃ i, (s i).graphOn f := by ext ⟨x, y⟩; simp [mem_graphOn]
  have hfin_graph : LocallyFinite fun i ↦ (s i).graphOn f := fun ⟨x, y⟩ ↦ by
    obtain ⟨V, hV, hJ⟩ := hfin x
    exact ⟨V ×ˢ univ, prod_mem_nhds hV univ_mem,
      hJ.subset fun i ⟨p, hp⟩ ↦ ⟨p.1, (mem_graphOn.1 hp.1).1, hp.2.1⟩⟩
  exact hgraph ▸ hfin_graph.isSemianalytic_iUnion fun i ↦ (hf i).isSemianalytic_graphOn

end NormedSpaces

/-! ### Manifold semianalytic unions, products, and maps -/

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A finite set-indexed union of sets manifold semianalytic at `x` is manifold semianalytic at
`x`. -/
protected theorem MSemianalyticAt.biUnion {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} {x : M} (hs : ∀ i ∈ J, MSemianalyticAt I (s i) x) :
    MSemianalyticAt I (⋃ i ∈ J, s i) x := by
  simpa using (isSetAlgebra_setOf_mSemianalyticAt (I := I) x).biUnion_mem hJ.toFinset
    fun i hi ↦ hs i (hJ.mem_toFinset.1 hi)

/-- A finite set-indexed intersection of sets manifold semianalytic at `x` is manifold semianalytic
at `x`. -/
protected theorem MSemianalyticAt.biInter {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} {x : M} (hs : ∀ i ∈ J, MSemianalyticAt I (s i) x) :
    MSemianalyticAt I (⋂ i ∈ J, s i) x := by
  simpa using (isSetAlgebra_setOf_mSemianalyticAt (I := I) x).biInter_mem hJ.toFinset
    fun i hi ↦ hs i (hJ.mem_toFinset.1 hi)

/-- A finite set-indexed union of manifold semianalytic subsets is manifold semianalytic. -/
protected theorem IsMSemianalytic.biUnion {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} (hs : ∀ i ∈ J, IsMSemianalytic I (s i)) :
    IsMSemianalytic I (⋃ i ∈ J, s i) :=
  isMSemianalytic_iff.2 fun x ↦ .biUnion hJ fun i hi ↦ (hs i hi).mSemianalyticAt x

/-- A finite set-indexed intersection of manifold semianalytic subsets is manifold semianalytic. -/
protected theorem IsMSemianalytic.biInter {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {s : ι → Set M} (hs : ∀ i ∈ J, IsMSemianalytic I (s i)) :
    IsMSemianalytic I (⋂ i ∈ J, s i) :=
  isMSemianalytic_iff.2 fun x ↦ .biInter hJ fun i hi ↦ (hs i hi).mSemianalyticAt x

/-- The union of any locally finite family of manifold semianalytic subsets of a charted space is
manifold semianalytic, without boundarylessness assumptions on the model. -/
theorem _root_.LocallyFinite.isMSemianalytic_iUnion {ι : Type*} {s : ι → Set M}
    (hfin : LocallyFinite s) (hs : ∀ i, IsMSemianalytic I (s i)) :
    IsMSemianalytic I (⋃ i, s i) := by
  refine isMSemianalytic_iff.2 fun x ↦ ?_
  obtain ⟨V, hV, hJ⟩ := hfin x
  refine (MSemianalyticAt.biUnion hJ fun i _ ↦ (hs i).mSemianalyticAt x).congr ?_
  filter_upwards [hV] with y hy
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, _, hyi⟩ ↦ ⟨i, hyi⟩, fun ⟨i, hyi⟩ ↦ ⟨i, ⟨y, hyi, hy⟩, hyi⟩⟩

/-- On charted spaces modeled on boundaryless models `I` and `I'`, Cartesian products preserve
manifold semianalyticity at a point. -/
theorem MSemianalyticAt.prod [I.Boundaryless] [I'.Boundaryless]
    {s₁ : Set M} {s₂ : Set M'} {x₁ : M} {x₂ : M'}
    (hs₁ : MSemianalyticAt I s₁ x₁) (hs₂ : MSemianalyticAt I' s₂ x₂) :
    MSemianalyticAt (I.prod I') (s₁ ×ˢ s₂) (x₁, x₂) := by
  have hprod : s₁ ×ˢ s₂ = Prod.fst ⁻¹' s₁ ∩ Prod.snd ⁻¹' s₂ := rfl
  exact hprod ▸ (hs₁.preimage contMDiffAt_fst).inter (hs₂.preimage contMDiffAt_snd)

/-- On charted spaces modeled on boundaryless models `I` and `I'`, Cartesian products preserve
global manifold semianalyticity. -/
protected theorem IsMSemianalytic.prod [I.Boundaryless] [I'.Boundaryless]
    {s₁ : Set M} {s₂ : Set M'}
    (hs₁ : IsMSemianalytic I s₁) (hs₂ : IsMSemianalytic I' s₂) :
    IsMSemianalytic (I.prod I') (s₁ ×ˢ s₂) := by
  have hprod : s₁ ×ˢ s₂ = Prod.fst ⁻¹' s₁ ∩ Prod.snd ⁻¹' s₂ := rfl
  exact hprod ▸ (hs₁.preimage contMDiff_fst).inter (hs₂.preimage contMDiff_snd)

/-- On the product of two real normed spaces equipped with `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, manifold
semianalyticity at a point agrees with normed-space semianalyticity. -/
@[simp, grind =]
theorem mSemianalyticAt_prod_model_iff {s : Set (E × E')} {p : E × E'} :
    MSemianalyticAt (𝓘(ℝ, E).prod 𝓘(ℝ, E')) s p ↔ SemianalyticAt s p := by
  rw [mSemianalyticAt_def, extChartAt_prod]; simp

/-- On the product of two real normed spaces equipped with `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, global
manifold semianalyticity agrees with normed-space semianalyticity. -/
@[simp, grind =]
theorem isMSemianalytic_prod_model_iff {s : Set (E × E')} :
    IsMSemianalytic (𝓘(ℝ, E).prod 𝓘(ℝ, E')) s ↔ IsSemianalytic s := by
  simp only [isMSemianalytic_iff, isSemianalytic_iff, mSemianalyticAt_prod_model_iff]

/-- A map `f : M → M'` between charted spaces is *manifold semianalytic on* `s ⊆ M` if `s` is
manifold semianalytic with respect to `I` and `s.graphOn f ⊆ M × M'` is manifold semianalytic with
respect to `I.prod I'`. -/
def IsMSemianalyticOn (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (s : Set M) : Prop :=
  IsMSemianalytic I s ∧ IsMSemianalytic (I.prod I') (s.graphOn f)

/-- Unfolding characterization of `IsMSemianalyticOn`. -/
theorem isMSemianalyticOn_def {f : M → M'} {s : Set M} :
    IsMSemianalyticOn I I' f s ↔
      IsMSemianalytic I s ∧ IsMSemianalytic (I.prod I') (s.graphOn f) := Iff.rfl

/-- If `f` is manifold semianalytic on `s`, then `s` is manifold semianalytic. -/
theorem IsMSemianalyticOn.isMSemianalytic_domain {f : M → M'} {s : Set M}
    (hf : IsMSemianalyticOn I I' f s) : IsMSemianalytic I s := hf.1

/-- If `f` is manifold semianalytic on `s`, then `s.graphOn f` is manifold semianalytic with
respect to `I.prod I'`. -/
theorem IsMSemianalyticOn.isMSemianalytic_graphOn {f : M → M'} {s : Set M}
    (hf : IsMSemianalyticOn I I' f s) : IsMSemianalytic (I.prod I') (s.graphOn f) := hf.2

/-- A map `f : M → M'` between charted spaces is a *manifold semianalytic map* if its global graph
`univ.graphOn f ⊆ M × M'` is manifold semianalytic with respect to `I.prod I'`. -/
def IsMSemianalyticMap (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') : Prop :=
  IsMSemianalytic (I.prod I') (univ.graphOn f)

/-- Unfolding characterization of `IsMSemianalyticMap`. -/
theorem isMSemianalyticMap_def {f : M → M'} :
    IsMSemianalyticMap I I' f ↔ IsMSemianalytic (I.prod I') (univ.graphOn f) := Iff.rfl

/-- Manifold semianalyticity on `univ` is equivalent to being a global manifold semianalytic
map. -/
@[simp, grind =]
theorem isMSemianalyticOn_univ {f : M → M'} :
    IsMSemianalyticOn I I' f univ ↔ IsMSemianalyticMap I I' f := by
  simp [isMSemianalyticOn_def, isMSemianalyticMap_def]

/-- The global graph `univ.graphOn f` of a manifold semianalytic map is manifold semianalytic. -/
theorem IsMSemianalyticMap.isMSemianalytic_graphOn {f : M → M'}
    (hf : IsMSemianalyticMap I I' f) : IsMSemianalytic (I.prod I') (univ.graphOn f) := hf

/-- On real normed model spaces equipped with `𝓘(ℝ, E)` and `𝓘(ℝ, E')`, manifold semianalyticity on
a domain agrees with normed-space semianalyticity on that domain. -/
@[simp, grind =]
theorem isMSemianalyticOn_model_iff {f : E → E'} {s : Set E} :
    IsMSemianalyticOn 𝓘(ℝ, E) 𝓘(ℝ, E') f s ↔ IsSemianalyticOn f s := by
  simp [isMSemianalyticOn_def, isSemianalyticOn_def]

/-- On real normed model spaces equipped with `𝓘(ℝ, E)` and `𝓘(ℝ, E')`, being a manifold
semianalytic map agrees with being a normed-space semianalytic map. -/
@[simp, grind =]
theorem isMSemianalyticMap_model_iff {f : E → E'} :
    IsMSemianalyticMap 𝓘(ℝ, E) 𝓘(ℝ, E') f ↔ IsSemianalyticMap f := by
  simp [isMSemianalyticMap_def, isSemianalyticMap_def]

/-- Every map between charted spaces is manifold semianalytic on the empty set. -/
@[simp]
theorem isMSemianalyticOn_empty (f : M → M') : IsMSemianalyticOn I I' f ∅ := by
  simp [isMSemianalyticOn_def]

/-- Manifold semianalyticity of a map on `s` depends only on its values on `s`. -/
theorem IsMSemianalyticOn.congr {f g : M → M'} {s : Set M}
    (hf : IsMSemianalyticOn I I' f s) (h : s.EqOn f g) : IsMSemianalyticOn I I' g s :=
  ⟨hf.isMSemianalytic_domain, Set.graphOn_inj.2 h ▸ hf.isMSemianalytic_graphOn⟩

/-- Two maps agreeing on `s` have the same manifold semianalyticity on `s`. -/
theorem isMSemianalyticOn_congr {f g : M → M'} {s : Set M} (h : s.EqOn f g) :
    IsMSemianalyticOn I I' f s ↔ IsMSemianalyticOn I I' g s :=
  ⟨fun hf ↦ hf.congr h, fun hg ↦ hg.congr h.symm⟩

/-- On charted spaces modeled on boundaryless models `I` and `I'`, restricting a map manifold
semianalytic on `s` to a manifold semianalytic subset `t ⊆ s` preserves manifold
semianalyticity. -/
theorem IsMSemianalyticOn.mono [I.Boundaryless] [I'.Boundaryless] {f : M → M'} {s t : Set M}
    (hf : IsMSemianalyticOn I I' f s) (ht : IsMSemianalytic I t) (hts : t ⊆ s) :
    IsMSemianalyticOn I I' f t := by
  refine ⟨ht, ?_⟩
  have hgraph : t.graphOn f = s.graphOn f ∩ (t ×ˢ univ) := by
    ext ⟨x, y⟩; simp only [mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hxt, hfy⟩ ↦ ⟨⟨hts hxt, hfy⟩, hxt⟩, fun ⟨⟨_, hfy⟩, hxt⟩ ↦ ⟨hxt, hfy⟩⟩
  exact hgraph ▸ hf.isMSemianalytic_graphOn.inter (ht.prod isMSemianalytic_univ)

/-- On charted spaces modeled on boundaryless models `I` and `I'`, a global manifold semianalytic
map is manifold semianalytic on every manifold semianalytic subset `s ⊆ M`. -/
theorem IsMSemianalyticMap.isMSemianalyticOn [I.Boundaryless] [I'.Boundaryless]
    {f : M → M'} (hf : IsMSemianalyticMap I I' f) {s : Set M} (hs : IsMSemianalytic I s) :
    IsMSemianalyticOn I I' f s :=
  (isMSemianalyticOn_univ.2 hf).mono hs (subset_univ s)

/-- Piecewise gluing of manifold semianalytic maps on charted spaces, without boundarylessness
assumptions on the models. -/
theorem IsMSemianalyticOn.glue {f g h : M → M'} {s t : Set M}
    (hf : IsMSemianalyticOn I I' f (s ∩ t)) (hg : IsMSemianalyticOn I I' g (s \ t))
    (hft : (s ∩ t).EqOn h f) (hgt : (s \ t).EqOn h g) : IsMSemianalyticOn I I' h s := by
  have hh₁ := hf.congr hft.symm
  have hh₂ := hg.congr hgt.symm
  have hst : s = (s ∩ t) ∪ (s \ t) := (inter_union_sdiff s t).symm
  refine ⟨hst ▸ hh₁.isMSemianalytic_domain.union hh₂.isMSemianalytic_domain, ?_⟩
  rw [hst, Set.graphOn_union]
  exact hh₁.isMSemianalytic_graphOn.union hh₂.isMSemianalytic_graphOn

end Manifolds

/-! ### Algebraic operations and analytic/semialgebraic bridges -/

section NormedMapOperations

variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise negation preserves semianalyticity of a map on `s`. -/
theorem IsSemianalyticOn.neg {f : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) : IsSemianalyticOn (-f) s := by
  refine ⟨hf.isSemianalytic_domain, ?_⟩
  let L : E × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F).prod (-(ContinuousLinearMap.snd ℝ E F))
  have hgraph : s.graphOn (-f) = L ⁻¹' s.graphOn f := by
    ext ⟨x, y⟩; simp [L, mem_graphOn, neg_eq_iff_eq_neg]
  exact hgraph ▸ hf.isSemianalytic_graphOn.preimage (L.analyticOnNhd univ)

/-- Pointwise negation preserves global semianalytic maps. -/
theorem IsSemianalyticMap.neg {f : E → F} (hf : IsSemianalyticMap f) : IsSemianalyticMap (-f) :=
  isSemianalyticOn_univ.1 (isSemianalyticOn_univ.2 hf).neg

/-- Pointwise negation preserves and reflects `IsSemianalyticOn`. -/
@[simp, grind =]
theorem isSemianalyticOn_neg_iff {f : E → F} {s : Set E} :
    IsSemianalyticOn (-f) s ↔ IsSemianalyticOn f s :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsSemianalyticOn.neg⟩

/-- Pointwise negation preserves and reflects `IsSemianalyticMap`. -/
@[simp, grind =]
theorem isSemianalyticMap_neg_iff {f : E → F} : IsSemianalyticMap (-f) ↔ IsSemianalyticMap f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsSemianalyticMap.neg⟩

/-- Scaling a map semianalytic on `s` by a nonzero real scalar `c ≠ 0` preserves semianalyticity on
`s` without finite-dimensionality assumptions on the target space. -/
theorem IsSemianalyticOn.const_smul_of_ne_zero {f : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) {c : ℝ} (hc : c ≠ 0) : IsSemianalyticOn (c • f) s := by
  refine ⟨hf.isSemianalytic_domain, ?_⟩
  let L : E × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F).prod (c⁻¹ • ContinuousLinearMap.snd ℝ E F)
  have hgraph : s.graphOn (c • f) = L ⁻¹' s.graphOn f := by
    ext ⟨x, y⟩
    simp only [L, mem_graphOn, mem_preimage, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd', Pi.smul_apply]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by rw [← h, inv_smul_smul₀ hc],
      fun h ↦ by rw [h, smul_inv_smul₀ hc]⟩
  exact hgraph ▸ hf.isSemianalytic_graphOn.preimage (L.analyticOnNhd univ)

/-- Scaling a semianalytic map by a nonzero real scalar `c ≠ 0` yields a semianalytic map. -/
theorem IsSemianalyticMap.const_smul_of_ne_zero {f : E → F}
    (hf : IsSemianalyticMap f) {c : ℝ} (hc : c ≠ 0) : IsSemianalyticMap (c • f) :=
  isSemianalyticOn_univ.1 <| (isSemianalyticOn_univ.2 hf).const_smul_of_ne_zero hc

/-- Pairing two maps `f : E → F` and `g : E → G` semianalytic on `s` gives a map
`x ↦ (f x, g x)` semianalytic on `s`. -/
theorem IsSemianalyticOn.prodMk {f : E → F} {g : E → G} {s : Set E}
    (hf : IsSemianalyticOn f s) (hg : IsSemianalyticOn g s) :
    IsSemianalyticOn (fun x ↦ (f x, g x)) s := by
  refine ⟨hf.isSemianalytic_domain, ?_⟩
  let fstE : E × (F × G) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (F × G)
  let sndFG : E × (F × G) →L[ℝ] F × G := ContinuousLinearMap.snd ℝ E (F × G)
  let L : E × (F × G) →L[ℝ] (E × F) × (E × G) :=
    (fstE.prod ((ContinuousLinearMap.fst ℝ F G).comp sndFG)).prod
      (fstE.prod ((ContinuousLinearMap.snd ℝ F G).comp sndFG))
  have hgraph : s.graphOn (fun x ↦ (f x, g x)) = L ⁻¹' (s.graphOn f ×ˢ s.graphOn g) := by
    ext ⟨x, y, z⟩
    simp only [L, fstE, sndFG, mem_graphOn, mem_preimage, mem_prod,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', Prod.mk.injEq]
    tauto
  exact hgraph ▸
    (hf.isSemianalytic_graphOn.prod hg.isSemianalytic_graphOn).preimage (L.analyticOnNhd univ)

/-- Pairing two global semianalytic maps gives a global semianalytic map. -/
theorem IsSemianalyticMap.prodMk {f : E → F} {g : E → G}
    (hf : IsSemianalyticMap f) (hg : IsSemianalyticMap g) :
    IsSemianalyticMap (fun x ↦ (f x, g x)) :=
  isSemianalyticOn_univ.1 <| (isSemianalyticOn_univ.2 hf).prodMk (isSemianalyticOn_univ.2 hg)

/-- A map into a finite product `∀ j : J, F' j` of real normed spaces is semianalytic on a
semianalytic domain `s` whenever each coordinate `x ↦ f x j` is semianalytic on `s`. -/
theorem IsSemianalyticOn.pi {J : Type*} [Fintype J] {F' : J → Type*}
    [∀ j, NormedAddCommGroup (F' j)] [∀ j, NormedSpace ℝ (F' j)]
    {f : E → ∀ j, F' j} {s : Set E}
    (hs : IsSemianalytic s) (hf : ∀ j, IsSemianalyticOn (fun x ↦ f x j) s) :
    IsSemianalyticOn f s := by
  refine ⟨hs, ?_⟩
  let L (j : J) : E × (∀ i, F' i) →L[ℝ] E × F' j :=
    (ContinuousLinearMap.fst ℝ E (∀ i, F' i)).prod
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (∀ i, F' i)))
  have hgraph : s.graphOn f = (s ×ˢ univ) ∩ ⋂ j : J, L j ⁻¹' s.graphOn (fun x ↦ f x j) := by
    ext ⟨x, y⟩
    simp only [L, mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter,
      mem_preimage, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', funext_iff]
    exact ⟨fun ⟨hxs, hfy⟩ ↦ ⟨hxs, fun j ↦ ⟨hxs, hfy j⟩⟩,
      fun ⟨hxs, hj⟩ ↦ ⟨hxs, fun j ↦ (hj j).2⟩⟩
  exact hgraph ▸ (hs.prod isSemianalytic_univ).inter
    (IsSemianalytic.iInter fun j ↦
      (hf j).isSemianalytic_graphOn.preimage ((L j).analyticOnNhd univ))

/-- A map into a finite product `∀ j : J, F' j` of real normed spaces is a global semianalytic map
whenever each coordinate `x ↦ f x j` is a global semianalytic map. -/
theorem IsSemianalyticMap.pi {J : Type*} [Fintype J] {F' : J → Type*}
    [∀ j, NormedAddCommGroup (F' j)] [∀ j, NormedSpace ℝ (F' j)]
    {f : E → ∀ j, F' j} (hf : ∀ j, IsSemianalyticMap (fun x ↦ f x j)) : IsSemianalyticMap f :=
  isSemianalyticOn_univ.1 <| .pi isSemianalytic_univ fun j ↦ isSemianalyticOn_univ.2 (hf j)

/-- Precomposing a map `f : E → F` semianalytic on `s` with a globally real-analytic map
`h : E' → E` gives a map semianalytic on `h ⁻¹' s`. -/
theorem IsSemianalyticOn.comp_analyticOnNhd {f : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) {h : E' → E} (hh : AnalyticOnNhd ℝ h univ) :
    IsSemianalyticOn (f ∘ h) (h ⁻¹' s) := by
  refine ⟨hf.isSemianalytic_domain.preimage hh, ?_⟩
  have hmap : AnalyticOnNhd ℝ (fun p : E' × F ↦ (h p.1, p.2)) univ :=
    (hh.comp ((ContinuousLinearMap.fst ℝ E' F).analyticOnNhd univ) (mapsTo_univ _ _)).prod
      ((ContinuousLinearMap.snd ℝ E' F).analyticOnNhd univ)
  have hgraph : (h ⁻¹' s).graphOn (f ∘ h) = (fun p : E' × F ↦ (h p.1, p.2)) ⁻¹' s.graphOn f := by
    ext ⟨x, y⟩; simp [mem_graphOn]
  exact hgraph ▸ hf.isSemianalytic_graphOn.preimage hmap

/-- Precomposing a global semianalytic map `f : E → F` with a globally real-analytic map
`h : E' → E` gives a global semianalytic map `f ∘ h`. -/
theorem IsSemianalyticMap.comp_analyticOnNhd {f : E → F} {h : E' → E}
    (hf : IsSemianalyticMap f) (hh : AnalyticOnNhd ℝ h univ) : IsSemianalyticMap (f ∘ h) :=
  isSemianalyticOn_univ.1 <| (isSemianalyticOn_univ.2 hf).comp_analyticOnNhd hh

end NormedMapOperations

section FiniteDimensionalTarget

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `F` is finite-dimensional, `U ⊆ E` is open, `f : E → F` is real-analytic on `U`, and
`s ⊆ E` is semianalytic with `closure s ⊆ U`, then `f` is semianalytic on `s`. -/
theorem _root_.AnalyticOnNhd.isSemianalyticOn [FiniteDimensional ℝ F]
    {f : E → F} {U s : Set E} (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hs : IsSemianalytic s) (hcl : closure s ⊆ U) : IsSemianalyticOn f s := by
  refine ⟨hs, isSemianalytic_iff.2 fun ⟨x, y⟩ ↦ ?_⟩
  let e : F ≃L[ℝ] Fin (Module.finrank ℝ F) → ℝ :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  by_cases hx : x ∈ U
  · have hUV : U ×ˢ (univ : Set F) ∈ 𝓝 (x, y) := prod_mem_nhds (hU.mem_nhds hx) univ_mem
    have hdiff : AnalyticOnNhd ℝ (fun p : E × F ↦ p.2 - f p.1) (U ×ˢ univ) :=
      ((ContinuousLinearMap.snd ℝ E F).analyticOnNhd (U ×ˢ univ)).sub
        (hf.comp ((ContinuousLinearMap.fst ℝ E F).analyticOnNhd (U ×ˢ univ)) fun _ hp ↦ hp.1)
    have hcoord (i : Fin (Module.finrank ℝ F)) :
        AnalyticOnNhd ℝ (fun p : E × F ↦ e (p.2 - f p.1) i) (U ×ˢ univ) :=
      (((ContinuousLinearMap.proj i).comp
        (e : F →L[ℝ] Fin (Module.finrank ℝ F) → ℝ)).analyticOnNhd univ).comp hdiff (mapsTo_univ _ _)
    let t : Set (E × F) := ⋂ i, {p : E × F | e (p.2 - f p.1) i = 0}
    have ht : IsAnalyticBooleanCombination (U ×ˢ univ) t :=
      .iInter fun i ↦ isAnalyticBooleanCombination_setOf_eq_zero (hcoord i)
    have ht_at : SemianalyticAt t (x, y) := semianalyticAt_def.2 ⟨U ×ˢ univ, hUV, t, ht, rfl⟩
    have hgraph : s.graphOn f = (s ×ˢ univ) ∩ t := by
      ext ⟨x', y'⟩
      simp only [t, mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter,
        mem_ofPred_eq]
      exact and_congr_right fun _ ↦ ⟨by rintro rfl i; simp,
        fun h ↦ (sub_eq_zero.1 (e.injective (by ext i; simpa using h i))).symm⟩
    exact hgraph ▸ ((hs.prod isSemianalytic_univ).semianalyticAt (x, y)).inter ht_at
  · have hxcl : x ∉ closure s := fun hmem ↦ hx (hcl hmem)
    have hW : (closure s)ᶜ ×ˢ (univ : Set F) ∈ 𝓝 (x, y) :=
      prod_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxcl) univ_mem
    refine semianalyticAt_empty.congr ?_
    filter_upwards [hW] with ⟨x', y'⟩ ⟨hx', _⟩
    simp only [mem_empty_iff_false, mem_graphOn, false_iff, not_and]
    exact fun hxs _ ↦ hx' (subset_closure hxs)

/-- Every globally real-analytic map `f : E → F` into a finite-dimensional real normed space `F` is
a semianalytic map. -/
theorem _root_.AnalyticOnNhd.isSemianalyticMap [FiniteDimensional ℝ F]
    {f : E → F} (hf : AnalyticOnNhd ℝ f univ) : IsSemianalyticMap f :=
  isSemianalyticOn_univ.1 <| hf.isSemianalyticOn isOpen_univ isSemianalytic_univ (subset_univ _)

/-- Every constant map into a finite-dimensional real normed space is a semianalytic map. -/
@[simp]
theorem isSemianalyticMap_const [FiniteDimensional ℝ F] (y : F) :
    IsSemianalyticMap (fun _ : E ↦ y) := analyticOnNhd_const.isSemianalyticMap

/-- Every constant map into a finite-dimensional real normed space is semianalytic on any
semianalytic domain `s ⊆ E`. -/
theorem IsSemianalyticOn.const [FiniteDimensional ℝ F] {s : Set E}
    (hs : IsSemianalytic s) (y : F) : IsSemianalyticOn (fun _ : E ↦ y) s :=
  (isSemianalyticMap_const y).isSemianalyticOn hs

/-- The identity map on a finite-dimensional real normed space is a semianalytic map. -/
@[simp]
theorem isSemianalyticMap_id [FiniteDimensional ℝ E] : IsSemianalyticMap (id : E → E) :=
  analyticOnNhd_id.isSemianalyticMap

/-- Every continuous linear map `L : E →L[ℝ] F` into a finite-dimensional real normed space `F` is
a semianalytic map. -/
theorem _root_.ContinuousLinearMap.isSemianalyticMap [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) : IsSemianalyticMap L := (L.analyticOnNhd univ).isSemianalyticMap

/-- Every continuous linear map `L : E →L[ℝ] F` into a finite-dimensional real normed space `F` is
semianalytic on any semianalytic domain `s ⊆ E`. -/
theorem _root_.ContinuousLinearMap.isSemianalyticOn [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) {s : Set E} (hs : IsSemianalytic s) : IsSemianalyticOn L s :=
  L.isSemianalyticMap.isSemianalyticOn hs

/-- When the target space `F` is finite-dimensional, scaling a map semianalytic on `s` by any real
scalar `c : ℝ` (including `c = 0`) preserves semianalyticity on `s`. -/
theorem IsSemianalyticOn.const_smul [FiniteDimensional ℝ F] {f : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) (c : ℝ) : IsSemianalyticOn (c • f) s := by
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_smul, Pi.zero_def] using IsSemianalyticOn.const hf.isSemianalytic_domain 0
  · exact hf.const_smul_of_ne_zero hc

/-- When the target space `F` is finite-dimensional, scaling a semianalytic map by any real scalar
`c : ℝ` yields a semianalytic map. -/
theorem IsSemianalyticMap.const_smul [FiniteDimensional ℝ F] {f : E → F}
    (hf : IsSemianalyticMap f) (c : ℝ) : IsSemianalyticMap (c • f) :=
  isSemianalyticOn_univ.1 <| (isSemianalyticOn_univ.2 hf).const_smul c

end FiniteDimensionalTarget

section SemialgebraicBridge

/-- Every map `f : (σ → ℝ) → (τ → ℝ)` between finite-dimensional real coordinate spaces that is
semialgebraic on `s` is semianalytic on `s`. -/
theorem IsSemialgebraicOn.isSemianalyticOn {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : (σ → ℝ) → (τ → ℝ)} {s : Set (σ → ℝ)} (hf : IsSemialgebraicOn f s) :
    IsSemianalyticOn f s := by
  refine ⟨hf.isSemialgebraic.isSemianalytic, ?_⟩
  let L : (σ → ℝ) × (τ → ℝ) →L[ℝ] σ ⊕ τ → ℝ :=
    ContinuousLinearMap.pi fun k ↦ match k with
      | Sum.inl i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (σ → ℝ) (τ → ℝ))
      | Sum.inr j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (σ → ℝ) (τ → ℝ))
  have hgraph : s.graphOn f =
      L ⁻¹' (Equiv.sumArrowEquivProdArrow σ τ ℝ ⁻¹' s.graphOn f) := by
    ext ⟨x, y⟩
    have hinl : L (x, y) ∘ Sum.inl = x := by ext i; simp [L]
    have hinr : L (x, y) ∘ Sum.inr = y := by ext j; simp [L]
    rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn, mem_graphOn, hinl, hinr]
  exact hgraph ▸ hf.graph.isSemianalytic.preimage (L.analyticOnNhd univ)

/-- Every semialgebraic map `f : (σ → ℝ) → (τ → ℝ)` between finite-dimensional real coordinate
spaces is a semianalytic map. -/
theorem IsSemialgebraicMap.isSemianalyticMap {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : (σ → ℝ) → (τ → ℝ)} (hf : IsSemialgebraicMap f) : IsSemianalyticMap f :=
  isSemianalyticOn_univ.1 (isSemialgebraicOn_univ.2 hf).isSemianalyticOn

end SemialgebraicBridge

/-! ### Piecewise-analytic examples and failure of unbounded semianalytic projection -/

/-- The real absolute-value map `abs : ℝ → ℝ` is a global semianalytic map. -/
theorem isSemianalyticMap_abs : IsSemianalyticMap (abs : ℝ → ℝ) := by
  rw [← isSemianalyticOn_univ]
  have ht : IsSemianalytic {x : ℝ | 0 < x} := analyticOnNhd_id.isSemianalytic_setOf_pos
  exact IsSemianalyticOn.glue (f := id) (g := -id) (t := {x : ℝ | 0 < x})
    (isSemianalyticMap_id.isSemianalyticOn (isSemianalytic_univ.inter ht))
    (isSemianalyticMap_id.neg.isSemianalyticOn (isSemianalytic_univ.sdiff ht))
    (fun x ⟨_, hx⟩ ↦ abs_of_pos hx) (fun x ⟨_, hx⟩ ↦ abs_of_nonpos (not_lt.1 hx))

/-- The binary maximum map `(x, y) ↦ max x y` on `ℝ × ℝ` is a global semianalytic map. -/
theorem isSemianalyticMap_max : IsSemianalyticMap (fun p : ℝ × ℝ ↦ max p.1 p.2) := by
  rw [← isSemianalyticOn_univ]
  have ht : IsSemianalytic {p : ℝ × ℝ | 0 < p.2 - p.1} :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ).sub
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd univ)).isSemianalytic_setOf_pos
  exact IsSemianalyticOn.glue (f := Prod.snd) (g := Prod.fst) (t := {p : ℝ × ℝ | 0 < p.2 - p.1})
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).isSemianalyticOn (isSemianalytic_univ.inter ht))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).isSemianalyticOn (isSemianalytic_univ.sdiff ht))
    (fun ⟨_, _⟩ ⟨_, hxy⟩ ↦ max_eq_right (sub_pos.1 hxy).le)
    (fun ⟨_, _⟩ ⟨_, hxy⟩ ↦ max_eq_left (sub_nonpos.1 (not_lt.1 hxy)))

/-- The binary minimum map `(x, y) ↦ min x y` on `ℝ × ℝ` is a global semianalytic map. -/
theorem isSemianalyticMap_min : IsSemianalyticMap (fun p : ℝ × ℝ ↦ min p.1 p.2) := by
  rw [← isSemianalyticOn_univ]
  have ht : IsSemianalytic {p : ℝ × ℝ | 0 < p.2 - p.1} :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd univ).sub
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd univ)).isSemianalytic_setOf_pos
  exact IsSemianalyticOn.glue (f := Prod.fst) (g := Prod.snd) (t := {p : ℝ × ℝ | 0 < p.2 - p.1})
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).isSemianalyticOn (isSemianalytic_univ.inter ht))
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).isSemianalyticOn (isSemianalytic_univ.sdiff ht))
    (fun ⟨_, _⟩ ⟨_, hxy⟩ ↦ min_eq_left (sub_pos.1 hxy).le)
    (fun ⟨_, _⟩ ⟨_, hxy⟩ ↦ min_eq_right (sub_nonpos.1 (not_lt.1 hxy)))

/-- The absolute-value map `abs : ℝ → ℝ` is not real-analytic at `0`. -/
theorem not_analyticAt_abs_zero : ¬ AnalyticAt ℝ (abs : ℝ → ℝ) 0 :=
  fun h ↦ not_differentiableAt_abs_zero h.differentiableAt

/-- There exists a global semianalytic map `ℝ → ℝ` that is not globally real-analytic. -/
theorem exists_isSemianalyticMap_and_not_analyticOnNhd :
    ∃ f : ℝ → ℝ, IsSemianalyticMap f ∧ ¬ AnalyticOnNhd ℝ f univ :=
  ⟨abs, isSemianalyticMap_abs, fun h ↦ not_analyticAt_abs_zero (h 0 (mem_univ 0))⟩

/-- Dirichlet's indicator function of `ℚ ⊆ ℝ` is not a semianalytic map. -/
theorem not_isSemianalyticMap_ratIndicator :
    ¬ IsSemianalyticMap ((Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ)) := by
  intro hf
  have hslice := hf.isSemianalytic_graphOn.preimage_prodMk_right (1 : ℝ)
  have heq : {x : ℝ | (x, (1 : ℝ)) ∈
      univ.graphOn ((Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ))} =
      Set.range ((↑) : ℚ → ℝ) := by
    ext x; by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> simp [mem_graphOn, hx]
  rw [heq] at hslice
  have hfront : frontier (Set.range ((↑) : ℚ → ℝ)) = univ := by
    rw [frontier_eq_closure_inter_closure, Rat.denseRange_cast.closure_eq]
    have hirr : (Set.range ((↑) : ℚ → ℝ))ᶜ = {x : ℝ | Irrational x} := rfl
    rw [hirr, dense_irrational.closure_eq, univ_inter]
  have hdisc := hfront ▸ hslice.isDiscrete_frontier
  obtain ⟨U, hUopen, hU0⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hdisc 0 (mem_univ 0)
  rw [inter_univ] at hU0
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 (hU0 ▸ hUopen) 0 rfl
  have hmem : r / 2 = 0 := mem_singleton_iff.1 <| hrsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  linarith

/-- There exists a function `ℝ → ℝ` that is not a semianalytic map. -/
theorem exists_not_isSemianalyticMap_real : ∃ f : ℝ → ℝ, ¬ IsSemianalyticMap f :=
  ⟨(Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ), not_isSemianalyticMap_ratIndicator⟩

/-- The discrete hyperbola lattice `⋃ n : ℕ, {(((n : ℝ) + 1)⁻¹, (n : ℝ) + 1)}` in `ℝ × ℝ`, whose
first-coordinate projection `{((n : ℝ) + 1)⁻¹ | n : ℕ}` accumulates at `0` and fails to be
semianalytic at `0`. -/
noncomputable def hyperbolaLatticeSet : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, {(((n : ℝ) + 1)⁻¹, (n : ℝ) + 1)}

/-- Unfolding identity for `hyperbolaLatticeSet`. -/
theorem hyperbolaLatticeSet_def :
    hyperbolaLatticeSet = ⋃ n : ℕ, {(((n : ℝ) + 1)⁻¹, (n : ℝ) + 1)} := (rfl)

/-- Membership characterization for `hyperbolaLatticeSet`. -/
@[simp, grind =]
theorem mem_hyperbolaLatticeSet {p : ℝ × ℝ} :
    p ∈ hyperbolaLatticeSet ↔ ∃ n : ℕ, p = (((n : ℝ) + 1)⁻¹, (n : ℝ) + 1) := by
  simp [hyperbolaLatticeSet_def, eq_comm]

/-- The discrete hyperbola lattice `hyperbolaLatticeSet` is globally semianalytic in `ℝ × ℝ`. -/
theorem isSemianalytic_hyperbolaLatticeSet : IsSemianalytic hyperbolaLatticeSet := by
  rw [hyperbolaLatticeSet_def]
  have hlf : LocallyFinite fun n : ℕ ↦ ({(((n : ℝ) + 1)⁻¹, (n : ℝ) + 1)} : Set (ℝ × ℝ)) := by
    rintro ⟨x₀, y₀⟩
    obtain ⟨N, hN⟩ := exists_nat_gt y₀
    refine ⟨Prod.snd ⁻¹' Iio (y₀ + 1), (isOpen_Iio.preimage continuous_snd).mem_nhds (by simp),
      (Finset.finite_toSet (Finset.range N)).subset fun n ⟨p, hp, hpV⟩ ↦ ?_⟩
    rw [mem_singleton_iff] at hp; subst hp
    have hn_lt : (n : ℝ) < N := by simp only [mem_preimage, mem_Iio] at hpV; linarith
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.cast_lt.1 hn_lt))
  refine hlf.isSemianalytic_iUnion fun n ↦ ?_
  have hpt : ({(((n : ℝ) + 1)⁻¹, (n : ℝ) + 1)} : Set (ℝ × ℝ)) =
      {x : ℝ | x - ((n : ℝ) + 1)⁻¹ = 0} ×ˢ {y : ℝ | y - ((n : ℝ) + 1) = 0} := by
    ext ⟨x, y⟩; simp [sub_eq_zero]
  exact hpt ▸ ((analyticOnNhd_id.sub analyticOnNhd_const).isSemianalytic_setOf_eq_zero).prod
    ((analyticOnNhd_id.sub analyticOnNhd_const).isSemianalytic_setOf_eq_zero)

/-- `hyperbolaLatticeSet` is the restricted graph of `Inv.inv : ℝ → ℝ` over the reciprocal sequence
`⋃ n : ℕ, {((n : ℝ) + 1)⁻¹}`. -/
theorem hyperbolaLatticeSet_eq_graphOn :
    hyperbolaLatticeSet = (⋃ n : ℕ, {((n : ℝ) + 1)⁻¹}).graphOn Inv.inv := by
  ext ⟨x, y⟩
  simp only [mem_hyperbolaLatticeSet, mem_graphOn, mem_iUnion, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨⟨n, rfl⟩, inv_inv ((n : ℝ) + 1)⟩
  · rintro ⟨⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl, inv_inv ((n : ℝ) + 1)⟩

/-- The first-coordinate projection of `hyperbolaLatticeSet` is `⋃ n : ℕ, {((n : ℝ) + 1)⁻¹}`. -/
theorem fst_image_hyperbolaLatticeSet :
    Prod.fst '' hyperbolaLatticeSet = ⋃ n : ℕ, {((n : ℝ) + 1)⁻¹} := by
  ext x; simp [Prod.ext_iff, eq_comm]

/-- The first-coordinate projection `Prod.fst '' hyperbolaLatticeSet` is not semianalytic at
`0 : ℝ`. -/
theorem not_semianalyticAt_fst_image_hyperbolaLatticeSet :
    ¬ SemianalyticAt (Prod.fst '' hyperbolaLatticeSet) 0 := by
  rw [fst_image_hyperbolaLatticeSet]
  intro hs
  obtain ⟨a, b, h0ab, -, C, hC⟩ := hs.exists_Ioo_mem_iff_sign_mem univ_mem
  obtain ⟨n, hn⟩ := exists_nat_gt b⁻¹
  set y₁ : ℝ := ((n : ℝ) + 1)⁻¹
  set y₂ : ℝ := ((n : ℝ) + 3 / 2)⁻¹
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hn32 : 0 < (n : ℝ) + 3 / 2 := by positivity
  have hy₁_pos : 0 < y₁ := inv_pos.2 hn1
  have hy₂_pos : 0 < y₂ := inv_pos.2 hn32
  have hy₁_lt_b : y₁ < b := (inv_lt_comm₀ h0ab.2 hn1).1 (by linarith)
  have hy₂_lt_y₁ : y₂ < y₁ := (inv_lt_inv₀ hn32 hn1).2 (by linarith)
  have hy₁_mem : y₁ ∈ Ioo a b := ⟨h0ab.1.trans hy₁_pos, hy₁_lt_b⟩
  have hy₂_mem : y₂ ∈ Ioo a b := ⟨h0ab.1.trans hy₂_pos, hy₂_lt_y₁.trans hy₁_lt_b⟩
  have hsgn : SignType.sign (y₁ - 0) = SignType.sign (y₂ - 0) := by
    rw [sub_zero, sub_zero, sign_pos hy₁_pos, sign_pos hy₂_pos]
  have hy₂D : y₂ ∈ (⋃ k : ℕ, {(((k : ℝ) + 1)⁻¹ : ℝ)}) :=
    (hC y₂ hy₂_mem).2 (hsgn ▸ (hC y₁ hy₁_mem).1 (mem_iUnion.2 ⟨n, rfl⟩))
  obtain ⟨m, hm⟩ := mem_iUnion.1 hy₂D
  have heq : (n : ℝ) + 3 / 2 = (m : ℝ) + 1 := inv_inj.1 (mem_singleton_iff.1 hm)
  have heqZ : 2 * (n : ℤ) + 3 = 2 * (m : ℤ) + 2 := by
    exact_mod_cast (show (2 * (n : ℤ) + 3 : ℝ) = (2 * (m : ℤ) + 2 : ℝ) by push_cast; linarith)
  omega

/-- The first-coordinate projection `Prod.fst '' hyperbolaLatticeSet` is not globally semianalytic
in `ℝ`. -/
theorem not_isSemianalytic_fst_image_hyperbolaLatticeSet :
    ¬ IsSemianalytic (Prod.fst '' hyperbolaLatticeSet) :=
  fun h ↦ not_semianalyticAt_fst_image_hyperbolaLatticeSet (h.semianalyticAt 0)

/-- Semianalyticity of the restricted graph `s.graphOn f` alone does not imply semianalyticity of
the domain `s`, justifying the explicit domain requirement in `IsSemianalyticOn`. -/
theorem exists_isSemianalytic_graphOn_and_not_isSemianalytic :
    ∃ (s : Set ℝ) (f : ℝ → ℝ), IsSemianalytic (s.graphOn f) ∧ ¬ IsSemianalytic s := by
  refine ⟨Prod.fst '' hyperbolaLatticeSet, Inv.inv, ?_,
    not_isSemianalytic_fst_image_hyperbolaLatticeSet⟩
  rw [fst_image_hyperbolaLatticeSet, ← hyperbolaLatticeSet_eq_graphOn]
  exact isSemianalytic_hyperbolaLatticeSet

end TauCeti

end
