import Mathlib

/-!
# Stratifications, Whitney (a), variational stratifications

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §4.1–4.2 (s:tame): `C^r` submanifolds, tangent spaces, `C^r` stratifications,
the Whitney-(a) property, Riemannian gradients on strata, and Definition 6 (def:projectionFormula, variational
stratification).

## Main definitions

* `SVaiterLib.Conservative.tangentSpace M x`: the tangent space `T_x M`, defined for any set `M ⊆ E` as the
  linear span of Mathlib's (Bouligand) tangent cone `tangentConeAt ℝ M x`. For an embedded `C¹` submanifold this
  is the usual tangent space (the tangent cone of a `C¹` graph at a point is the graph of the differential).
* `SVaiterLib.Conservative.IsSubmanifold r M`: `M` is an embedded `C^r` submanifold of `E`: near each of its
  points it is the graph of a `C^r` map `T → Tᗮ` over some linear subspace `T` (Mathlib has no embedded
  submanifold API; this local-graph form is the elementary characterization of embedded submanifolds of a
  Euclidean space, and the one used in stratification theory).
* `SVaiterLib.Conservative.IsCrOn r f M`: `f` is `C^r` on `M`: near each point of `M`, `f` agrees on `M` with a
  `C^r` function defined on an open set of `E` (for an embedded submanifold this is equivalent to `f|M` being
  `C^r` as a function on the manifold).
* `SVaiterLib.Conservative.stratumGrad M f x`: the Riemannian gradient `grad_M f (x)`, the orthogonal projection on
  `T_x M` of the gradient of any local differentiable extension of `f|M` (independent of the extension:
  `stratumGrad_eq`).
* `SVaiterLib.Conservative.IsStratification r M`: a finite family `M : Fin n → Set E` of `C^r` submanifolds
  partitioning `E` with the frontier condition.
* `SVaiterLib.Conservative.HasWhitneyA M`: the Whitney-(a) property, with convergence in the Grassmannian
  expressed as convergence of the orthogonal projections in operator norm.
* `SVaiterLib.Conservative.HasVariationalStratification r f D`: Definition 6 (def:projectionFormula).

## Main results

* `SVaiterLib.Conservative.tangentConeAt_eq_of_chart`, `IsSubmanifold.coe_tangentSpace`: for a `C¹` submanifold
  the tangent cone is the linear subspace `{v | P_{Tᗮ} v = Dg (P_T v)}` (graph of the differential of a chart),
  so `tangentSpace` is the usual tangent space.
* `SVaiterLib.Conservative.IsSubmanifold.measure_diff_interior`: the non-interior points of a `C¹` submanifold
  form a Lebesgue-null set.
* `SVaiterLib.Conservative.stratumGrad_eq`: the Riemannian gradient does not depend on the local extension.
* `SVaiterLib.Conservative.deriv_mem_tangentConeAt`: if `γ` is differentiable at `t` and `t` is a right
  accumulation point of `γ⁻¹(M)`, then `γ'(t) ∈ tangentConeAt ℝ M (γ t)`.
* `SVaiterLib.Conservative.countable_not_accPt`: the points of `S ⊆ ℝ` that are not right accumulation points
  of `S` form a countable set (the countability argument of the proof of Theorem 4).
* `SVaiterLib.Conservative.ae_deriv_mem_tangentSpace`: for `γ` absolutely continuous on `[0, 1]` and any
  `M ⊆ E`, for almost every `t ∈ [0, 1]` with `γ t ∈ M`, `γ'(t) ∈ T_{γ t} M`.
* `SVaiterLib.Conservative.deriv_comp_eq_inner_stratumGrad`: at such `t`, if `f` is differentiable along `M`,
  `(f ∘ γ)'(t) = ⟪grad_M f (γ t), γ'(t)⟫`.

## Conventions

* Strata are indexed by `Fin n`. Empty strata are allowed (they are harmless and can be dropped).
* The frontier condition is stated as `M j ⊆ closure (M i) \ M i`, "`M j` is contained in the boundary of
  `M i`" in the paper's words (for disjoint `M i`, `M j` this is `M j ⊆ closure (M i)`).
* The lemmas on tangent cones hold for arbitrary sets `M`: the submanifold structure is not needed for the
  chain rule along curves (only for the geometry of §4).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Tangent spaces and submanifolds -/

/-- The tangent space `T_x M` of `M ⊆ E` at `x`: the linear span of the tangent cone of `M` at `x`. For an
embedded `C¹` submanifold this is the usual tangent space. -/
noncomputable def tangentSpace (M : Set E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (tangentConeAt ℝ M x)

theorem tangentConeAt_subset_tangentSpace (M : Set E) (x : E) :
    tangentConeAt ℝ M x ⊆ tangentSpace M x :=
  Submodule.subset_span

/-- The tangent space only depends on the germ of `M` at `x`. -/
theorem tangentSpace_inter_nhds {M U : Set E} {x : E} (hU : U ∈ 𝓝 x) :
    tangentSpace (M ∩ U) x = tangentSpace M x := by
  rw [tangentSpace, tangentSpace, tangentConeAt_inter_nhds hU]

/-- At an interior point the tangent space is the whole space. -/
theorem tangentSpace_of_mem_nhds {M : Set E} {x : E} (hM : M ∈ 𝓝 x) : tangentSpace M x = ⊤ := by
  rw [tangentSpace, tangentConeAt_of_mem_nhds hM, Submodule.span_univ]

/-- **Embedded `C^r` submanifold** of `E` (`r ≥ 1` in the paper): near each of its points `x`, `M` is the graph
of a `C^r` map `g : T → Tᗮ` over a linear subspace `T`, i.e. there is an open `U ∋ x` with
`M ∩ U = {y ∈ U | P_{Tᗮ} y = g (P_T y)}`. -/
def IsSubmanifold (r : ℕ) (M : Set E) : Prop :=
  ∀ x ∈ M, ∃ (T : Submodule ℝ E) (_ : T.HasOrthogonalProjection) (g : T → Tᗮ) (U : Set E),
    IsOpen U ∧ x ∈ U ∧ ContDiff ℝ r g ∧
      M ∩ U = {y ∈ U | Tᗮ.orthogonalProjectionOnto y = g (T.orthogonalProjectionOnto y)}

theorem eq_zero_of_top_orthogonal (v : (⊤ : Submodule ℝ E)ᗮ) : v = 0 := Subtype.ext (by
  simpa using Submodule.inner_right_of_mem_orthogonal (K := ⊤) (Submodule.mem_top (x := (v : E))) v.2)

/-- An open set is a `C^r` submanifold (chart over `T = E`). -/
theorem IsOpen.isSubmanifold [FiniteDimensional ℝ E] {M : Set E} (hM : IsOpen M) (r : ℕ) :
    IsSubmanifold r M := by
  intro x hx
  refine ⟨⊤, inferInstance, fun _ ↦ 0, M, hM, hx, contDiff_const, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, and_self_iff, iff_self_and]
  intro _
  exact (eq_zero_of_top_orthogonal _).trans (eq_zero_of_top_orthogonal _).symm

/-- The non-interior points of a `C¹` submanifold form a Lebesgue-null set: near such a point the chart is over
a proper subspace `T`, and `M` is locally the image of `T` (a null set) by a `C¹` map. -/
theorem IsSubmanifold.measure_diff_interior [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℕ} (hr : 1 ≤ r) {M : Set E} (hM : IsSubmanifold r M) :
    μ (M \ interior M) = 0 := by
  apply measure_null_of_locally_null
  rintro x ⟨hxM, hxi⟩
  obtain ⟨T, _, g, U, hU, hxU, hg, hMU⟩ := hM x hxM
  refine ⟨M ∩ U, mem_of_superset (inter_mem_nhdsWithin _ (hU.mem_nhds hxU))
    fun y hy ↦ ⟨hy.1.1, hy.2⟩, ?_⟩
  have hT : T ≠ ⊤ := by
    rintro rfl
    refine hxi (interior_mono (fun y hy ↦ ?_) (hU.interior_eq.symm ▸ hxU))
    have : y ∈ M ∩ U := by
      rw [hMU]
      exact ⟨hy, (eq_zero_of_top_orthogonal _).trans (eq_zero_of_top_orthogonal _).symm⟩
    exact this.1
  let ψ : E → E := fun z ↦ (T.orthogonalProjectionOnto z : E) + (g (T.orthogonalProjectionOnto z) : E)
  have hg' : Differentiable ℝ g := hg.differentiable (by norm_cast; omega)
  have hψ : Differentiable ℝ ψ := by
    have h1 : Differentiable ℝ (fun z : E ↦ (T.orthogonalProjectionOnto z : E)) :=
      (T.subtypeL.comp T.orthogonalProjectionOnto).differentiable
    have h2 : Differentiable ℝ (fun z : E ↦ (g (T.orthogonalProjectionOnto z) : E)) :=
      Tᗮ.subtypeL.differentiable.comp (hg'.comp T.orthogonalProjectionOnto.differentiable)
    exact h1.add h2
  have hsub : M ∩ U ⊆ ψ '' (T : Set E) := by
    intro y hy
    rw [hMU] at hy
    refine ⟨T.orthogonalProjectionOnto y, (T.orthogonalProjectionOnto y).2, ?_⟩
    change (T.orthogonalProjectionOnto (T.orthogonalProjectionOnto y : E) : E) +
      (g (T.orthogonalProjectionOnto (T.orthogonalProjectionOnto y : E)) : E) = y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, ← hy.2]
    have := T.starProjection_add_starProjection_orthogonal y
    rwa [Submodule.starProjection_apply, Submodule.starProjection_apply] at this
  exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    hψ.differentiableOn (Measure.addHaar_submodule μ T hT))

/-- `f` is `C^r` on `M`: near each point of `M`, `f` coincides on `M` with a function that is `C^r` on an open
subset of `E`. -/
def IsCrOn (r : ℕ) (f : E → ℝ) (M : Set E) : Prop :=
  ∀ x ∈ M, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ F : E → ℝ, ContDiffOn ℝ r F U ∧ EqOn f F (M ∩ U)

/-- A `C^r` (`r ≥ 1`) function on `M` has, at every point of `M`, a local extension differentiable at that
point. -/
theorem IsCrOn.exists_differentiableAt {r : ℕ} (hr : 1 ≤ r) {f : E → ℝ} {M : Set E} (hf : IsCrOn r f M)
    {x : E} (hx : x ∈ M) : ∃ F : E → ℝ, DifferentiableAt ℝ F x ∧ f =ᶠ[𝓝[M] x] F := by
  obtain ⟨U, hU, hxU, F, hF, hfF⟩ := hf x hx
  refine ⟨F, (hF.differentiableOn (by norm_cast; omega)).differentiableAt (hU.mem_nhds hxU), ?_⟩
  filter_upwards [inter_mem_nhdsWithin M (hU.mem_nhds hxU)] with y hy
  exact hfF hy

/-- **Tangent cone of a graph chart.** If near `x ∈ M` the set `M` is the graph `P_{Tᗮ} y = g (P_T y)` of a map
`g : T → Tᗮ` differentiable at `P_T x`, then the tangent cone of `M` at `x` is the linear subspace
`{v | P_{Tᗮ} v = Dg(P_T x) (P_T v)}` (the graph of the differential): our `tangentSpace` is the usual tangent
space of an embedded `C¹` submanifold. -/
theorem tangentConeAt_eq_of_chart {M : Set E} {x : E} (hx : x ∈ M) {T : Submodule ℝ E}
    [T.HasOrthogonalProjection] {g : T → Tᗮ} {U : Set E} (hU : IsOpen U) (hxU : x ∈ U)
    (hg : DifferentiableAt ℝ g (T.orthogonalProjectionOnto x))
    (hMU : M ∩ U = {y ∈ U | Tᗮ.orthogonalProjectionOnto y = g (T.orthogonalProjectionOnto y)}) :
    tangentConeAt ℝ M x = {v | Tᗮ.orthogonalProjectionOnto v =
      fderiv ℝ g (T.orthogonalProjectionOnto x) (T.orthogonalProjectionOnto v)} := by
  set a₀ := T.orthogonalProjectionOnto x
  set L := fderiv ℝ g a₀
  have hxMU : x ∈ M ∩ U := ⟨hx, hxU⟩
  have hgx : Tᗮ.orthogonalProjectionOnto x = g a₀ := by
    rw [hMU] at hxMU
    exact hxMU.2
  apply Subset.antisymm
  · -- `h y = P_{Tᗮ} y - g (P_T y)` vanishes on `M ∩ U`, so its differential vanishes on the tangent cone.
    intro v hv
    set h : E → Tᗮ := fun y ↦ Tᗮ.orthogonalProjectionOnto y - g (T.orthogonalProjectionOnto y)
    have hh : HasFDerivAt h (Tᗮ.orthogonalProjectionOnto - L ∘L T.orthogonalProjectionOnto) x :=
      Tᗮ.orthogonalProjectionOnto.hasFDerivAt.sub
        (hg.hasFDerivAt.comp x T.orthogonalProjectionOnto.hasFDerivAt)
    have h0 : HasFDerivWithinAt h (0 : E →L[ℝ] Tᗮ) (M ∩ U) x := by
      refine (hasFDerivWithinAt_const (0 : Tᗮ) x _).congr (fun y hy ↦ ?_) ?_
      · rw [hMU] at hy
        simp [h, hy.2]
      · simp [h, hgx, a₀]
    rw [← tangentConeAt_inter_nhds (hU.mem_nhds hxU)] at hv
    have := hh.hasFDerivWithinAt.unique_on h0 hv
    simpa [sub_eq_zero] using this
  · -- `ψ z = P_T z + g (P_T z)` maps a neighbourhood of `x` into `M`, with `Dψ(x) v = v` for such `v`.
    intro v hv
    set ψ : E → E := fun z ↦ (T.orthogonalProjectionOnto z : E) + (g (T.orthogonalProjectionOnto z) : E)
    have hψ : HasFDerivAt ψ (T.subtypeL ∘L T.orthogonalProjectionOnto +
        Tᗮ.subtypeL ∘L L ∘L T.orthogonalProjectionOnto) x :=
      (T.subtypeL.comp T.orthogonalProjectionOnto).hasFDerivAt.add
        (Tᗮ.subtypeL.hasFDerivAt.comp x (hg.hasFDerivAt.comp x T.orthogonalProjectionOnto.hasFDerivAt))
    have hψx : ψ x = x := by
      have := T.starProjection_add_starProjection_orthogonal x
      rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hgx] at this
      exact this
    have hψU : ψ ⁻¹' U ∈ 𝓝 x := hψ.continuousAt.preimage_mem_nhds (by rw [hψx]; exact hU.mem_nhds hxU)
    have himg : ψ '' (ψ ⁻¹' U) ⊆ M := by
      rintro _ ⟨z, hz, rfl⟩
      have hmem : ψ z ∈ M ∩ U := by
        rw [hMU]
        refine ⟨hz, ?_⟩
        have h1 : T.orthogonalProjectionOnto (ψ z) = T.orthogonalProjectionOnto z := by
          simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g _).2, add_zero]
        have h2 : Tᗮ.orthogonalProjectionOnto (ψ z) = g (T.orthogonalProjectionOnto z) := by
          simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (T.orthogonalProjectionOnto z).2,
            zero_add]
        rw [h1, h2]
      exact hmem.1
    have hmaps := hψ.hasFDerivWithinAt.mapsTo_tangent_cone (s := ψ ⁻¹' U)
    rw [tangentConeAt_of_mem_nhds hψU] at hmaps
    have hv' := tangentConeAt_mono himg (hmaps (mem_univ v))
    rw [hψx] at hv'
    convert hv'
    have := T.starProjection_add_starProjection_orthogonal v
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hv] at this
    simpa using this.symm

/-- For a `C¹` submanifold, the tangent cone at each point is already a linear subspace, equal to the tangent
space. -/
theorem IsSubmanifold.coe_tangentSpace {r : ℕ} (hr : 1 ≤ r) {M : Set E} (hM : IsSubmanifold r M) {x : E}
    (hx : x ∈ M) : (tangentSpace M x : Set E) = tangentConeAt ℝ M x := by
  obtain ⟨T, _, g, U, hU, hxU, hg, hMU⟩ := hM x hx
  have hgd : DifferentiableAt ℝ g (T.orthogonalProjectionOnto x) :=
    (hg.differentiable (by norm_cast; omega)) _
  rw [tangentSpace, tangentConeAt_eq_of_chart hx hU hxU hgd hMU]
  set Λ : E →L[ℝ] Tᗮ := Tᗮ.orthogonalProjectionOnto -
    fderiv ℝ g (T.orthogonalProjectionOnto x) ∘L T.orthogonalProjectionOnto
  have hset : {v | Tᗮ.orthogonalProjectionOnto v =
      fderiv ℝ g (T.orthogonalProjectionOnto x) (T.orthogonalProjectionOnto v)} =
      ((LinearMap.ker Λ.toLinearMap : Submodule ℝ E) : Set E) := by
    ext v
    simp [Λ, sub_eq_zero]
  rw [hset, Submodule.span_eq]

/-! ### Riemannian gradient on a stratum -/

open scoped Classical in
/-- The **Riemannian gradient** `grad_M f (x)` of `f` along `M` at `x`: the orthogonal projection on
`T_x M` of the gradient at `x` of a function `F` differentiable at `x` and agreeing with `f` on `M` near `x`
(`0` if there is none). It does not depend on the choice of `F` (`stratumGrad_eq`). -/
noncomputable def stratumGrad [FiniteDimensional ℝ E] (M : Set E) (f : E → ℝ) (x : E) : E :=
  if h : ∃ F : E → ℝ, DifferentiableAt ℝ F x ∧ f =ᶠ[𝓝[M] x] F then
    (tangentSpace M x).starProjection (gradient h.choose x)
  else 0

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Two local differentiable extensions of `f|M` have differentials agreeing on `T_x M`. -/
theorem fderiv_eqOn_tangentSpace {M : Set E} {f F G : E → ℝ} {x : E} (hx : x ∈ M)
    (hF : DifferentiableAt ℝ F x) (hfF : f =ᶠ[𝓝[M] x] F)
    (hG : DifferentiableAt ℝ G x) (hfG : f =ᶠ[𝓝[M] x] G) :
    ∀ v ∈ tangentSpace M x, fderiv ℝ F x v = fderiv ℝ G x v := by
  have hGF : G =ᶠ[𝓝[M] x] F := hfG.symm.trans hfF
  have hGx : G x = F x := hGF.eq_of_nhdsWithin hx
  have h1 : HasFDerivWithinAt F (fderiv ℝ F x) M x := hF.hasFDerivAt.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt F (fderiv ℝ G x) M x :=
    hG.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hGF.symm hGx.symm
  have hcone := h1.unique_on h2
  intro v hv
  refine Submodule.span_induction (fun w hw ↦ hcone hw) (by simp) (fun a b _ _ ha hb ↦ ?_)
    (fun c a _ ha ↦ ?_) hv
  · simp [ha, hb]
  · simp [ha]

/-- Projections on `T` of two vectors agree iff the vectors have the same inner products with `T`. -/
theorem starProjection_eq_of_inner_eq {T : Submodule ℝ E} {a b : E}
    (h : ∀ v ∈ T, ⟪a, v⟫ = ⟪b, v⟫) : T.starProjection a = T.starProjection b := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
  intro v hv
  rw [inner_sub_right, real_inner_comm, real_inner_comm b, h v hv, sub_self]

/-- The Riemannian gradient computed from any local differentiable extension. -/
theorem stratumGrad_eq {M : Set E} {f F : E → ℝ} {x : E} (hx : x ∈ M) (hF : DifferentiableAt ℝ F x)
    (hfF : f =ᶠ[𝓝[M] x] F) : stratumGrad M f x = (tangentSpace M x).starProjection (gradient F x) := by
  have h : ∃ F : E → ℝ, DifferentiableAt ℝ F x ∧ f =ᶠ[𝓝[M] x] F := ⟨F, hF, hfF⟩
  rw [stratumGrad, dite_eq_left h]
  apply starProjection_eq_of_inner_eq
  intro v hv
  rw [gradient, gradient, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact fderiv_eqOn_tangentSpace hx h.choose_spec.1 h.choose_spec.2 hF hfF v hv

theorem stratumGrad_mem_tangentSpace (M : Set E) (f : E → ℝ) (x : E) :
    stratumGrad M f x ∈ tangentSpace M x := by
  unfold stratumGrad
  split_ifs
  · exact Submodule.starProjection_apply_mem _ _
  · exact zero_mem _

/-- The differential of an extension on a tangent vector is the inner product with the Riemannian gradient. -/
theorem fderiv_apply_eq_inner_stratumGrad {M : Set E} {f F : E → ℝ} {x : E} (hx : x ∈ M)
    (hF : DifferentiableAt ℝ F x) (hfF : f =ᶠ[𝓝[M] x] F) {v : E} (hv : v ∈ tangentSpace M x) :
    fderiv ℝ F x v = ⟪stratumGrad M f x, v⟫ := by
  rw [stratumGrad_eq hx hF hfF, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hv, gradient, InnerProductSpace.toDual_symm_apply]

/-! ### Curves and tangent cones -/

omit [FiniteDimensional ℝ E] in
/-- If `γ` is differentiable at `t` and `t` is a right accumulation point of `γ⁻¹(M)`, then `γ'(t)` lies in the
tangent cone of `M` at `γ t`. -/
theorem deriv_mem_tangentConeAt {γ : ℝ → E} {M : Set E} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hacc : (𝓝[γ ⁻¹' M ∩ Ioi t] t).NeBot) : deriv γ t ∈ tangentConeAt ℝ M (γ t) := by
  set l := 𝓝[γ ⁻¹' M ∩ Ioi t] t
  have hl : l ≤ 𝓝[≠] t := nhdsWithin_mono _ fun s hs ↦ ne_of_gt hs.2
  refine mem_tangentConeAt_of_seq l (fun s ↦ (s - t)⁻¹) (fun s ↦ γ s - γ t) ?_ ?_ ?_
  · have : Tendsto γ l (𝓝 (γ t)) := hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using this.sub_const (γ t)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs.1
  · exact (hγ.hasDerivAt.tendsto_slope.mono_left hl).congr fun s ↦ by simp [slope_def_module]

/-- The points of `S ⊆ ℝ` that are not right accumulation points of `S` form a countable set. -/
theorem countable_not_accPt (S : Set ℝ) : {t ∈ S | 𝓝[S ∩ Ioi t] t = ⊥}.Countable :=
  countable_setOfPred_isolated_right_within

omit [FiniteDimensional ℝ E] in
/-- If `f ∘ γ` and `γ` are differentiable at `t`, `γ t ∈ M`, `t` is a right accumulation point of `γ⁻¹(M)`, and
`F` is differentiable at `γ t` and agrees with `f` on `M` near `γ t`, then `(f ∘ γ)'(t) = DF(γ t) γ'(t)`. -/
theorem deriv_comp_eq_fderiv {γ : ℝ → E} {M : Set E} {f F : E → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hfγ : DifferentiableAt ℝ (f ∘ γ) t) (hmem : γ t ∈ M)
    (hacc : (𝓝[γ ⁻¹' M ∩ Ioi t] t).NeBot) (hF : DifferentiableAt ℝ F (γ t))
    (hfF : f =ᶠ[𝓝[M] γ t] F) : deriv (f ∘ γ) t = fderiv ℝ F (γ t) (deriv γ t) := by
  set l := 𝓝[γ ⁻¹' M ∩ Ioi t] t
  have hl : l ≤ 𝓝[≠] t := nhdsWithin_mono _ fun s hs ↦ ne_of_gt hs.2
  have hFγ : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) (deriv γ t)) t :=
    hF.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  -- `h = f ∘ γ - F ∘ γ` vanishes on `γ⁻¹(M)` near `t`, hence has zero derivative at `t`.
  have hh := (hfγ.hasDerivAt.sub hFγ).tendsto_slope.mono_left hl
  have hγl : Tendsto γ l (𝓝[M] (γ t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with s hs using hs.1⟩
  have hzero : ∀ᶠ s in l, slope ((f ∘ γ) - (F ∘ γ)) t s = 0 := by
    filter_upwards [hγl.eventually hfF] with s hs
    have ht : f (γ t) = F (γ t) := hfF.eq_of_nhdsWithin hmem
    simp [slope_def_field, hs, ht]
  have : deriv (f ∘ γ) t - fderiv ℝ F (γ t) (deriv γ t) = 0 :=
    tendsto_nhds_unique hh (tendsto_const_nhds.congr' (hzero.mono fun s hs ↦ hs.symm))
  exact sub_eq_zero.mp this

/-- **Chain rule along a stratum.** Under the assumptions of `deriv_comp_eq_fderiv`,
`(f ∘ γ)'(t) = ⟪grad_M f (γ t), γ'(t)⟫`. -/
theorem deriv_comp_eq_inner_stratumGrad {γ : ℝ → E} {M : Set E} {f F : E → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hfγ : DifferentiableAt ℝ (f ∘ γ) t) (hmem : γ t ∈ M)
    (hacc : (𝓝[γ ⁻¹' M ∩ Ioi t] t).NeBot) (hF : DifferentiableAt ℝ F (γ t))
    (hfF : f =ᶠ[𝓝[M] γ t] F) : deriv (f ∘ γ) t = ⟪stratumGrad M f (γ t), deriv γ t⟫ := by
  rw [deriv_comp_eq_fderiv hγ hfγ hmem hacc hF hfF]
  exact fderiv_apply_eq_inner_stratumGrad hmem hF hfF
    (tangentConeAt_subset_tangentSpace _ _ (deriv_mem_tangentConeAt hγ hacc))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For any curve `γ` and any countable family of sets `M i`, the set of times `t` with `γ t ∈ M i` that are not
right accumulation points of `γ⁻¹(M i)` is Lebesgue-null. -/
theorem ae_accPt_preimage {ι : Type*} [Countable ι] (M : ι → Set E) (γ : ℝ → E) :
    ∀ᵐ t, ∀ i, γ t ∈ M i → (𝓝[γ ⁻¹' M i ∩ Ioi t] t).NeBot := by
  have hc : (⋃ i, {t ∈ γ ⁻¹' M i | 𝓝[γ ⁻¹' M i ∩ Ioi t] t = ⊥}).Countable :=
    countable_iUnion fun i ↦ countable_not_accPt _
  filter_upwards [hc.measure_zero volume |> measure_eq_zero_iff_ae_notMem.mp] with t ht i hi
  rw [neBot_iff]
  intro hbot
  exact ht (mem_iUnion.mpr ⟨i, hi, hbot⟩)

omit [FiniteDimensional ℝ E] in
/-- A curve absolutely continuous on `[0, 1]` (with values in a finite-dimensional space) is differentiable at
almost every `t ∈ [0, 1]`. -/
theorem _root_.AbsolutelyContinuousOnInterval.ae_differentiableAt_Icc [FiniteDimensional ℝ E]
    {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
  simpa [uIcc_of_le zero_le_one] using hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc

/-- **Tangency of absolutely continuous curves** (proof of arXiv:1909.10300v4, Theorem 4): for `γ` absolutely
continuous on `[0, 1]` and any set `M ⊆ E` (e.g. a `C¹` submanifold), for almost every `t ∈ [0, 1]` with
`γ t ∈ M`, `γ'(t) ∈ T_{γ t} M`. -/
theorem ae_deriv_mem_tangentSpace {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) (M : Set E) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → γ t ∈ M → deriv γ t ∈ tangentSpace M (γ t) := by
  filter_upwards [hγ.ae_differentiableAt_Icc, ae_accPt_preimage (fun _ : Unit ↦ M) γ] with t h1 h2 ht hm
  exact tangentConeAt_subset_tangentSpace _ _ (deriv_mem_tangentConeAt (h1 ht) (h2 () hm))

/-! ### Stratifications -/

/-- A **`C^r` stratification** of `E`: a finite family of `C^r` submanifolds `M i` partitioning `E`, with the
frontier condition: `closure (M i) ∩ M j ≠ ∅` and `i ≠ j` imply `M j ⊆ closure (M i) \ M i`. -/
structure IsStratification (r : ℕ) {n : ℕ} (M : Fin n → Set E) : Prop where
  isSubmanifold : ∀ i, IsSubmanifold r (M i)
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint M)
  iUnion_eq : ⋃ i, M i = univ
  frontier : ∀ i j, i ≠ j → (closure (M i) ∩ M j).Nonempty → M j ⊆ closure (M i) \ M i

omit [FiniteDimensional ℝ E] in
theorem IsStratification.exists_mem {r n : ℕ} {M : Fin n → Set E} (hM : IsStratification r M) (x : E) :
    ∃ i, x ∈ M i :=
  mem_iUnion.mp (hM.iUnion_eq ▸ mem_univ x)

/-- **Whitney-(a) property.** For `i ≠ j`, `x ∈ closure (M i) ∩ M j`, and a sequence `x k ∈ M i` tending to `x`
whose tangent spaces `T_{x k} M i` converge to a subspace `𝒯` in the Grassmannian, `T_x M j ⊆ 𝒯`. Convergence
in the Grassmannian is convergence of the orthogonal projections in operator norm. -/
def HasWhitneyA {n : ℕ} (M : Fin n → Set E) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ closure (M i) ∩ M j, ∀ (u : ℕ → E) (𝒯 : Submodule ℝ E), (∀ k, u k ∈ M i) →
    Tendsto u atTop (𝓝 x) →
    Tendsto (fun k ↦ (tangentSpace (M i) (u k)).starProjection) atTop (𝓝 𝒯.starProjection) →
    tangentSpace (M j) x ≤ 𝒯

/-- **Variational stratification**, arXiv:1909.10300v4, Definition 6 (def:projectionFormula): there is a `C^r`
Whitney stratification `(M i)` of `E` such that `f` is `C^r` on each stratum and, for every `x` in a stratum
`M i`, the projection formula `Proj_{T_x M i} D(x) = {grad_{M i} f (x)}` holds. (The paper's standing assumption
that `f` is locally Lipschitz is a hypothesis of the theorems, not part of this definition.) -/
def HasVariationalStratification (r : ℕ) (f : E → ℝ) (D : E → Set E) : Prop :=
  ∃ (n : ℕ) (M : Fin n → Set E), IsStratification r M ∧ HasWhitneyA M ∧ (∀ i, IsCrOn r f (M i)) ∧
    ∀ i, ∀ x ∈ M i, (tangentSpace (M i) x).starProjection '' D x = {stratumGrad (M i) f x}

end SVaiterLib.Conservative
