import SVaiterLib.Conservative.AEGradient
import SVaiterLib.Conservative.Calculus

/-!
# Conservative mappings are Jacobians almost everywhere; linear changes of coordinates

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, Theorem 1 (t:Rade), in the form for conservative mappings (Jacobians):
if `J` is a locally bounded conservative mapping for `f` with closed graph and nonempty values, then
`J = {Jac f}` almost everywhere.

The proof applies Theorem 1 for conservative fields (`IsConservativeFieldFor.ae_eq_gradient`) to the rows
of `J` (`IsConservativeMappingFor.isConservativeFieldFor_rowField_of`, Lemma 4 of the paper), for maps
into `ι → ℝ`, then reaches finite-dimensional normed spaces by linear changes of coordinates of the domain
and the codomain.

## Main declarations

* `SVaiterLib.Conservative.IsConservativeMappingFor.transport`,
  `SVaiterLib.Conservative.HasClosedGraph.transport`, `SVaiterLib.Conservative.LocallyBounded.transport`:
  conservative mappings, closed graph and local boundedness under linear changes of coordinates
  `e₁ : E ≃L[ℝ] E'`, `e₂ : F ≃L[ℝ] F'`, the mapping becoming `x' ↦ e₁.arrowCongr e₂ '' J (e₁.symm x')`.
* `SVaiterLib.Conservative.fderiv_transport`, `SVaiterLib.Conservative.differentiableAt_transport_iff`.
* `SVaiterLib.Conservative.IsConservativeMappingFor.ae_eq_fderiv_pi`: Theorem 1 for
  `f : E → (ι → ℝ)`, `E` a finite-dimensional inner product space, `ι` finite.
* `SVaiterLib.Conservative.IsConservativeMappingFor.ae_eq_fderiv`: Theorem 1 for `f : E → F`, `E`, `F`
  finite-dimensional real normed spaces.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

/-! ### Linear changes of coordinates -/

section Transport

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- `fderiv` of `e₂ ∘ f ∘ e₁⁻¹` (no differentiability needed: both sides are `0` otherwise). -/
theorem fderiv_transport (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F') (f : E → F) (y : E') :
    fderiv ℝ (fun x' ↦ e₂ (f (e₁.symm x'))) y = e₁.arrowCongr e₂ (fderiv ℝ f (e₁.symm y)) := by
  have : (fun x' ↦ e₂ (f (e₁.symm x'))) = e₂ ∘ (f ∘ e₁.symm) := rfl
  rw [this, e₂.comp_fderiv, e₁.symm.comp_right_fderiv]
  ext v
  simp [ContinuousLinearEquiv.arrowCongr_apply]

/-- `e₂ ∘ f ∘ e₁⁻¹` is differentiable at `y` iff `f` is differentiable at `e₁⁻¹ y`. -/
theorem differentiableAt_transport_iff (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F') (f : E → F) (y : E') :
    DifferentiableAt ℝ (fun x' ↦ e₂ (f (e₁.symm x'))) y ↔ DifferentiableAt ℝ f (e₁.symm y) := by
  have : (fun x' ↦ e₂ (f (e₁.symm x'))) = e₂ ∘ (f ∘ e₁.symm) := rfl
  rw [this, e₂.comp_differentiableAt_iff, e₁.symm.comp_right_differentiableAt_iff]

/-- **Conservative mappings under linear changes of coordinates**: if `J` is a conservative mapping for
`f : E → F`, then `x' ↦ {e₂ ∘ V ∘ e₁⁻¹ | V ∈ J (e₁⁻¹ x')}` is a conservative mapping for `e₂ ∘ f ∘ e₁⁻¹`. -/
theorem IsConservativeMappingFor.transport [FiniteDimensional ℝ E'] {J : E → Set (E →L[ℝ] F)} {f : E → F}
    (hJ : IsConservativeMappingFor J f) (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F') :
    IsConservativeMappingFor (fun x' ↦ e₁.arrowCongr e₂ '' J (e₁.symm x'))
      (fun x' ↦ e₂ (f (e₁.symm x'))) where
  locallyLipschitz := ((e₂ : F →L[ℝ] F').lipschitzWith.locallyLipschitz.comp hJ.locallyLipschitz).comp
    (e₁.symm : E' →L[ℝ] E).lipschitzWith.locallyLipschitz
  chainRule γ hγ := by
    have hγ' : AbsolutelyContinuousOnInterval (e₁.symm ∘ γ) 0 1 :=
      (e₁.symm : E' →L[ℝ] E).lipschitzWith.comp_absolutelyContinuousOnInterval hγ
    have hdγ : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
      simpa [uIcc_of_le zero_le_one] using hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    filter_upwards [hJ.chainRule _ hγ', hdγ] with t ht hd htI
    obtain ⟨hdf, hV⟩ := ht htI
    have hd := hd htI
    have hfd : HasDerivAt (fun s ↦ e₂ (f (e₁.symm (γ s)))) (e₂ (deriv (f ∘ (e₁.symm ∘ γ)) t)) t :=
      e₂.hasFDerivAt.comp_hasDerivAt t hdf.hasDerivAt
    refine ⟨hfd.differentiableAt, ?_⟩
    rintro _ ⟨V, hVJ, rfl⟩
    have hγd : deriv (e₁.symm ∘ γ) t = e₁.symm (deriv γ t) :=
      (e₁.symm.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    change deriv (fun s ↦ e₂ (f (e₁.symm (γ s)))) t = _
    rw [hfd.deriv, hV V hVJ, hγd, ContinuousLinearEquiv.arrowCongr_apply]

/-- Closed graph under linear changes of coordinates. -/
theorem HasClosedGraph.transport {J : E → Set (E →L[ℝ] F)} (hJ : HasClosedGraph J) (e₁ : E ≃L[ℝ] E')
    (e₂ : F ≃L[ℝ] F') : HasClosedGraph (fun x' ↦ e₁.arrowCongr e₂ '' J (e₁.symm x')) := by
  have : {p : E' × (E' →L[ℝ] F') | p.2 ∈ e₁.arrowCongr e₂ '' J (e₁.symm p.1)} =
      (fun p : E' × (E' →L[ℝ] F') ↦ (e₁.symm p.1, (e₁.arrowCongr e₂).symm p.2)) ⁻¹'
        {q | q.2 ∈ J q.1} := by
    ext p
    simp [ContinuousLinearEquiv.image_eq_preimage_symm]
  unfold HasClosedGraph
  rw [this]
  exact hJ.preimage ((e₁.symm.continuous.comp continuous_fst).prodMk
    ((e₁.arrowCongr e₂).symm.continuous.comp continuous_snd))

/-- Local boundedness under linear changes of coordinates. -/
theorem LocallyBounded.transport {J : E → Set (E →L[ℝ] F)} (hJ : LocallyBounded J) (e₁ : E ≃L[ℝ] E')
    (e₂ : F ≃L[ℝ] F') : LocallyBounded (fun x' ↦ e₁.arrowCongr e₂ '' J (e₁.symm x')) := by
  intro x'
  obtain ⟨U, hU, hb⟩ := hJ (e₁.symm x')
  refine ⟨e₁.symm ⁻¹' U, e₁.symm.continuous.continuousAt.preimage_mem_nhds hU,
    (((e₁.arrowCongr e₂ : (E →L[ℝ] F) →L[ℝ] (E' →L[ℝ] F')).lipschitzWith.isBounded_image hb)).subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy
  exact image_mono (subset_biUnion_of_mem (u := J) hy)

end Transport

/-! ### Theorem 1 for conservative mappings -/

section AE

/-- **Theorem 1** (t:Rade) of arXiv:1909.10300v4 for conservative mappings into `ι → ℝ`: if `J` is a
locally bounded conservative mapping for `f : E → (ι → ℝ)` with closed graph and nonempty values, then for
almost every `x` (for any additive Haar measure `μ`), `f` is differentiable at `x` and `J x = {Jac f(x)}`.
Proof: Theorem 1 for conservative fields, applied to the finitely many rows of `J` (Lemma 4). -/
theorem IsConservativeMappingFor.ae_eq_fderiv_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {μ : Measure E} [μ.IsAddHaarMeasure] {J : E → Set (E →L[ℝ] (ι → ℝ))} {f : E → ι → ℝ}
    (hJ : IsConservativeMappingFor J f) (hlb : LocallyBounded J) (hcg : HasClosedGraph J)
    (hne : ∀ x, (J x).Nonempty) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ J x = {fderiv ℝ f x} := by
  have hrow (i : ι) := hJ.isConservativeFieldFor_rowField_of hlb hcg hne i
  filter_upwards [ae_all_iff.2 fun i ↦ (hrow i).ae_eq_gradient (μ := μ)] with x hx
  have hdi : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x := fun i ↦ (hx i).1
  have hd : DifferentiableAt ℝ f x := differentiableAt_pi.2 hdi
  refine ⟨hd, ?_⟩
  have key : ∀ M ∈ J x, M = fderiv ℝ f x := by
    intro M hM
    ext h i
    have hv : (InnerProductSpace.toDual ℝ E).symm
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp M) ∈ rowField J i x := by
      rw [rowField_eq_image]; exact ⟨M, hM, rfl⟩
    rw [(hx i).2, mem_singleton_iff] at hv
    have h1 : M h i = ⟪gradient (fun y ↦ f y i) x, h⟫ := by
      rw [← hv, InnerProductSpace.toDual_symm_apply]; rfl
    rw [h1, gradient, InnerProductSpace.toDual_symm_apply, fderiv_pi hdi]
    rfl
  ext M
  refine ⟨fun hM ↦ key M hM, fun hM ↦ ?_⟩
  obtain ⟨N, hN⟩ := hne x
  rw [mem_singleton_iff.1 hM, ← key N hN]; exact hN

/-- **Theorem 1** (t:Rade) of arXiv:1909.10300v4 for conservative mappings (Jacobian form): if `J` is a
locally bounded conservative mapping for `f : E → F` (finite-dimensional real normed spaces) with closed
graph and nonempty values, then for `μ`-almost every `x` (any additive Haar measure `μ`), `f` is
differentiable at `x` and `J x = {fderiv ℝ f x}`. -/
theorem IsConservativeMappingFor.ae_eq_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {J : E → Set (E →L[ℝ] F)} {f : E → F}
    (hJ : IsConservativeMappingFor J f) (hlb : LocallyBounded J) (hcg : HasClosedGraph J)
    (hne : ∀ x, (J x).Nonempty) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ J x = {fderiv ℝ f x} := by
  let e₁ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e₂ : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have h := (hJ.transport e₁ e₂).ae_eq_fderiv_pi (μ := μ.map e₁) (hlb.transport e₁ e₂)
    (hcg.transport e₁ e₂) fun x ↦ (hne _).image _
  filter_upwards [ae_of_ae_map e₁.continuous.measurable.aemeasurable h] with x hx
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hx
  obtain ⟨hd, hJx⟩ := hx
  rw [differentiableAt_transport_iff, ContinuousLinearEquiv.symm_apply_apply] at hd
  refine ⟨hd, ?_⟩
  rw [fderiv_transport, ContinuousLinearEquiv.symm_apply_apply, ← image_singleton] at hJx
  exact (e₁.arrowCongr e₂).injective.image_injective hJx

end AE

end SVaiterLib.Conservative
