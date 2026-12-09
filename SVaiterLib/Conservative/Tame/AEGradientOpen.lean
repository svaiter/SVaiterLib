import SVaiterLib.Conservative.AEGradient
import SVaiterLib.Conservative.Tame.Stratification

/-!
# Theorem 1 on a stratum

Bolte, Pauwels, arXiv:1909.10300v4, remark "Alternative proof" after Theorem 5 (t:var): Theorem 1 (t:Rade)
applied in a chart of a `C¹` stratum gives the projection formula almost everywhere on the stratum.

No version of Theorem 1 on open subsets is needed: a chart of `IsSubmanifold 1 M` is the graph of a `C¹` map
`g : T → Tᗮ` defined on the whole subspace `T`, so `ψ(u) = u + g(u)` is a globally defined `C¹` map, and the
pull-back `w ↦ (Dψ(w))† D(ψ w)` of a conservative field is again a conservative field on all of `T ≅ ℝ^d`
(`IsConservativeFieldFor.pullback`), to which the global Theorem 1 (`IsConservativeFieldFor.ae_eq_gradient`)
applies. Only the points of the chart that land in the chart's open set `U` are then used.

## Main definitions

* `pullbackField ψ D`: `w ↦ (Dψ(w))† D(ψ w)`.
* `pfBad M f D`: the points `x ∈ M` where some `v ∈ D x` is not a gradient of `f` along `M` (i.e.
  `HasFDerivWithinAt f ⟪v, ·⟫ M x` fails). This first-order formulation is monotone in `M` and definable
  without tangent projections.

## Main results

* `IsConservativeFieldFor.pullback`: pull-back of a conservative field by a `C¹` map.
* `image_starProjection_eq_of_forall`: outside `pfBad`, the projection formula
  `P_{T_x M} D(x) = {grad_M f (x)}` holds.
* `hasFDerivWithinAt_of_chart`, `IsConservativeFieldFor.exists_pfBad_subset_image`: near each point of a `C¹`
  stratum `M` of dimension `d`, `pfBad M f D` lies in the image of a Lebesgue-null subset of `ℝ^d` by a
  differentiable map.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The pull-back `w ↦ (Dψ(w))† D(ψ w)` of a set valued field `D` on `E` by a differentiable `ψ : F → E`. -/
noncomputable def pullbackField (ψ : F → E) (D : E → Set E) (w : F) : Set F :=
  ContinuousLinearMap.adjoint (fderiv ℝ ψ w) '' D (ψ w)

/-- **Pull-back of a conservative field** by a `C¹` map `ψ : F → E`: `w ↦ (Dψ(w))† D(ψ w)` is a conservative
field for `f ∘ ψ`. -/
theorem IsConservativeFieldFor.pullback {D : E → Set E} {f : E → ℝ} (hD : IsConservativeFieldFor D f)
    {ψ : F → E} (hψ : ContDiff ℝ 1 ψ) : IsConservativeFieldFor (pullbackField ψ D) (f ∘ ψ) := by
  have hcont : Continuous fun w ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ w) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := E)).continuous.comp
      (hψ.continuous_fderiv one_ne_zero)
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨U, hU, hB⟩ := hD.locallyBounded (ψ w)
    obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : E)
    have hV : ψ ⁻¹' U ∩ (fun w ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ w)) ⁻¹'
        Metric.closedBall (ContinuousLinearMap.adjoint (fderiv ℝ ψ w)) 1 ∈ 𝓝 w :=
      inter_mem (hψ.continuous.continuousAt.preimage_mem_nhds hU)
        (hcont.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos))
    refine ⟨_, hV, (Metric.isBounded_closedBall (x := (0 : F))
      (r := (‖ContinuousLinearMap.adjoint (fderiv ℝ ψ w)‖ + 1) * R)).subset ?_⟩
    simp only [iUnion_subset_iff]
    rintro w' ⟨hw'U, hw'B⟩ _ ⟨v, hv, rfl⟩
    have hvR : ‖v‖ ≤ R := by
      have := hR (mem_biUnion hw'U hv)
      simpa using this
    have hA : ‖ContinuousLinearMap.adjoint (fderiv ℝ ψ w')‖ ≤
        ‖ContinuousLinearMap.adjoint (fderiv ℝ ψ w)‖ + 1 := by
      have := mem_closedBall_iff_norm.mp hw'B
      calc _ = ‖(ContinuousLinearMap.adjoint (fderiv ℝ ψ w') -
              ContinuousLinearMap.adjoint (fderiv ℝ ψ w)) +
            ContinuousLinearMap.adjoint (fderiv ℝ ψ w)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    rw [mem_closedBall_zero_iff]
    calc _ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ ψ w')‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul hA hvR (norm_nonneg _) (by positivity)
  · refine hasClosedGraph_of_seq fun w a w₀ a₀ hw ha hmem ↦ ?_
    choose v hv hva using hmem
    obtain ⟨b, hb, φ, hφ, hlim⟩ := hD.locallyBounded.exists_subseq_tendsto_mem hD.hasClosedGraph
      ((hψ.continuous.tendsto w₀).comp hw) hv
    refine ⟨b, hb, tendsto_nhds_unique ?_ (ha.comp hφ.tendsto_atTop)⟩
    have h1 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((hcont.tendsto w₀).comp (hw.comp hφ.tendsto_atTop)).prodMk_nhds hlim)
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    exact hva (φ n)
  · intro w
    exact (hD.nonempty (ψ w)).image _
  · intro w
    exact (hD.isCompact (ψ w)).image (ContinuousLinearMap.continuous _)
  · exact hD.locallyLipschitz.comp hψ.locallyLipschitz
  · intro γ hγ
    have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn
      (by simpa [uIcc_of_le zero_le_one] using hγ.continuousOn)
    obtain ⟨K, hKL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
      (hψ.locallyLipschitz.locallyLipschitzOn (s := γ '' Icc 0 1))
    have hψγ : AbsolutelyContinuousOnInterval (ψ ∘ γ) 0 1 :=
      hKL.comp_absolutelyContinuousOnInterval
        (by rw [uIcc_of_le zero_le_one]; exact mapsTo_image _ _) hγ
    filter_upwards [hD.chainRule _ hψγ, hγ.ae_differentiableAt_Icc] with t ht hdt htI
    obtain ⟨h1, h2⟩ := ht htI
    have hder : deriv (ψ ∘ γ) t = fderiv ℝ ψ (γ t) (deriv γ t) :=
      ((hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t (hdt htI).hasDerivAt).deriv
    refine ⟨by simpa [Function.comp_assoc] using h1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [ContinuousLinearMap.adjoint_inner_left, ← hder, ← h2 v hv]
    rfl

/-! ### The bad set of a stratum -/

/-- The points `x ∈ M` at which some `v ∈ D x` fails to be a gradient of `f` along `M`, i.e. at which
`y ↦ f x + ⟪v, y - x⟫` is not a first-order approximation of `f` on `M`. For a `C¹` submanifold `M` on which
`f` is `C¹`, its complement in `M` is where the projection formula holds (`image_starProjection_eq_of_forall`
and `hasFDerivWithinAt_of_chart`). -/
def pfBad (M : Set E) (f : E → ℝ) (D : E → Set E) : Set E :=
  {x ∈ M | ∃ v ∈ D x, ¬ HasFDerivWithinAt f (innerSL ℝ v) M x}

/-- If every `v ∈ D x` is a gradient of `f` along `M` at `x`, the projection formula
`P_{T_x M} D(x) = {grad_M f (x)}` holds at `x`. -/
theorem image_starProjection_eq_of_forall {M : Set E} {f : E → ℝ} {D : E → Set E} {x : E} (hx : x ∈ M)
    (hf : IsCrOn 1 f M) (hne : (D x).Nonempty)
    (h : ∀ v ∈ D x, HasFDerivWithinAt f (innerSL ℝ v) M x) :
    (tangentSpace M x).starProjection '' D x = {stratumGrad M f x} := by
  obtain ⟨F, hF, hfF⟩ := hf.exists_differentiableAt le_rfl hx
  have hfx : f x = F x := hfF.eq_of_nhdsWithin hx
  have hFM : HasFDerivWithinAt f (fderiv ℝ F x) M x :=
    hF.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hfF hfx
  have key : ∀ v ∈ D x, (tangentSpace M x).starProjection v = stratumGrad M f x := by
    intro v hv
    have hcone := (h v hv).unique_on hFM
    rw [stratumGrad_eq hx hF hfF]
    refine starProjection_eq_of_inner_eq fun e he ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    refine Submodule.span_induction (p := fun e _ ↦ ⟪v, e⟫ = fderiv ℝ F x e)
      (fun e he ↦ by simpa using hcone he) (by simp) (fun a b _ _ ha hb ↦ ?_)
      (fun c a _ ha ↦ ?_) he
    · simp [inner_add_right, ha, hb]
    · simp [inner_smul_right, ha]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact key v hv
  · rintro rfl
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, key v hv⟩

/-- **Theorem 1 in a chart.** Let `ψ : F → E` be differentiable, with `ψ w ∈ M` whenever `ψ w ∈ U`, and let
`π : E →L F` be a left inverse of `ψ` on `M ∩ U` (`ψ (π y) = y`). Let `F'` be `C¹` on an open `U'` and agree with
`f` on `M ∩ U'`. If at `x ∈ M ∩ U ∩ U'` the pulled-back vector `(Dψ(π x))† v` is the gradient of `f ∘ ψ` at
`π x`, then `v` is a gradient of `f` along `M` at `x`. -/
theorem hasFDerivWithinAt_of_chart {M U U' : Set E} {f F' : E → ℝ} {ψ : F → E} (π : E →L[ℝ] F)
    (hψ : Differentiable ℝ ψ) (hψM : ∀ w, ψ w ∈ U → ψ w ∈ M) (hπ : ∀ y ∈ M ∩ U, ψ (π y) = y)
    (hU : IsOpen U) (hU' : IsOpen U') (hF' : ContDiffOn ℝ 1 F' U') (hfF' : EqOn f F' (M ∩ U'))
    {x : E} (hxM : x ∈ M) (hxU : x ∈ U) (hxU' : x ∈ U') {v : E}
    (hv : ContinuousLinearMap.adjoint (fderiv ℝ ψ (π x)) v = gradient (f ∘ ψ) (π x)) :
    HasFDerivWithinAt f (innerSL ℝ v) M x := by
  set w := π x
  set A := fderiv ℝ ψ w
  have hψw : ψ w = x := hπ x ⟨hxM, hxU⟩
  have hFd : DifferentiableAt ℝ F' x :=
    (hF'.differentiableOn one_ne_zero).differentiableAt (hU'.mem_nhds hxU')
  -- `f ∘ ψ = F' ∘ ψ` near `w`.
  have hev : f ∘ ψ =ᶠ[𝓝 w] F' ∘ ψ := by
    have : ψ ⁻¹' (U ∩ U') ∈ 𝓝 w :=
      (hψ w).continuousAt.preimage_mem_nhds (hψw ▸ (hU.inter hU').mem_nhds ⟨hxU, hxU'⟩)
    filter_upwards [this] with w' hw'
    exact hfF' ⟨hψM w' hw'.1, hw'.2⟩
  have hFψ : HasFDerivAt (F' ∘ ψ) ((fderiv ℝ F' x).comp A) w := by
    have hFd' : HasFDerivAt F' (fderiv ℝ F' x) (ψ w) := hψw ▸ hFd.hasFDerivAt
    exact hFd'.comp w (hψ w).hasFDerivAt
  have hgrad : ∀ e, ⟪gradient (f ∘ ψ) w, e⟫ = fderiv ℝ F' x (A e) := by
    intro e
    rw [gradient, InnerProductSpace.toDual_symm_apply, hev.fderiv_eq, hFψ.fderiv]
    rfl
  -- `ℓ = ⟪v, ·⟫ - DF'(x)` vanishes on the range of `A`.
  set ℓ : E →L[ℝ] ℝ := innerSL ℝ v - fderiv ℝ F' x
  have hℓA : ℓ.comp (A.comp π) = 0 := by
    ext e
    have h1 := congrArg (fun z ↦ ⟪z, π e⟫) hv
    simp only [ContinuousLinearMap.adjoint_inner_left] at h1
    rw [hgrad] at h1
    simp [ℓ, h1]
  -- `H = ℓ ∘ ψ ∘ π` agrees with `ℓ` on `M ∩ U` and has zero derivative at `x`.
  have hH : HasFDerivAt (fun y ↦ ℓ (ψ (π y))) (0 : E →L[ℝ] ℝ) x := by
    have h := ℓ.hasFDerivAt.comp x ((hψ w).hasFDerivAt.comp x π.hasFDerivAt)
    rw [← hℓA]
    exact h
  have hℓ0 : HasFDerivWithinAt ℓ (0 : E →L[ℝ] ℝ) M x := by
    refine hH.hasFDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [hψw, w])
    filter_upwards [inter_mem_nhdsWithin M (hU.mem_nhds hxU)] with y hy
    simp [hπ y hy]
  have hfM : HasFDerivWithinAt f (fderiv ℝ F' x) M x := by
    refine hFd.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ?_ (hfF' ⟨hxM, hxU'⟩)
    filter_upwards [inter_mem_nhdsWithin M (hU'.mem_nhds hxU')] with y hy
    exact hfF' hy
  have := (hfM.add ℓ.hasFDerivAt.hasFDerivWithinAt).sub hℓ0
  convert this using 1
  · ext y
    simp
  · simp [ℓ]

/-- **Theorem 1 on a stratum** (the "alternative proof" remark after Theorem 5 of arXiv:1909.10300v4). Let `D`
be a conservative field for `f`, `M` a `C¹` submanifold on which `f` is `C¹`, and `x₀ ∈ M`. Near `x₀`, the bad
set `pfBad M f D` is contained in the image of a Lebesgue-null subset of `ℝ^d`, `d = dim T_{x₀} M`, by a
differentiable map. -/
theorem IsConservativeFieldFor.exists_pfBad_subset_image {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) {M : Set E} (hM : IsSubmanifold 1 M) (hf : IsCrOn 1 f M) {x₀ : E}
    (hx₀ : x₀ ∈ M) :
    ∃ W ∈ 𝓝 x₀, ∃ ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (tangentSpace M x₀))) → E,
      Differentiable ℝ ψ ∧ ∃ N, volume N = 0 ∧ pfBad M f D ∩ W ⊆ ψ '' N := by
  obtain ⟨T, _, g, U, hU, hx₀U, hg, hMU⟩ := hM x₀ hx₀
  obtain ⟨U', hU', hx₀U', F', hF', hfF'⟩ := hf x₀ hx₀
  -- `T_{x₀} M` is the range of the injective map `e ↦ e + Dg(e)` on `T`.
  set A₀ : T →ₗ[ℝ] E := T.subtype + Tᗮ.subtype ∘ₗ (fderiv ℝ g (T.orthogonalProjectionOnto x₀)).toLinearMap
  have hgd : DifferentiableAt ℝ g (T.orthogonalProjectionOnto x₀) := hg.differentiable one_ne_zero _
  have hcone := tangentConeAt_eq_of_chart hx₀ hU hx₀U hgd hMU
  have hrange : tangentSpace M x₀ = LinearMap.range A₀ := by
    apply SetLike.ext'
    rw [hM.coe_tangentSpace le_rfl hx₀, hcone]
    ext v
    simp only [mem_ofPred_eq, LinearMap.coe_range, mem_range]
    constructor
    · intro hv
      refine ⟨T.orthogonalProjectionOnto v, ?_⟩
      have := T.starProjection_add_starProjection_orthogonal v
      rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hv] at this
      simpa [A₀] using this
    · rintro ⟨e, rfl⟩
      simp [A₀, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal]
  have hinj : Function.Injective A₀ := by
    intro a b hab
    have := congrArg (T.orthogonalProjectionOnto) hab
    simpa [A₀, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal] using this
  have hd : Module.finrank ℝ (tangentSpace M x₀) = Module.finrank ℝ T := by
    rw [hrange, LinearMap.finrank_range_of_inj hinj]
  rw [hd]
  -- The chart `ψ w = L w + g (L w)` from `ℝ^d`.
  set L := (stdOrthonormalBasis ℝ T).repr.symm
  set ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) → E := fun w ↦ (L w : E) + (g (L w) : E)
  have hψ : ContDiff ℝ 1 ψ := by
    have hL : ContDiff ℝ 1 (fun w ↦ L w) := L.toContinuousLinearEquiv.contDiff
    exact (T.subtypeL.contDiff.comp hL).add (Tᗮ.subtypeL.contDiff.comp (hg.comp hL))
  set π : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) :=
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp T.orthogonalProjectionOnto
  have hPT : ∀ w, T.orthogonalProjectionOnto (ψ w) = L w := by
    intro w
    simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g _).2, add_zero]
  have hψM : ∀ w, ψ w ∈ U → ψ w ∈ M := by
    intro w hw
    have hmem : ψ w ∈ M ∩ U := by
      rw [hMU]
      refine ⟨hw, ?_⟩
      rw [hPT]
      simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (L w).2, zero_add]
    exact hmem.1
  have hπ : ∀ y ∈ M ∩ U, ψ (π y) = y := by
    intro y hy
    rw [hMU] at hy
    have h1 : L (π y) = T.orthogonalProjectionOnto y := by simp [π]
    simp only [ψ, h1]
    rw [← hy.2]
    have := T.starProjection_add_starProjection_orthogonal y
    rwa [Submodule.starProjection_apply, Submodule.starProjection_apply] at this
  -- Theorem 1 for the pulled-back field.
  have hae := (hD.pullback hψ).ae_eq_gradient (μ := volume)
  refine ⟨U ∩ U', inter_mem (hU.mem_nhds hx₀U) (hU'.mem_nhds hx₀U'), ψ,
    hψ.differentiable one_ne_zero, _, ae_iff.mp hae, ?_⟩
  rintro x ⟨⟨hxM, v, hv, hnot⟩, hxU, hxU'⟩
  refine ⟨π x, ?_, hπ x ⟨hxM, hxU⟩⟩
  intro hgood
  apply hnot
  refine hasFDerivWithinAt_of_chart π (hψ.differentiable one_ne_zero) hψM hπ hU hU' hF' hfF' hxM hxU
    hxU' ?_
  have hmem : ContinuousLinearMap.adjoint (fderiv ℝ ψ (π x)) v ∈ pullbackField ψ D (π x) :=
    ⟨v, by rwa [hπ x ⟨hxM, hxU⟩], rfl⟩
  rw [hgood.2] at hmem
  exact hmem

end SVaiterLib.Conservative
