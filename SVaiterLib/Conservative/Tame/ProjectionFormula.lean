import SVaiterLib.Analysis.Clarke
import SVaiterLib.Conservative.Tame.Integrability

/-!
# Projection formula for the Clarke subdifferential

Bolte, Pauwels, arXiv:1909.10300v4, Theorem 3 (th:stratification), after Bolte–Daniilidis–Lewis–Shiota,
*Clarke subgradients of stratifiable functions*, SIAM J. Optim. 18 (2007), Proposition 4 and Corollary 9.

The theorem has two parts:

1. (o-minimal geometry) a definable locally Lipschitz `f` has a `C¹` stratification `(M i)` of `E` such that
   `f` is `C¹` on each stratum and both `(M i)` and the graph stratification `(graph f|M i)` of `E × ℝ` are
   Whitney-(a) (van den Dries–Miller 1996, 4.8; Loi 1998);
2. (analysis) for such a stratification the Clarke subdifferential satisfies the projection formula
   `Proj_{T_x M_x} ∂^c f(x) = {grad f(x)}` (BDLS 2007, Proposition 4).

This file proves part 2 for an arbitrary locally Lipschitz `f` on a finite-dimensional inner product space,
under the hypothesis that a stratification as in part 1 exists. Part 1 (Whitney stratification in an arbitrary
o-minimal structure) is not formalized: see `notes/conservative/` and the report.

## Main definitions

* `SVaiterLib.Conservative.graphOn f M`: the graph `{(y, f y) | y ∈ M}` of `f|M`, in the Euclidean product
  `WithLp 2 (E × ℝ)`.
* `SVaiterLib.Conservative.graphLift φ`: the linear map `v ↦ (v, φ v)`.

## Main results

* `SVaiterLib.Conservative.tangentSpace_graphOn_eq`: at an interior point `y` of `M` where `f` is differentiable,
  the tangent space of the graph of `f|M` is the hyperplane orthogonal to `(∇f(y), -1)`.
* `SVaiterLib.Conservative.tendsto_starProjection_orthogonal_singleton`: hyperplanes `(a_k)ᗮ` converge in the
  Grassmannian to `aᗮ` when `a_k → a ≠ 0`.
* `SVaiterLib.Conservative.image_starProjection_clarkeGrad`: the projection formula for `∂^c f` on a `C¹`
  stratification on whose strata `f` is `C¹` and whose graph stratification is Whitney-(a)
  (BDLS 2007, Proposition 4; Theorem 3 of the paper, analytic part).
* `SVaiterLib.Conservative.hasVariationalStratification_clarkeGrad`: `(f, ∂^c f)` has a `C¹` variational
  stratification (Theorem 3, conditional on the existence of the stratification).
* `SVaiterLib.Conservative.isConservativeFieldFor_clarkeGrad_of_whitney`: then `∂^c f` is a conservative field
  for `f` (with Theorem 4).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Graphs -/

/-- The graph `{(y, f y) | y ∈ M}` of `f|M`, in the Euclidean space `E × ℝ`. -/
def graphOn (f : E → ℝ) (M : Set E) : Set (WithLp 2 (E × ℝ)) :=
  (fun y ↦ WithLp.toLp 2 (y, f y)) '' M

/-- The linear map `v ↦ (v, φ v)`, differential of `y ↦ (y, F y)`. -/
noncomputable def graphLift (φ : E →L[ℝ] ℝ) : E →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.id ℝ E).prod φ

omit [FiniteDimensional ℝ E] in
@[simp] theorem graphLift_apply (φ : E →L[ℝ] ℝ) (v : E) : graphLift φ v = WithLp.toLp 2 (v, φ v) := rfl

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_graph {F : E → ℝ} {x : E} (hF : DifferentiableAt ℝ F x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (y, F y)) (graphLift (fderiv ℝ F x)) x :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk hF.hasFDerivAt)

omit [FiniteDimensional ℝ E] in
/-- If `F` is differentiable at `x ∈ M` and agrees with `f` on `M` near `x`, then `(v, DF(x) v)` is tangent to
the graph of `f|M` at `(x, f x)` for every `v ∈ T_x M`. -/
theorem graphLift_mem_tangentSpace_graphOn {M : Set E} {f F : E → ℝ} {x : E} (hx : x ∈ M)
    (hF : DifferentiableAt ℝ F x) (hfF : f =ᶠ[𝓝[M] x] F) {v : E} (hv : v ∈ tangentSpace M x) :
    graphLift (fderiv ℝ F x) v ∈ tangentSpace (graphOn f M) (WithLp.toLp 2 (x, f x)) := by
  set s := {y ∈ M | f y = F y}
  have hxs : x ∈ s := ⟨hx, hfF.eq_of_nhdsWithin hx⟩
  have hs : s ∈ 𝓝[M] x := by
    filter_upwards [hfF, self_mem_nhdsWithin] with y h1 h2 using ⟨h2, h1⟩
  have hcone : tangentConeAt ℝ M x ⊆ tangentConeAt ℝ s x :=
    tangentConeAt_mono_nhds (nhdsWithin_le_iff.mpr hs)
  have himg : (fun y ↦ WithLp.toLp 2 (y, F y)) '' s ⊆ graphOn f M := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, by simp only [hy.2]⟩
  have hmaps := ((hasFDerivAt_graph hF).hasFDerivWithinAt (s := s)).mapsTo_tangent_cone
  have hp : (fun y ↦ WithLp.toLp 2 (y, F y)) x = WithLp.toLp 2 (x, f x) := by simp only [hxs.2]
  have key : ∀ w ∈ tangentConeAt ℝ M x,
      graphLift (fderiv ℝ F x) w ∈ tangentSpace (graphOn f M) (WithLp.toLp 2 (x, f x)) := by
    intro w hw
    apply tangentConeAt_subset_tangentSpace
    rw [← hp]
    exact tangentConeAt_mono himg (hmaps (hcone hw))
  have : tangentSpace M x ≤ (tangentSpace (graphOn f M) (WithLp.toLp 2 (x, f x))).comap
      (graphLift (fderiv ℝ F x)).toLinearMap :=
    Submodule.span_le.mpr key
  exact this hv

/-- The tangent space of the graph of `f|M` at a point where `f` is differentiable is contained in the hyperplane
orthogonal to `(∇f(y), -1)`. -/
theorem tangentSpace_graphOn_le {M : Set E} {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) :
    tangentSpace (graphOn f M) (WithLp.toLp 2 (y, f y)) ≤
      (ℝ ∙ WithLp.toLp 2 (gradient f y, (-1 : ℝ)))ᗮ := by
  refine Submodule.span_le.mpr fun z hz ↦ ?_
  set π := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  set h : WithLp 2 (E × ℝ) → ℝ := fun q ↦ (WithLp.ofLp q).2 - f (WithLp.ofLp q).1
  set p := WithLp.toLp 2 (y, f y)
  have hh : HasFDerivAt h ((ContinuousLinearMap.snd ℝ E ℝ ∘L π) -
      fderiv ℝ f y ∘L (ContinuousLinearMap.fst ℝ E ℝ ∘L π)) p :=
    (ContinuousLinearMap.snd ℝ E ℝ ∘L π).hasFDerivAt.sub
      (hf.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ E ℝ ∘L π).hasFDerivAt)
  have h0 : HasFDerivWithinAt h (0 : WithLp 2 (E × ℝ) →L[ℝ] ℝ) (graphOn f M) p := by
    refine (hasFDerivWithinAt_const (0 : ℝ) p _).congr (fun q hq ↦ ?_) (by simp [h, p])
    obtain ⟨u, -, rfl⟩ := hq
    simp [h]
  have := hh.hasFDerivWithinAt.unique_on h0 hz
  change (WithLp.ofLp z).2 - fderiv ℝ f y (WithLp.ofLp z).1 = 0 at this
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp, gradient, InnerProductSpace.toDual_symm_apply, Real.inner_apply]
  linarith

/-- At an interior point `y` of `M` where `f` is differentiable, the tangent space of the graph of `f|M` is the
hyperplane orthogonal to `(∇f(y), -1)`. -/
theorem tangentSpace_graphOn_eq {M : Set E} {f : E → ℝ} {y : E} (hM : M ∈ 𝓝 y)
    (hf : DifferentiableAt ℝ f y) :
    tangentSpace (graphOn f M) (WithLp.toLp 2 (y, f y)) =
      (ℝ ∙ WithLp.toLp 2 (gradient f y, (-1 : ℝ)))ᗮ := by
  refine le_antisymm (tangentSpace_graphOn_le hf) fun z hz ↦ ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, WithLp.prod_inner_apply] at hz
  have hz' : (WithLp.ofLp z).2 = fderiv ℝ f y (WithLp.ofLp z).1 := by
    rw [WithLp.ofLp_toLp, gradient, InnerProductSpace.toDual_symm_apply, Real.inner_apply] at hz
    linarith
  have := graphLift_mem_tangentSpace_graphOn (mem_of_mem_nhds hM) hf EventuallyEq.rfl
    (v := (WithLp.ofLp z).1) (by rw [tangentSpace_of_mem_nhds hM]; trivial)
  convert this
  rw [graphLift_apply, ← hz']

/-! ### Convergence of hyperplanes in the Grassmannian -/

section Hyperplane

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem starProjection_span_singleton_eq (a : G) :
    (ℝ ∙ a).starProjection = (‖a‖ ^ 2)⁻¹ • (innerSL ℝ a).smulRight a := by
  ext w
  simp [Submodule.starProjection_singleton, div_eq_inv_mul, smul_smul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `a_k → a ≠ 0` then the hyperplanes `(a_k)ᗮ` converge to `aᗮ` in the Grassmannian (the orthogonal
projections converge in operator norm). -/
theorem tendsto_starProjection_orthogonal_singleton {a : ℕ → G} {b : G} (hb : b ≠ 0)
    (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun k ↦ (ℝ ∙ a k)ᗮ.starProjection) atTop (𝓝 (ℝ ∙ b)ᗮ.starProjection) := by
  simp_rw [Submodule.starProjection_orthogonal', starProjection_span_singleton_eq]
  refine tendsto_const_nhds.sub ?_
  have h1 : ContinuousAt (fun a : G ↦ (‖a‖ ^ 2)⁻¹) b :=
    ((continuous_norm.pow 2).continuousAt).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))
  have h2 : Continuous (fun a : G ↦ (innerSL ℝ a).smulRight a) := by fun_prop
  have hcont : ContinuousAt (fun a : G ↦ (‖a‖ ^ 2)⁻¹ • (innerSL ℝ a).smulRight a) b :=
    h1.smul h2.continuousAt
  exact hcont.tendsto.comp ha

end Hyperplane

/-! ### The projection formula -/

/-- **Projection formula for the Clarke subdifferential** (Bolte–Daniilidis–Lewis–Shiota 2007, Proposition 4;
analytic part of arXiv:1909.10300v4, Theorem 3 (th:stratification)). Let `f` be locally Lipschitz, `(M i)` a `C¹`
stratification of `E` such that `f` is `C¹` on each stratum and the graph stratification `(graph f|M i)` of
`E × ℝ` has the Whitney-(a) property. Then for every `x` in a stratum `M j`,
`Proj_{T_x M j} ∂^c f(x) = {grad_{M j} f (x)}`. Only the frontier-free part of the stratification is used: the
`M i` cover `E` and are `C¹` submanifolds. -/
theorem image_starProjection_clarkeGrad {n : ℕ} {M : Fin n → Set E} {f : E → ℝ}
    (hf : LocallyLipschitz f) (hM : IsStratification 1 M) (hfM : ∀ i, IsCrOn 1 f (M i))
    (hW : HasWhitneyA (fun i ↦ graphOn f (M i))) {j : Fin n} {x : E} (hx : x ∈ M j) :
    (tangentSpace (M j) x).starProjection '' clarkeGrad f x = {stratumGrad (M j) f x} := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set S := ⋃ i, (M i \ interior (M i))
  have hS : (Measure.addHaar : Measure E) S = 0 :=
    measure_iUnion_null fun i ↦ (hM.isSubmanifold i).measure_diff_interior _ le_rfl
  have hfx := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  have hne := nonempty_clarkeGrad hfx
  rw [clarkeGrad_eq_convexHull_limGradAvoid hS hfx] at hne ⊢
  set P := (tangentSpace (M j) x).starProjection
  obtain ⟨F, hFd, hfF⟩ := (hfM j).exists_differentiableAt le_rfl hx
  have hgrad_mem := stratumGrad_mem_tangentSpace (M j) f x
  have key : ∀ w ∈ limGradAvoid f S x, P w = stratumGrad (M j) f x := by
    rintro w ⟨y, hyx, hyS, hgrad⟩
    have hfreq : ∃ i, ∃ᶠ k in atTop, y k ∈ M i := by
      by_contra! h
      obtain ⟨k, hk⟩ := (eventually_all.mpr h).exists
      obtain ⟨i, hi⟩ := hM.exists_mem (y k)
      exact hk i hi
    obtain ⟨i, hi⟩ := hfreq
    obtain ⟨φ, hφ, hφi⟩ := extraction_of_frequently_atTop hi
    set z := y ∘ φ
    have hz : Tendsto z atTop (𝓝 x) := hyx.comp hφ.tendsto_atTop
    have hzg : Tendsto (fun k ↦ gradient f (z k)) atTop (𝓝 w) := hgrad.comp hφ.tendsto_atTop
    have hint : ∀ k, M i ∈ 𝓝 (z k) := fun k ↦ by
      by_contra hni
      exact (hyS (φ k)).1 (mem_iUnion.mpr ⟨i, hφi k, fun h ↦ hni (mem_interior_iff_mem_nhds.mp h)⟩)
    have hdz : ∀ k, DifferentiableAt ℝ f (z k) := fun k ↦ (hyS (φ k)).2
    by_cases hij : i = j
    · -- `y_k` eventually lies in the interior of the stratum of `x`: continuity of the gradient.
      subst hij
      obtain ⟨U, hU, hxU, F', hF', hfF'⟩ := hfM i x hx
      have hF'd : DifferentiableAt ℝ F' x :=
        (hF'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxU)
      have hfF'' : f =ᶠ[𝓝[M i] x] F' := by
        filter_upwards [inter_mem_nhdsWithin (M i) (hU.mem_nhds hxU)] with u hu using hfF' hu
      have hcont : ContinuousAt (gradient F') x :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
          ((hF'.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hxU))
      have hev : ∀ᶠ k in atTop, gradient f (z k) = gradient F' (z k) := by
        filter_upwards [hz.eventually (hU.mem_nhds hxU)] with k hk
        have hloc : f =ᶠ[𝓝 (z k)] F' := by
          filter_upwards [hint k, hU.mem_nhds hk] with u h1 h2 using hfF' ⟨h1, h2⟩
        simp only [gradient, hloc.fderiv_eq]
      have hw : w = gradient F' x :=
        tendsto_nhds_unique hzg ((hcont.tendsto.comp hz).congr' (hev.mono fun k hk ↦ hk.symm))
      rw [hw, stratumGrad_eq hx hF'd hfF'']
    · -- Whitney (a) for the graph strata `graph f|M i` and `graph f|M j`.
      set u : ℕ → WithLp 2 (E × ℝ) := fun k ↦ WithLp.toLp 2 (z k, f (z k))
      have hu : Tendsto u atTop (𝓝 (WithLp.toLp 2 (x, f x))) :=
        ((WithLp.prod_continuous_toLp 2 E ℝ).tendsto _).comp
          (hz.prodMk_nhds ((hf.continuous.tendsto x).comp hz))
      have huM : ∀ k, u k ∈ graphOn f (M i) := fun k ↦ ⟨z k, hφi k, rfl⟩
      have hpj : WithLp.toLp 2 (x, f x) ∈ graphOn f (M j) := ⟨x, hx, rfl⟩
      have hpcl : WithLp.toLp 2 (x, f x) ∈ closure (graphOn f (M i)) :=
        mem_closure_of_tendsto hu (Eventually.of_forall huM)
      have hb : WithLp.toLp 2 (w, (-1 : ℝ)) ≠ 0 := by
        intro h
        have := congrArg (fun q ↦ (WithLp.ofLp q).2) h
        simp at this
      have hnk : Tendsto (fun k ↦ WithLp.toLp 2 (gradient f (z k), (-1 : ℝ))) atTop
          (𝓝 (WithLp.toLp 2 (w, (-1 : ℝ)))) :=
        ((WithLp.prod_continuous_toLp 2 E ℝ).tendsto _).comp (hzg.prodMk_nhds tendsto_const_nhds)
      have hproj := tendsto_starProjection_orthogonal_singleton hb hnk
      have hT : ∀ k, tangentSpace (graphOn f (M i)) (u k) =
          (ℝ ∙ WithLp.toLp 2 (gradient f (z k), (-1 : ℝ)))ᗮ :=
        fun k ↦ tangentSpace_graphOn_eq (hint k) (hdz k)
      have hle := hW i j hij _ ⟨hpcl, hpj⟩ u _ huM hu (by simpa only [hT] using hproj)
      rw [← Submodule.starProjection_eq_self_iff.mpr hgrad_mem]
      refine starProjection_eq_of_inner_eq fun v hv ↦ ?_
      have h1 := hle (graphLift_mem_tangentSpace_graphOn hx hFd hfF hv)
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, WithLp.prod_inner_apply,
        graphLift_apply, fderiv_apply_eq_inner_stratumGrad hx hFd hfF hv] at h1
      simp at h1
      linarith [real_inner_comm v w]
  have hconv : convexHull ℝ (limGradAvoid f S x) ⊆ {w | P w = stratumGrad (M j) f x} :=
    convexHull_min key ((convex_singleton _).linear_preimage P.toLinearMap)
  apply subset_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact hconv hw
  · rintro _ rfl
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw, hconv hw⟩

/-- **Projection formula**, arXiv:1909.10300v4, Theorem 3 (th:stratification), conditional form: if `f` is
locally Lipschitz and `(M i)` is a `C¹` Whitney stratification of `E` such that `f` is `C¹` on each stratum and
the graph stratification of `f` is Whitney-(a), then `(f, ∂^c f)` has a `C¹` variational stratification. The
existence of such a stratification for definable `f` (the o-minimal part of Theorem 3) is not formalized. -/
theorem hasVariationalStratification_clarkeGrad {n : ℕ} {M : Fin n → Set E} {f : E → ℝ}
    (hf : LocallyLipschitz f) (hM : IsStratification 1 M) (hWM : HasWhitneyA M)
    (hfM : ∀ i, IsCrOn 1 f (M i)) (hW : HasWhitneyA (fun i ↦ graphOn f (M i))) :
    HasVariationalStratification 1 f (clarkeGrad f) :=
  ⟨n, M, hM, hWM, hfM, fun _ _ hx ↦ image_starProjection_clarkeGrad hf hM hfM hW hx⟩

/-- With Theorem 4: under the hypotheses of `hasVariationalStratification_clarkeGrad`, `∂^c f` is a conservative
field for `f` (arXiv:1909.10300v4, §4.3: "a definable function `f` is a potential of its Clarke
subgradient"). -/
theorem isConservativeFieldFor_clarkeGrad_of_whitney {n : ℕ} {M : Fin n → Set E} {f : E → ℝ}
    (hf : LocallyLipschitz f) (hM : IsStratification 1 M) (hWM : HasWhitneyA M)
    (hfM : ∀ i, IsCrOn 1 f (M i)) (hW : HasWhitneyA (fun i ↦ graphOn f (M i))) :
    IsConservativeFieldFor (clarkeGrad f) f :=
  isConservativeFieldFor_of_hasVariationalStratification le_rfl hf (locallyBounded_clarkeGrad hf)
    (hasClosedGraph_clarkeGrad hf) (fun x ↦ (SVaiterLib.LocallyLipschitz.clarkeGrad_props hf x).2.1)
    (hasVariationalStratification_clarkeGrad hf hM hWM hfM hW)

end SVaiterLib.Conservative
