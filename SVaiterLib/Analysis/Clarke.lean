import Mathlib
import SVaiterLib.Conservative.Basic
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

/-!
# The Clarke subdifferential in gradient form

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §2 ("Notations"): for `f` locally Lipschitz on `ℝ^p`, the Clarke subgradient is
`∂^c f(x) = conv {v | ∃ y_k → x, f differentiable at y_k, ∇f(y_k) → v}`.

Here `E` is a finite-dimensional real inner product space. The paper writes `conv`, not `cl conv`: the set of
limiting gradients is compact for `f` locally Lipschitz, so its convex hull is compact (Carathéodory), hence
closed.

## Main definitions

* `SVaiterLib.limGradAvoid f S x`: limits of `∇f(y_k)` along `y_k → x`, `y_k ∉ S`, `f` differentiable at `y_k`.
* `SVaiterLib.bouligandGrad f x`: the same with `S = ∅`.
* `SVaiterLib.clarkeGrad f x`: the Clarke subdifferential `conv (bouligandGrad f x)` (the paper's definition).

## Main results

* `SVaiterLib.clarkeGrad_eq_clarkeGradSubdiff`: equivalence with Clarke's definition through the generalized
  directional derivative (`VariationalAnalysis.clarkeGradSubdiff`), for `f` locally Lipschitz at `x`.
* `SVaiterLib.clarkeGrad_eq_convexHull_limGradAvoid`: Clarke's Theorem 2.5.1 (null-set version): the gradients
  may be taken outside any Lebesgue-null set.
* `nonempty_clarkeGrad`, `convex_clarkeGrad`, `isCompact_clarkeGrad`, `isClosed_clarkeGrad`,
  `hasClosedGraph_clarkeGrad`, `locallyBounded_clarkeGrad`, `supportMax_clarkeGrad`,
  `zero_mem_clarkeGrad_of_isLocalExtr` (Fermat rule).

The proofs transport the ported PaperLib results (`VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff` and its
null-set version `clarkeSubdiff_subset_convexHull_bouligandJacobianAvoid`) through the Riesz isomorphism
`InnerProductSpace.toDual`.
-/

open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace NNReal

namespace SVaiterLib

open VariationalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Limiting gradients avoiding `S`: `v` such that `∇f(y_k) → v` for some `y_k → x` with `y_k ∉ S` and `f`
differentiable at `y_k`. -/
def limGradAvoid (f : E → ℝ) (S : Set E) (x : E) : Set E :=
  {v | ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ (∀ k, y k ∉ S ∧ DifferentiableAt ℝ f (y k)) ∧
    Tendsto (fun k ↦ gradient f (y k)) atTop (𝓝 v)}

/-- Limiting (Bouligand) gradients: `v` such that `∇f(y_k) → v` for some `y_k → x` with `f` differentiable at
`y_k`. -/
def bouligandGrad (f : E → ℝ) (x : E) : Set E :=
  {v | ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ (∀ k, DifferentiableAt ℝ f (y k)) ∧
    Tendsto (fun k ↦ gradient f (y k)) atTop (𝓝 v)}

/-- **Clarke subdifferential** in gradient form, as defined in arXiv:1909.10300v4, §2 (Notations):
`∂^c f(x) = conv {v | ∃ y_k → x, f differentiable at y_k, ∇f(y_k) → v}`. -/
def clarkeGrad (f : E → ℝ) (x : E) : Set E := convexHull ℝ (bouligandGrad f x)

theorem clarkeGrad_def (f : E → ℝ) (x : E) : clarkeGrad f x = convexHull ℝ (bouligandGrad f x) := rfl

@[simp] theorem limGradAvoid_empty (f : E → ℝ) (x : E) : limGradAvoid f ∅ x = bouligandGrad f x := by
  ext; simp [limGradAvoid, bouligandGrad]

theorem limGradAvoid_subset_bouligandGrad (f : E → ℝ) (S : Set E) (x : E) :
    limGradAvoid f S x ⊆ bouligandGrad f x :=
  fun _ ⟨y, hy, hd, hg⟩ ↦ ⟨y, hy, fun k ↦ (hd k).2, hg⟩

theorem bouligandGrad_subset_clarkeGrad (f : E → ℝ) (x : E) : bouligandGrad f x ⊆ clarkeGrad f x :=
  subset_convexHull ℝ _

theorem convex_clarkeGrad (f : E → ℝ) (x : E) : Convex ℝ (clarkeGrad f x) := convex_convexHull ℝ _

theorem gradient_mem_bouligandGrad {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    gradient f x ∈ bouligandGrad f x :=
  ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ hf, tendsto_const_nhds⟩

theorem gradient_mem_clarkeGrad {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    gradient f x ∈ clarkeGrad f x :=
  bouligandGrad_subset_clarkeGrad f x (gradient_mem_bouligandGrad hf)

private lemma innerSL_eq_toDual (v : E) : innerSL ℝ v = InnerProductSpace.toDual ℝ E v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply]

private lemma toDual_gradient (f : E → ℝ) (y : E) :
    InnerProductSpace.toDual ℝ E (gradient f y) = fderiv ℝ f y := by
  simp [gradient]

/-- The Riesz map sends limiting gradients avoiding `S` to the limiting Jacobians avoiding `S`. -/
private lemma toDual_mem_bouligandJacobianAvoid {f : E → ℝ} {S : Set E} {x v : E}
    (hv : v ∈ limGradAvoid f S x) :
    InnerProductSpace.toDual ℝ E v ∈ bouligandJacobianAvoid f S x := by
  obtain ⟨y, hy, hd, hg⟩ := hv
  refine ⟨y, hy, hd, ?_⟩
  have := ((InnerProductSpace.toDual ℝ E).continuous.tendsto v).comp hg
  simpa [Function.comp_def, toDual_gradient] using this

private lemma toDual_symm_mem_limGradAvoid {f : E → ℝ} {S : Set E} {x : E} {M : E →L[ℝ] ℝ}
    (hM : M ∈ bouligandJacobianAvoid f S x) :
    (InnerProductSpace.toDual ℝ E).symm M ∈ limGradAvoid f S x := by
  obtain ⟨y, hy, hd, hg⟩ := hM
  exact ⟨y, hy, hd, ((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto M).comp hg⟩

/-- Limiting gradients belong to Clarke's subdifferential defined through the generalized directional
derivative (no assumption on `f`). -/
theorem bouligandGrad_subset_clarkeGradSubdiff (f : E → ℝ) (x : E) :
    bouligandGrad f x ⊆ clarkeGradSubdiff f x := by
  intro v hv
  rw [mem_clarkeGradSubdiff_iff, innerSL_eq_toDual]
  rw [← limGradAvoid_empty] at hv
  have h := toDual_mem_bouligandJacobianAvoid hv
  have hB : bouligandJacobianAvoid f ∅ x = bouligandJacobian f x := by
    ext; simp [bouligandJacobianAvoid]
  rw [hB] at h
  exact bouligandJacobian_subset_clarkeSubdiff f x h

theorem clarkeGrad_subset_clarkeGradSubdiff (f : E → ℝ) (x : E) :
    clarkeGrad f x ⊆ clarkeGradSubdiff f x :=
  convexHull_min (bouligandGrad_subset_clarkeGradSubdiff f x) (convex_clarkeGradSubdiff f x)

private lemma isLinearMap_toDual_symm :
    IsLinearMap ℝ (fun M : E →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ E).symm M) :=
  ⟨fun a b ↦ map_add _ a b, fun c M ↦ by simp⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_lipschitzOnWith {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨K.toNNReal, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1
    (by rwa [Real.coe_toNNReal K hK.nonneg])⟩

/-- **Clarke's Theorem 2.5.1**, null-set version, Hilbert form: for `f` locally Lipschitz at `x` and `S`
Haar-null, Clarke's subdifferential is contained in the convex hull of the limiting gradients along sequences
avoiding `S`. -/
theorem clarkeGradSubdiff_subset_convexHull_limGradAvoid [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {S : Set E} (hS : μ S = 0) {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    clarkeGradSubdiff f x ⊆ convexHull ℝ (limGradAvoid f S x) := by
  obtain ⟨K, U, hU, hlip⟩ := exists_lipschitzOnWith hf
  intro g hg
  have h1 := clarkeSubdiff_subset_convexHull_bouligandJacobianAvoid hS hU hlip hg
  have h2 : convexHull ℝ (bouligandJacobianAvoid f S x) ⊆
      (fun M ↦ (InnerProductSpace.toDual ℝ E).symm M) ⁻¹' convexHull ℝ (limGradAvoid f S x) :=
    convexHull_min (fun M hM ↦ subset_convexHull ℝ _ (toDual_symm_mem_limGradAvoid hM))
      ((convex_convexHull ℝ _).is_linear_preimage isLinearMap_toDual_symm)
  have h3 := h2 h1
  simp only [mem_preimage] at h3
  have : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ g) = g := by
    rw [innerSL_eq_toDual, LinearIsometryEquiv.symm_apply_apply]
  rwa [this] at h3

/-- **Equivalence of the two definitions of the Clarke subdifferential**: for `f` locally Lipschitz at `x`, the
paper's `conv {lim ∇f(y_k)}` (arXiv:1909.10300v4, §2) equals Clarke's subdifferential defined through the
generalized directional derivative, `{g | ∀ v, ⟪g, v⟫ ≤ f°(x; v)}` ([Clarke 1983, Theorem 2.5.1]). -/
theorem clarkeGrad_eq_clarkeGradSubdiff {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    clarkeGrad f x = clarkeGradSubdiff f x := by
  refine subset_antisymm (clarkeGrad_subset_clarkeGradSubdiff f x) ?_
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have h := clarkeGradSubdiff_subset_convexHull_limGradAvoid
    (μ := (Module.Basis.ofVectorSpace ℝ E).addHaar) (S := ∅) measure_empty hf
  rwa [limGradAvoid_empty] at h

/-- **Clarke's Theorem 2.5.1**, null-set version (arXiv:1909.10300v4, proof of Corollary 1): for `f` locally
Lipschitz at `x` and any Haar-null set `S`,
`∂^c f(x) = conv {lim ∇f(y_k) : y_k → x, y_k ∉ S, f differentiable at y_k}`. -/
theorem clarkeGrad_eq_convexHull_limGradAvoid [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {S : Set E} (hS : μ S = 0) {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    clarkeGrad f x = convexHull ℝ (limGradAvoid f S x) := by
  refine subset_antisymm ?_ (convexHull_mono (limGradAvoid_subset_bouligandGrad f S x))
  rw [clarkeGrad_eq_clarkeGradSubdiff hf]
  exact clarkeGradSubdiff_subset_convexHull_limGradAvoid hS hf

/-- Version of `clarkeGrad_eq_convexHull_limGradAvoid` for the Lebesgue measure `volume`. -/
theorem clarkeGrad_eq_convexHull_limGradAvoid_volume [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {S : Set E} (hS : volume S = 0) {x : E} (hf : IsLocallyLipschitzAt f x) :
    clarkeGrad f x = convexHull ℝ (limGradAvoid f S x) :=
  clarkeGrad_eq_convexHull_limGradAvoid hS hf

theorem isClosed_clarkeGrad {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    IsClosed (clarkeGrad f x) := by
  rw [clarkeGrad_eq_clarkeGradSubdiff hf]; exact isClosed_clarkeGradSubdiff f x

theorem nonempty_clarkeGrad {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    (clarkeGrad f x).Nonempty := by
  rw [clarkeGrad_eq_clarkeGradSubdiff hf]; exact hf.nonempty_clarkeGradSubdiff

theorem norm_le_of_mem_clarkeGrad {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {v : E} (hv : v ∈ clarkeGrad f x) : ‖v‖ ≤ K := by
  rw [clarkeGrad_eq_clarkeGradSubdiff hf.isLocallyLipschitzAt] at hv
  exact hf.norm_le_of_mem_clarkeGradSubdiff hv

theorem isCompact_clarkeGrad {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    IsCompact (clarkeGrad f x) := by
  obtain ⟨K, hK⟩ := hf
  rw [clarkeGrad_eq_clarkeGradSubdiff hK.isLocallyLipschitzAt]
  exact hK.isCompact_clarkeGradSubdiff

/-- Closed graph (sequential form): if `f` is locally Lipschitz at `x`, `y_k → x`, `v_k → v` and
`v_k ∈ ∂^c f(y_k)`, then `v ∈ ∂^c f(x)`. -/
theorem mem_clarkeGrad_of_tendsto {f : E → ℝ} (hf : LocallyLipschitz f) {y v : ℕ → E} {x w : E}
    (hy : Tendsto y atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 w)) (hmem : ∀ k, v k ∈ clarkeGrad f (y k)) :
    w ∈ clarkeGrad f x := by
  have hf' := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf
  rw [clarkeGrad_eq_clarkeGradSubdiff (hf' x)]
  exact mem_clarkeGradSubdiff_of_tendsto (hf' x) hy hv
    (.of_forall fun k ↦ by rw [← clarkeGrad_eq_clarkeGradSubdiff (hf' (y k))]; exact hmem k)

/-- The Clarke subdifferential of a locally Lipschitz function has closed graph. -/
theorem hasClosedGraph_clarkeGrad {f : E → ℝ} (hf : LocallyLipschitz f) :
    Conservative.HasClosedGraph (clarkeGrad f) := by
  refine isSeqClosed_iff_isClosed.1 fun p q hp hq ↦ ?_
  exact mem_clarkeGrad_of_tendsto hf ((continuous_fst.tendsto q).comp hq)
    ((continuous_snd.tendsto q).comp hq) hp

/-- The Clarke subdifferential of a locally Lipschitz function is locally bounded. -/
theorem locallyBounded_clarkeGrad {f : E → ℝ} (hf : LocallyLipschitz f) :
    Conservative.LocallyBounded (clarkeGrad f) := by
  intro x
  obtain ⟨K, U, hU, hlip⟩ := hf x
  refine ⟨interior U, interior_mem_nhds.2 hU, (Metric.isBounded_closedBall (x := (0 : E))
    (r := K)).subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy v hv
  have hy' : IsLocallyLipschitzWithAt (K : ℝ) f y :=
    isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, mem_interior_iff_mem_nhds.1 hy, hlip⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_of_mem_clarkeGrad hy' hv

/-- **Support function of the Clarke subdifferential**: `max_{v ∈ ∂^c f(x)} ⟪d, v⟫ = f°(x; d)`. -/
theorem supportMax_clarkeGrad {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) (d : E) :
    Conservative.supportMax (clarkeGrad f x) d = (clarkeDirDeriv f x d).toReal := by
  obtain ⟨K, hK⟩ := hf
  rw [hK.clarkeDirDeriv_eq_sSup_inner, clarkeGrad_eq_clarkeGradSubdiff hK.isLocallyLipschitzAt,
    Conservative.supportMax]
  simp_rw [real_inner_comm d]

/-- **Fermat rule** for the Clarke subdifferential: at a local minimum or maximum, `0 ∈ ∂^c f(x)`. -/
theorem zero_mem_clarkeGrad_of_isLocalExtr {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x)
    (hx : IsLocalExtr f x) : (0 : E) ∈ clarkeGrad f x := by
  rw [clarkeGrad_eq_clarkeGradSubdiff hf]; exact zero_mem_clarkeGradSubdiff_of_isLocalExtr hx

/-- `LocallyLipschitz` versions of the basic properties: nonempty compact convex values. -/
theorem LocallyLipschitz.clarkeGrad_props {f : E → ℝ} (hf : LocallyLipschitz f) (x : E) :
    (clarkeGrad f x).Nonempty ∧ IsCompact (clarkeGrad f x) ∧ Convex ℝ (clarkeGrad f x) :=
  have hx := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  ⟨nonempty_clarkeGrad hx, isCompact_clarkeGrad hx, convex_clarkeGrad f x⟩

end SVaiterLib
