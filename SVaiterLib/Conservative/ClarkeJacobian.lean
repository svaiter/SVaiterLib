import SVaiterLib.Conservative.Jacobian
import SVaiterLib.Conservative.Tame.DefinableClarke
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# The Clarke Jacobian of a definable or semialgebraic map is a conservative mapping

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, Proposition 3 (iv) (the Clarke subdifferential of a definable locally Lipschitz
function is a conservative field), extended to maps `g : E → (τ → ℝ)` row by row with Lemma 3
(lem:DIjacobian): every matrix of the Clarke Jacobian `J^c g(x)` has its `i`-th row in `∂^c g_i(x)`, so the
Clarke Jacobian is contained in a conservative mapping.

The Clarke Jacobian is `VariationalAnalysis.clarkeJacobian` (the convex hull of the Bouligand Jacobian
`VariationalAnalysis.bouligandJacobian`, ported from PaperLib). For a locally Lipschitz map between
finite-dimensional spaces it has closed graph, is locally bounded and has nonempty values.

## Main declarations

* `SVaiterLib.Conservative.hasClosedGraph_clarkeJacobian`,
  `SVaiterLib.Conservative.locallyBounded_clarkeJacobian`, `SVaiterLib.Conservative.clarkeJacobian_nonempty`:
  the standing assumptions, for a locally Lipschitz map.
* `SVaiterLib.Conservative.clarkeJacobian_subset_rowAggregate`: `J^c g(x) ⊆ ∏_i ∂^c g_i(x)`, row by row.
* `SVaiterLib.Conservative.isConservativeMappingFor_clarkeJacobian_of_rows`: if every row Clarke
  subdifferential is a conservative field, the Clarke Jacobian is a conservative mapping.
* `SVaiterLib.Conservative.isConservativeMappingFor_clarkeJacobian_of_definable`: the Clarke Jacobian of a
  locally Lipschitz `g : ℝ^p → (τ → ℝ)` with every coordinate definable in an o-minimal structure.
* `SVaiterLib.Conservative.bouligandJacobian_transport`, `SVaiterLib.Conservative.clarkeJacobian_transport`:
  Bouligand and Clarke Jacobians under linear changes of coordinates.
* `SVaiterLib.Conservative.euclideanCoords`,
  `SVaiterLib.Conservative.isDefinableFunIn_coord_of_isSemialgebraicMap`: the coordinates of a semialgebraic
  map `(σ → ℝ) → (τ → ℝ)` (TauCeti's `IsSemialgebraicMap`), read in Euclidean coordinates, are definable in
  `Real.semialgebraicOMinimalStructure`.
* `SVaiterLib.Conservative.isConservativeMappingFor_clarkeJacobian_of_isSemialgebraicMap`: the Clarke
  Jacobian of a locally Lipschitz semialgebraic map `(σ → ℝ) → (τ → ℝ)` is a conservative mapping.
-/

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

open VariationalAnalysis (clarkeJacobian bouligandJacobian)

/-! ### Standing assumptions -/

section Standing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : E → F}

/-- The Clarke Jacobian of a locally Lipschitz map has closed graph. -/
theorem hasClosedGraph_clarkeJacobian (hg : LocallyLipschitz g) : HasClosedGraph (clarkeJacobian g) := by
  refine isSeqClosed_iff_isClosed.1 fun p q hp hq ↦ ?_
  obtain ⟨K, U, hU, hlip⟩ := hg q.1
  exact VariationalAnalysis.mem_clarkeJacobian_of_tendsto hU hlip
    ((continuous_fst.tendsto q).comp hq) hp ((continuous_snd.tendsto q).comp hq)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The Clarke Jacobian of a locally Lipschitz map is locally bounded. -/
theorem locallyBounded_clarkeJacobian (hg : LocallyLipschitz g) : LocallyBounded (clarkeJacobian g) := by
  intro x
  obtain ⟨K, U, hU, hlip⟩ := hg x
  refine ⟨interior U, interior_mem_nhds.2 hU,
    (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] F)) (r := K)).subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy M hM
  simpa [Metric.mem_closedBall, dist_zero_right] using
    VariationalAnalysis.norm_le_of_mem_clarkeJacobian (mem_interior_iff_mem_nhds.1 hy) hlip hM

/-- The Clarke Jacobian of a locally Lipschitz map has nonempty values (Rademacher). -/
theorem clarkeJacobian_nonempty (hg : LocallyLipschitz g) (x : E) : (clarkeJacobian g x).Nonempty := by
  obtain ⟨K, U, hU, hlip⟩ := hg x
  exact VariationalAnalysis.nonempty_clarkeJacobian hU hlip

end Standing

/-! ### Rows of the Clarke Jacobian -/

section Rows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {τ : Type*} [Fintype τ]

/-- **Clarke Jacobian ⊆ product of the row Clarke subdifferentials**: every `M ∈ J^c g(x)` has its
`i`-th row in `∂^c g_i(x)` (gradient form). -/
theorem clarkeJacobian_subset_rowAggregate (g : E → τ → ℝ) (x : E) :
    clarkeJacobian g x ⊆ rowAggregate (fun i ↦ clarkeGrad fun y ↦ g y i) x := by
  refine convexHull_min ?_ ?_
  · rintro M ⟨y, hy, hd, hM⟩ i
    let r : (E →L[ℝ] (τ → ℝ)) → E := fun N ↦
      (toDual ℝ E).symm ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) i).comp N)
    have hr : Continuous r := (toDual ℝ E).symm.continuous.comp
      (ContinuousLinearMap.compL ℝ E (τ → ℝ) ℝ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) i)).continuous
    have hg : ∀ k, gradient (fun z ↦ g z i) (y k) = r (fderiv ℝ g (y k)) := fun k ↦ by
      have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) i).hasFDerivAt.comp (y k)
        (hd k).hasFDerivAt).fderiv
      simp only [gradient, r]
      exact congrArg _ this
    refine ⟨r M, subset_convexHull ℝ _ ⟨y, hy, fun k ↦ differentiableAt_pi.1 (hd k) i, ?_⟩,
      fun h ↦ ?_⟩
    · simpa only [hg, Function.comp_def] using (hr.tendsto M).comp hM
    · simp only [r, toDual_symm_apply]
      rfl
  · intro V hV W hW a b ha hb hab i
    obtain ⟨v, hv, hVv⟩ := hV i
    obtain ⟨w, hw, hWw⟩ := hW i
    refine ⟨a • v + b • w, convex_clarkeGrad _ _ hv hw ha hb hab, fun h ↦ ?_⟩
    simp [hVv, hWw, inner_add_left, inner_smul_left]

/-- If the Clarke subdifferential of every coordinate `g_i` is a conservative field for `g_i`, then the
Clarke Jacobian of the locally Lipschitz map `g` is a conservative mapping for `g` (it is contained in the
row aggregate of Lemma 3, `isConservativeMappingFor_rowAggregate`). -/
theorem isConservativeMappingFor_clarkeJacobian_of_rows {g : E → τ → ℝ} (hg : LocallyLipschitz g)
    (hrow : ∀ i, IsConservativeFieldFor (clarkeGrad fun y ↦ g y i) fun y ↦ g y i) :
    IsConservativeMappingFor (clarkeJacobian g) g where
  locallyLipschitz := hg
  chainRule γ hγ := by
    filter_upwards [(isConservativeMappingFor_rowAggregate hrow).chainRule γ hγ] with t ht htI
    exact ⟨(ht htI).1, fun V hV ↦ (ht htI).2 V (clarkeJacobian_subset_rowAggregate g _ hV)⟩

/-- **The Clarke Jacobian of a definable map is a conservative mapping** (arXiv:1909.10300v4,
Proposition 3 (iv), row by row): if `g : ℝ^p → (τ → ℝ)` is locally Lipschitz and every coordinate of `g`
is definable in the o-minimal structure `S`, then `J^c g` is a conservative mapping for `g`. -/
theorem isConservativeMappingFor_clarkeJacobian_of_definable {S : Real.OMinimalStructure} {p : ℕ}
    {g : EuclideanSpace ℝ (Fin p) → τ → ℝ} (hdef : ∀ i, IsDefinableFunIn S fun x ↦ g x i)
    (hg : LocallyLipschitz g) : IsConservativeMappingFor (clarkeJacobian g) g :=
  isConservativeMappingFor_clarkeJacobian_of_rows hg fun i ↦
    isConservativeFieldFor_clarkeGrad_of_definable (hdef i)
      ((LipschitzWith.eval (α := fun _ : τ ↦ ℝ) i).locallyLipschitz.comp hg)

end Rows

/-! ### Linear changes of coordinates -/

section Transport

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The Bouligand Jacobian under linear changes of coordinates:
`∂_B (e₂ ∘ f ∘ e₁⁻¹)(x') = e₂ ∘ ∂_B f(e₁⁻¹ x') ∘ e₁⁻¹`. -/
theorem bouligandJacobian_transport (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F') (f : E → F) (x' : E') :
    bouligandJacobian (fun y ↦ e₂ (f (e₁.symm y))) x' =
      e₁.arrowCongr e₂ '' bouligandJacobian f (e₁.symm x') := by
  ext M'
  constructor
  · rintro ⟨y, hy, hd, hM⟩
    refine ⟨(e₁.arrowCongr e₂).symm M', ⟨fun k ↦ e₁.symm (y k),
      (e₁.symm.continuous.tendsto _).comp hy,
      fun k ↦ (differentiableAt_transport_iff e₁ e₂ f (y k)).1 (hd k), ?_⟩,
      ContinuousLinearEquiv.apply_symm_apply _ _⟩
    have := ((e₁.arrowCongr e₂).symm.continuous.tendsto _).comp hM
    simpa only [Function.comp_def, fderiv_transport, ContinuousLinearEquiv.symm_apply_apply]
      using this
  · rintro ⟨M, ⟨y, hy, hd, hM⟩, rfl⟩
    refine ⟨fun k ↦ e₁ (y k), ?_, fun k ↦ ?_, ?_⟩
    · simpa [Function.comp_def] using (e₁.continuous.tendsto _).comp hy
    · rw [differentiableAt_transport_iff]; simpa using hd k
    · have := ((e₁.arrowCongr e₂).continuous.tendsto _).comp hM
      simpa [Function.comp_def, fderiv_transport] using this

/-- **The Clarke Jacobian under linear changes of coordinates**:
`J^c (e₂ ∘ f ∘ e₁⁻¹)(x') = e₂ ∘ J^c f(e₁⁻¹ x') ∘ e₁⁻¹`. -/
theorem clarkeJacobian_transport (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F') (f : E → F) (x' : E') :
    clarkeJacobian (fun y ↦ e₂ (f (e₁.symm y))) x' =
      e₁.arrowCongr e₂ '' clarkeJacobian f (e₁.symm x') := by
  rw [VariationalAnalysis.clarkeJacobian_def, VariationalAnalysis.clarkeJacobian_def,
    bouligandJacobian_transport]
  exact (LinearMap.image_convexHull
    ((e₁.arrowCongr e₂ : (E →L[ℝ] F) →L[ℝ] (E' →L[ℝ] F')) : (E →L[ℝ] F) →ₗ[ℝ] (E' →L[ℝ] F'))
    _).symm

end Transport

/-! ### Semialgebraic maps -/

section Semialgebraic

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Euclidean coordinates on `σ → ℝ`, through `Fintype.equivFin σ`. -/
noncomputable def euclideanCoords (σ : Type*) [Fintype σ] :
    (σ → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card σ)) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin σ).symm).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Fintype.card σ)) ℝ).symm

theorem euclideanCoords_symm_toLp (y : Fin (Fintype.card σ) → ℝ) :
    (euclideanCoords σ).symm (WithLp.toLp 2 y) = fun s ↦ y (Fintype.equivFin σ s) := by
  ext s
  simp [euclideanCoords, LinearEquiv.funCongrLeft_apply]

/-- The coordinates of a semialgebraic map `f : (σ → ℝ) → (τ → ℝ)`, read in Euclidean coordinates on
the domain, are definable in the o-minimal structure of semialgebraic sets. -/
theorem isDefinableFunIn_coord_of_isSemialgebraicMap {f : (σ → ℝ) → (τ → ℝ)}
    (hf : TauCeti.IsSemialgebraicMap f) (i : τ) :
    IsDefinableFunIn Real.semialgebraicOMinimalStructure
      (fun x ↦ f ((euclideanCoords σ).symm x) i) := by
  set p := Fintype.card σ
  let P₁ : (Fin (p + 1) → ℝ) → (σ → ℝ) := fun z s ↦ z (Fin.castSucc (Fintype.equivFin σ s))
  have h₁ : TauCeti.IsSemialgebraicMap P₁ := by
    have := TauCeti.isSemialgebraicMap_eval (R := ℝ)
      (fun s : σ ↦ MvPolynomial.X (Fin.castSucc (Fintype.equivFin σ s)))
    convert this using 1
    funext z s
    simp [P₁]
  have h₂ : TauCeti.IsSemialgebraicMap fun (w : τ → ℝ) (_ : Unit) ↦ w i := by
    have := TauCeti.isSemialgebraicMap_eval (R := ℝ) (fun _ : Unit ↦ MvPolynomial.X i)
    convert this using 1
    funext w u
    simp
  have hG : TauCeti.IsSemialgebraicMap fun (z : Fin (p + 1) → ℝ) (_ : Unit) ↦ z (Fin.last p) := by
    have := TauCeti.isSemialgebraicMap_eval (R := ℝ) (fun _ : Unit ↦ MvPolynomial.X (Fin.last p))
    convert this using 1
    funext z u
    simp
  have hH := h₂.comp (hf.comp h₁)
  have := (TauCeti.isSemialgebraicOn_univ.2 hG).isSemialgebraic_inter_setOf_eq
    (TauCeti.isSemialgebraicOn_univ.2 hH)
  show _ ∈ Real.semialgebraicOMinimalStructure.definableSets (p + 1)
  rw [Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
  convert this using 1
  ext z
  simp only [mem_ofPred_eq, univ_inter, Function.comp_apply, funext_iff, forall_const, P₁]
  rw [euclideanCoords_symm_toLp]
  rfl

/-- **The Clarke Jacobian of a semialgebraic map is a conservative mapping**: for a locally Lipschitz
semialgebraic `f : (σ → ℝ) → (τ → ℝ)` (TauCeti's `IsSemialgebraicMap`), `J^c f` is a conservative mapping
for `f`. With `hasClosedGraph_clarkeJacobian`, `locallyBounded_clarkeJacobian` and `clarkeJacobian_nonempty`,
it is a conservative Jacobian in the sense of Bolte–Pauwels (arXiv:1909.10300v4, Proposition 3 (iv) applied
to the coordinates of `f`, semialgebraic sets forming an o-minimal structure). -/
theorem isConservativeMappingFor_clarkeJacobian_of_isSemialgebraicMap {f : (σ → ℝ) → (τ → ℝ)}
    (hsa : TauCeti.IsSemialgebraicMap f) (hf : LocallyLipschitz f) :
    IsConservativeMappingFor (clarkeJacobian f) f := by
  let e := euclideanCoords σ
  have hgL : LocallyLipschitz fun x ↦ f (e.symm x) :=
    hf.comp (e.symm : EuclideanSpace ℝ (Fin (Fintype.card σ)) →L[ℝ] (σ → ℝ)).lipschitzWith.locallyLipschitz
  have h := (isConservativeMappingFor_clarkeJacobian_of_definable
    (fun i ↦ isDefinableFunIn_coord_of_isSemialgebraicMap hsa i) hgL).transport e.symm
    (ContinuousLinearEquiv.refl ℝ (τ → ℝ))
  convert h using 1
  · funext x
    have ht := clarkeJacobian_transport e (ContinuousLinearEquiv.refl ℝ (τ → ℝ)) f (e x)
    simp only [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply] at ht
    have hid : ∀ M : (σ → ℝ) →L[ℝ] (τ → ℝ),
        e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ (τ → ℝ))
          (e.arrowCongr (ContinuousLinearEquiv.refl ℝ (τ → ℝ)) M) = M := fun M ↦ by
      ext v; simp [ContinuousLinearEquiv.arrowCongr_apply]
    rw [ContinuousLinearEquiv.symm_symm, ht, image_image]
    simp only [hid, image_id']
  · funext x
    change f x = f (e.symm (e x))
    rw [e.symm_apply_apply]

end Semialgebraic

end SVaiterLib.Conservative
