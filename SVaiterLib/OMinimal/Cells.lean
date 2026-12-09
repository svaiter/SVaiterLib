import Mathlib
import SVaiterLib.Conservative.Tame.Stratification
import SVaiterLib.OMinimal.Dimension

/-!
# `C¹` cells are submanifolds; `C¹` cell decompositions of `EuclideanSpace`

Bridge between the ported PaperLib cells (`Real.OMinimalStructure.IsSmoothCell`, in `Fin n → ℝ`) and the
submanifolds of `SVaiterLib/Conservative/Tame/Stratification.lean` (`IsSubmanifold`, `tangentSpace`,
`IsCrOn`), used for the stratifications of arXiv:1909.10300v4, §4.

## Main results

* `isSubmanifold_image_of_section`, `finrank_tangentSpace_image_of_section`: if `ℓ : E → F` is continuous
  linear, `V ⊆ F` open and `Φ` a `C^r` map on `V` with `ℓ ∘ Φ = id`, then `Φ '' V` is a `C^r` submanifold
  (graph charts over `(ker ℓ)ᗮ`, globalized with a bump function), whose tangent spaces have dimension
  `dim F` when `ℓ` is onto and `r ≥ 1`.
* `isSubmanifold_of_isSmoothCell`: a `C^k` cell, transported to `EuclideanSpace ℝ (Fin n)`, is a `C^k`
  submanifold; `finrank_tangentSpace_of_isSmoothCell`: for `k ≥ 1` its tangent spaces have dimension
  `τ.dim`, which is also its o-minimal dimension (`dimE_of_isSmoothCell`).
* `isCrOn_of_isCellFunOn`: a `C^k` cell function is `C^k` on the cell (`IsCrOn`).
* `exists_cellDecomposition`: a finite partition of `EuclideanSpace ℝ (Fin n)` into nonempty definable `C¹`
  submanifolds adapted to finitely many definable sets, on which finitely many definable functions are `C¹`,
  with dimensions read off both from `dimE` and from the tangent spaces.

The frontier condition is not part of a cell decomposition; it needs the frontier inequality
(`dim_closure_diff_lt`) and a refinement argument (see the report).
-/

open Set Filter Topology Metric
open Real.OMinimalStructure
open SVaiterLib.Conservative (IsSubmanifold tangentSpace IsCrOn tangentConeAt_eq_of_chart)

namespace SVaiterLib.OMinimal

/-! ### Images of sections of a linear surjection are submanifolds -/

section Section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chart subspace attached to a linear map `ℓ : E → F`: the orthogonal complement of its kernel. -/
noncomputable abbrev sectionSubspace (ℓ : E →L[ℝ] F) : Submodule ℝ E :=
  (LinearMap.ker (ℓ : E →ₗ[ℝ] F))ᗮ

theorem orthogonal_sectionSubspace (ℓ : E →L[ℝ] F) :
    (sectionSubspace ℓ)ᗮ = LinearMap.ker (ℓ : E →ₗ[ℝ] F) :=
  Submodule.orthogonal_orthogonal _

theorem map_orthogonalProjectionOnto_sectionSubspace (ℓ : E →L[ℝ] F) (y : E) :
    ℓ ((sectionSubspace ℓ).orthogonalProjectionOnto y : E) = ℓ y := by
  set T := sectionSubspace ℓ
  have hy := T.starProjection_add_starProjection_orthogonal y
  rw [Submodule.starProjection_apply, Submodule.starProjection_apply] at hy
  have key : ∀ v ∈ Tᗮ, ℓ v = 0 := fun v hv ↦ by
    rw [orthogonal_sectionSubspace] at hv
    exact hv
  have h0 : ℓ (Tᗮ.orthogonalProjectionOnto y : E) = 0 := key _ (Tᗮ.orthogonalProjectionOnto y).2
  conv_rhs => rw [← hy]
  rw [map_add, h0, add_zero]

/-- **Local graph chart of the image of a section.** Let `ℓ : E → F` be continuous linear, `V ⊆ F` open
and `Φ : F → E` a `C^r` map on `V` with `ℓ ∘ Φ = id` on `V`. Near each of its points, `Φ '' V` is the graph
of a (global) `C^r` map `T → Tᗮ` over `T = (ker ℓ)ᗮ`. -/
theorem exists_chart_of_section (ℓ : E →L[ℝ] F) {V : Set F} (hV : IsOpen V) {Φ : F → E} {r : ℕ}
    (hΦ : ContDiffOn ℝ r Φ V) (hℓΦ : ∀ w ∈ V, ℓ (Φ w) = w) {x : E} (hx : x ∈ Φ '' V) :
    ∃ (g : sectionSubspace ℓ → (sectionSubspace ℓ)ᗮ) (U : Set E), IsOpen U ∧ x ∈ U ∧
      ContDiff ℝ r g ∧ Φ '' V ∩ U = {y ∈ U | (sectionSubspace ℓ)ᗮ.orthogonalProjectionOnto y =
        g ((sectionSubspace ℓ).orthogonalProjectionOnto y)} := by
  set T := sectionSubspace ℓ
  set P := T.orthogonalProjectionOnto
  set Q := Tᗮ.orthogonalProjectionOnto
  have hℓP : ∀ y, ℓ (P y : E) = ℓ y := map_orthogonalProjectionOnto_sectionSubspace ℓ
  set h : T → Tᗮ := fun t ↦ Q (Φ (ℓ t))
  set O : Set T := {t | ℓ t ∈ V}
  have hO : IsOpen O := hV.preimage (ℓ.continuous.comp continuous_subtype_val)
  have hh : ContDiffOn ℝ r h O := by
    have h1 : ContDiffOn ℝ r (fun t : T ↦ Φ (ℓ t)) O :=
      hΦ.comp (ℓ.comp T.subtypeL).contDiff.contDiffOn fun t ht ↦ ht
    exact Q.contDiff.comp_contDiffOn h1
  obtain ⟨w₀, hw₀, rfl⟩ := hx
  set t₀ := P (Φ w₀)
  have ht₀ : t₀ ∈ O := by
    show ℓ (t₀ : E) ∈ V
    rw [hℓP, hℓΦ w₀ hw₀]
    exact hw₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t₀ ht₀
  let c : ContDiffBump t₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set g : T → Tᗮ := fun t ↦ c t • h t
  have hsupp : tsupport c ⊆ O := by
    rw [c.tsupport_eq]
    exact (closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hball
  have hg : ContDiff ℝ r g := by
    refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
    by_cases ht : t ∈ O
    · have hc : ContDiffAt ℝ r (fun t ↦ c t) t := by
        have := c.contDiff (n := (r : ℕ∞))
        exact_mod_cast this.contDiffAt
      exact hc.smul (hh.contDiffAt (hO.mem_nhds ht))
    · have h0 := notMem_tsupport_iff_eventuallyEq.mp fun h' ↦ ht (hsupp h')
      refine contDiffAt_const (c := (0 : Tᗮ)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with s hs
      simp [g, hs]
  set U : Set E := P ⁻¹' ball t₀ (ε / 4)
  have hU : IsOpen U := isOpen_ball.preimage P.continuous
  have hgU : ∀ y ∈ U, g (P y) = h (P y) ∧ P y ∈ O := by
    intro y hy
    refine ⟨?_, hball (ball_subset_ball (show ε / 4 ≤ ε by linarith) hy)⟩
    simp only [g]
    rw [c.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  refine ⟨g, U, hU, by simp [U, t₀, hε], hg, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hyU⟩
    refine ⟨hyU, ?_⟩
    rw [(hgU _ hyU).1]
    simp only [h, hℓP, hℓΦ w hw]
  · rintro ⟨hyU, hQ⟩
    rw [(hgU y hyU).1] at hQ
    have hyV : ℓ y ∈ V := by
      have := (hgU y hyU).2
      simp only [O, mem_ofPred_eq, hℓP] at this
      exact this
    refine ⟨⟨ℓ y, hyV, ?_⟩, hyU⟩
    -- `v = Φ (ℓ y) - y` lies in `T` (its `Tᗮ`-component vanishes) and in `ker ℓ = Tᗮ`.
    set v := Φ (ℓ y) - y
    have hv1 : v ∈ Tᗮᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub]
      simp only [h, hℓP] at hQ
      rw [hQ, sub_self]
    have hv2 : v ∈ Tᗮ := by
      rw [orthogonal_sectionSubspace]
      show ℓ v = 0
      simp [v, hℓΦ _ hyV]
    have : v = 0 := by
      have := Submodule.mem_inf.mpr ⟨hv2, hv1⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
    exact sub_eq_zero.mp this

/-- **The image of a `C^r` section of a linear map is a `C^r` submanifold.** -/
theorem isSubmanifold_image_of_section (ℓ : E →L[ℝ] F) {V : Set F} (hV : IsOpen V) {Φ : F → E}
    {r : ℕ} (hΦ : ContDiffOn ℝ r Φ V) (hℓΦ : ∀ w ∈ V, ℓ (Φ w) = w) : IsSubmanifold r (Φ '' V) := by
  intro x hx
  obtain ⟨g, U, hU, hxU, hg, hMU⟩ := exists_chart_of_section ℓ hV hΦ hℓΦ hx
  exact ⟨sectionSubspace ℓ, inferInstance, g, U, hU, hxU, hg, hMU⟩

/-- The tangent spaces of the image of a `C^r` section (`r ≥ 1`) of a linear surjection `ℓ : E → F` have
dimension `dim F`. -/
theorem finrank_tangentSpace_image_of_section (ℓ : E →L[ℝ] F) (hℓ : Function.Surjective ℓ)
    {V : Set F} (hV : IsOpen V) {Φ : F → E} {r : ℕ} (hr : 1 ≤ r) (hΦ : ContDiffOn ℝ r Φ V)
    (hℓΦ : ∀ w ∈ V, ℓ (Φ w) = w) {x : E} (hx : x ∈ Φ '' V) :
    Module.finrank ℝ (tangentSpace (Φ '' V) x) = Module.finrank ℝ F := by
  obtain ⟨g, U, hU, hxU, hg, hMU⟩ := exists_chart_of_section ℓ hV hΦ hℓΦ hx
  have hgd : DifferentiableAt ℝ g ((sectionSubspace ℓ).orthogonalProjectionOnto x) :=
    (hg.differentiable (by norm_cast; omega)) _
  have hcone := tangentConeAt_eq_of_chart hx hU hxU hgd hMU
  let Λ : E →L[ℝ] (sectionSubspace ℓ)ᗮ := (sectionSubspace ℓ)ᗮ.orthogonalProjectionOnto -
    fderiv ℝ g ((sectionSubspace ℓ).orthogonalProjectionOnto x) ∘L
      (sectionSubspace ℓ).orthogonalProjectionOnto
  have hts : tangentSpace (Φ '' V) x = LinearMap.ker (Λ : E →ₗ[ℝ] (sectionSubspace ℓ)ᗮ) := by
    rw [tangentSpace, hcone]
    have hset : {v | (sectionSubspace ℓ)ᗮ.orthogonalProjectionOnto v =
        fderiv ℝ g ((sectionSubspace ℓ).orthogonalProjectionOnto x)
          ((sectionSubspace ℓ).orthogonalProjectionOnto v)} =
        ((LinearMap.ker (Λ : E →ₗ[ℝ] (sectionSubspace ℓ)ᗮ) : Submodule ℝ E) : Set E) := by
      ext v
      simp [Λ, sub_eq_zero]
    rw [hset, Submodule.span_eq]
  have hΛ : Function.Surjective Λ := fun q ↦ ⟨q, by
    simp [Λ, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal q.2]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (Λ : E →ₗ[ℝ] (sectionSubspace ℓ)ᗮ)
  rw [LinearMap.range_eq_top.mpr hΛ, finrank_top] at h1
  have h3 := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] F)
  rw [LinearMap.range_eq_top.mpr hℓ, finrank_top, ← orthogonal_sectionSubspace] at h3
  rw [hts]
  omega

end Section

/-! ### `C^k` cells in `EuclideanSpace` -/

variable {D : Real.OMinimalStructure}

/-- The open coordinate projection of a cell type, on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cellProjL {n : ℕ} (τ : CellType n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin τ.dim → ℝ) :=
  (projCoordsL τ.coordIdx).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

@[simp] theorem cellProjL_apply {n : ℕ} (τ : CellType n) (y : EuclideanSpace ℝ (Fin n)) :
    cellProjL τ y = τ.openProj y.ofLp := rfl

theorem cellProjL_surjective {n : ℕ} (τ : CellType n) : Function.Surjective (cellProjL τ) :=
  (LinearMap.funLeft_surjective_of_injective ℝ ℝ τ.coordIdx τ.coordIdx_injective).comp
    (EuclideanSpace.equiv (Fin n) ℝ).surjective

/-- A `C^k` cell, seen in `EuclideanSpace`, is the image of the open set `τ.openProj '' C` under a `C^k`
section of `cellProjL τ`. -/
theorem exists_section_of_isSmoothCell {n k : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) :
    IsOpen (τ.openProj '' C) ∧ ∃ Φ : (Fin τ.dim → ℝ) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ k Φ (τ.openProj '' C) ∧ (∀ w ∈ τ.openProj '' C, cellProjL τ (Φ w) = w) ∧
      Φ '' (τ.openProj '' C) = WithLp.toLp 2 '' C := by
  obtain ⟨hV, Ψ, -, hΨ, hin, hinv⟩ := hC.exists_param
  refine ⟨hV, fun w ↦ WithLp.toLp 2 (Ψ w), ?_, fun w hw ↦ (hin w hw).2, ?_⟩
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn hΨ
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Ψ w, (hin w hw).1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨τ.openProj z, ⟨z, hz, rfl⟩, by simp only [hinv z hz]⟩

/-- **A `C^k` cell is a `C^k` submanifold** of `EuclideanSpace ℝ (Fin n)`: near each point it is the graph
of a `C^k` map over the linear subspace `(ker (cellProjL τ))ᗮ` (the span of its band coordinates). -/
theorem isSubmanifold_of_isSmoothCell {n k : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : IsSubmanifold k (WithLp.toLp 2 '' C) := by
  obtain ⟨hV, Φ, hΦ, hℓΦ, himg⟩ := exists_section_of_isSmoothCell hC
  rw [← himg]
  exact isSubmanifold_image_of_section (cellProjL τ) hV hΦ hℓΦ

/-- **The tangent spaces of a `C^k` cell (`k ≥ 1`) of type `τ` have dimension `τ.dim`.** -/
theorem finrank_tangentSpace_of_isSmoothCell {n k : ℕ} (hk : 1 ≤ k) {τ : CellType n}
    {C : Set (Fin n → ℝ)} (hC : D.IsSmoothCell k τ C) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ WithLp.toLp 2 '' C) :
    Module.finrank ℝ (tangentSpace (WithLp.toLp 2 '' C) x) = τ.dim := by
  obtain ⟨hV, Φ, hΦ, hℓΦ, himg⟩ := exists_section_of_isSmoothCell hC
  rw [← himg] at hx ⊢
  rw [finrank_tangentSpace_image_of_section (cellProjL τ) (cellProjL_surjective τ) hV hk hΦ hℓΦ hx,
    Module.finrank_fin_fun]

theorem preimage_toLp_image_eq {n : ℕ} (C : Set (Fin n → ℝ)) :
    {x : Fin n → ℝ | WithLp.toLp 2 x ∈ WithLp.toLp 2 '' C} = C := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← WithLp.toLp_injective 2 hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The (o-minimal) dimension of a `C^k` cell (`k ≥ 1`) in `EuclideanSpace` is `τ.dim`. -/
theorem dimE_of_isSmoothCell {n k : ℕ} (hk : 1 ≤ k) {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : dimE (WithLp.toLp 2 '' C) = τ.dim := by
  rw [dimE, preimage_toLp_image_eq]
  exact dim_isSmoothCell hk hC

/-- A `C^k` cell function is `C^k` on the cell, in the sense of `IsCrOn`. -/
theorem isCrOn_of_isCellFunOn {n k : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : D.IsCellFunOn k τ C (fun z ↦ f (WithLp.toLp 2 z))) : IsCrOn k f (WithLp.toLp 2 '' C) := by
  obtain ⟨-, g, hg, hfg⟩ := hf
  intro x hx
  refine ⟨cellProjL τ ⁻¹' (τ.openProj '' C), hC.isOpen_openProj_image.preimage (cellProjL τ).continuous,
    ?_, g ∘ cellProjL τ, hg.comp (cellProjL τ).contDiff.contDiffOn fun y hy ↦ hy, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact hfg z hz

/-- `IsDefinableEuclidean` of the image of a definable set of `Fin n → ℝ`. -/
theorem isDefinableEuclidean_toLp_image {n : ℕ} {C : Set (Fin n → ℝ)} (hC : D.IsDefinable C) :
    D.IsDefinableEuclidean (WithLp.toLp 2 '' C) := by
  rw [isDefinableEuclidean_iff, preimage_toLp_image_eq]
  exact hC

/-- **`C¹` cell decomposition of `EuclideanSpace ℝ (Fin n)`** adapted to finitely many definable sets and
making finitely many definable functions `C¹`: a finite partition `(C i)` of `ℝ^n` into nonempty definable
`C¹` submanifolds (images of `C¹` cells), each contained in or disjoint from each `A ∈ 𝒜`, such that every
`f j` is `C¹` on every `C i` (`IsCrOn 1`), and each `C i` has some dimension `d i`, which is both its
o-minimal dimension and the dimension of all its tangent spaces. -/
theorem exists_cellDecomposition {n m : ℕ} (𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinableEuclidean A) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ j, D.IsDefinableEuclideanFun univ (f j)) :
    ∃ (N : ℕ) (C : Fin N → Set (EuclideanSpace ℝ (Fin n))) (d : Fin N → ℕ),
      (∀ i, IsSubmanifold 1 (C i) ∧ D.IsDefinableEuclidean (C i) ∧ (C i).Nonempty) ∧
      Pairwise (Function.onFun Disjoint C) ∧ ⋃ i, C i = univ ∧
      (∀ i, ∀ A ∈ 𝒜, C i ⊆ A ∨ Disjoint (C i) A) ∧ (∀ i j, IsCrOn 1 (f j) (C i)) ∧
      (∀ i, dimE (C i) = d i ∧ ∀ x ∈ C i, Module.finrank ℝ (tangentSpace (C i) x) = d i) := by
  classical
  let pre : Set (EuclideanSpace ℝ (Fin n)) → Set (Fin n → ℝ) := fun A ↦ {x | WithLp.toLp 2 x ∈ A}
  obtain ⟨𝒟, ⟨hcell, hdisj, hcov⟩, hadapt, -, hfun⟩ :=
    exists_cellPartition_smooth_fin (D := D) (k := 1) (by norm_num) (𝒜.image pre)
      (by simpa [pre] using fun A hA ↦ h𝒜 A hA) (fun _ : Fin m ↦ univ)
      (fun j x ↦ f j (WithLp.toLp 2 x)) (fun j ↦ by simpa using hf j)
  choose τ hτ using hcell
  let e := 𝒟.equivFin
  let cell : Fin 𝒟.card → Set (Fin n → ℝ) := fun i ↦ (e.symm i).1
  have hcellmem : ∀ i, cell i ∈ 𝒟 := fun i ↦ (e.symm i).2
  refine ⟨𝒟.card, fun i ↦ WithLp.toLp 2 '' cell i, fun i ↦ (τ _ (hcellmem i)).dim,
    fun i ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · exact (isSubmanifold_of_isSmoothCell (hτ _ (hcellmem i)))
  · exact isDefinableEuclidean_toLp_image (hτ _ (hcellmem i)).isDefinable
  · exact (hτ _ (hcellmem i)).nonempty.image _
  · intro i j hij
    have hne : cell i ≠ cell j := fun h ↦ hij (e.symm.injective (Subtype.ext h))
    exact (hdisj (hcellmem i) (hcellmem j) hne).image (WithLp.toLp_injective 2).injOn
      (subset_univ _) (subset_univ _)
  · refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ y.ofLp : y.ofLp ∈ ⋃ C ∈ 𝒟, C)
    refine mem_iUnion.mpr ⟨e ⟨C, hC⟩, y.ofLp, ?_, rfl⟩
    simpa [cell] using hyC
  · intro i A hA
    rcases hadapt (cell i) (hcellmem i) (pre A) (Finset.mem_image_of_mem pre hA) with h | h
    · exact Or.inl (by rintro _ ⟨z, hz, rfl⟩; exact h hz)
    · exact Or.inr (disjoint_left.mpr fun _ ⟨z, hz, hzy⟩ hyA ↦
        disjoint_left.mp h hz (show WithLp.toLp 2 z ∈ A from hzy ▸ hyA))
  · intro i j
    exact isCrOn_of_isCellFunOn (hτ _ (hcellmem i))
      (hfun _ (hcellmem i) _ (hτ _ (hcellmem i)) j (subset_univ _))
  · exact dimE_of_isSmoothCell le_rfl (hτ _ (hcellmem i))
  · exact fun x hx ↦ finrank_tangentSpace_of_isSmoothCell le_rfl (hτ _ (hcellmem i)) hx

end SVaiterLib.OMinimal
