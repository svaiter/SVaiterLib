import Mathlib
import SVaiterLib.OMinimal.BadSetLemma

/-!
# The Whitney (a) bad-set lemma for graphs

For a definable `f : ℝⁿ → ℝ` which is `C¹` on definable `C¹` submanifolds `X`, `Y ≠ ∅`, the set of points
`y ∈ Y` where the graphs of `f|X` and `f|Y` are not Whitney-(a) regular at `(y, f y)` is definable of
dimension `< dim Y` (`whitneyBadSetLemmaGraph`: `WhitneyBadSetLemmaGraph S` holds for every o-minimal `S`).

## Proof

Transport along the linear isometry `prodEquiv n : WithLp 2 (ℝⁿ × ℝ) ≃ ℝ^{n+1}`: the images of the graphs
are definable `C¹` submanifolds of `ℝ^{n+1}` (`isSubmanifold_image_graphOn`: locally they are images of
sections of a linear map), Whitney (a) is invariant under linear isometries (`whitneyAt_image_iff`), and
the bad set of the graphs projects onto the bad set of the statement; then apply `dimE_whitneyBad_lt`.
-/

open Set Filter Topology Metric
open Real.OMinimalStructure
open SVaiterLib.Conservative hiding graphOn

namespace SVaiterLib.OMinimal

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Submanifolds, tangent spaces and Whitney (a) under linear isometries -/

section General

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] in
/-- Being a submanifold is a local property. -/
theorem isSubmanifold_of_local {r : ℕ} {A : Set E}
    (h : ∀ p ∈ A, ∃ O : Set E, IsOpen O ∧ p ∈ O ∧ ∃ N : Set E, IsSubmanifold r N ∧ A ∩ O = N ∩ O) :
    IsSubmanifold r A := by
  intro p hp
  obtain ⟨O, hO, hpO, N, hN, hAN⟩ := h p hp
  have hpN : p ∈ N := by
    have : p ∈ A ∩ O := ⟨hp, hpO⟩
    rw [hAN] at this
    exact this.1
  obtain ⟨T, hT, g, U, hU, hpU, hg, hNU⟩ := hN p hpN
  refine ⟨T, hT, g, U ∩ O, hU.inter hO, ⟨hpU, hpO⟩, hg, ?_⟩
  ext y
  constructor
  · rintro ⟨hyA, hyU, hyO⟩
    have h1 : y ∈ A ∩ O := ⟨hyA, hyO⟩
    rw [hAN] at h1
    have h2 : y ∈ N ∩ U := ⟨h1.1, hyU⟩
    rw [hNU] at h2
    exact ⟨⟨hyU, hyO⟩, h2.2⟩
  · rintro ⟨⟨hyU, hyO⟩, hy⟩
    have h2 : y ∈ N ∩ U := by rw [hNU]; exact ⟨hyU, hy⟩
    have h1 : y ∈ N ∩ O := ⟨h2.1, hyO⟩
    rw [← hAN] at h1
    exact ⟨h1.1, hyU, hyO⟩

omit [FiniteDimensional ℝ E] in
/-- The image of the graph of a `C¹` function on a `C¹` submanifold under a linear isometry
`WithLp 2 (E × ℝ) ≃ E'` is a `C¹` submanifold: locally it is the image of a section of a linear map. -/
theorem isSubmanifold_image_graphOn (e : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] E') {M : Set E} {f : E → ℝ}
    (hM : IsSubmanifold 1 M) (hf : IsCrOn 1 f M) :
    IsSubmanifold 1 (e '' Conservative.graphOn f M) := by
  refine isSubmanifold_of_local fun p hp ↦ ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp
  obtain ⟨T, hT, g, U, hU, hxU, hg, hMU⟩ := hM x hx
  obtain ⟨U', hU', hxU', F, hF, hfF⟩ := hf x hx
  set ψ : T → E := fun t ↦ (t : E) + (g t : E) with hψdef
  have hψ : ContDiff ℝ 1 ψ := T.subtypeL.contDiff.add (Tᗮ.subtypeL.contDiff.comp hg)
  have hPψ : ∀ t, T.orthogonalProjectionOnto (ψ t) = t := fun t ↦ by
    simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g _).2, add_zero]
  have hQψ : ∀ t, Tᗮ.orthogonalProjectionOnto (ψ t) = g t := fun t ↦ by
    simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero t.2, zero_add]
  have hψM : ∀ t, ψ t ∈ U → ψ t ∈ M := fun t ht ↦ by
    have : ψ t ∈ M ∩ U := by rw [hMU]; exact ⟨ht, by rw [hPψ, hQψ]⟩
    exact this.1
  set V' : Set T := ψ ⁻¹' (U ∩ U') with hV'def
  have hV' : IsOpen V' := (hU.inter hU').preimage hψ.continuous
  set Φ : T → E' := fun t ↦ e (WithLp.toLp 2 (ψ t, F (ψ t))) with hΦdef
  have hΦ : ContDiffOn ℝ (1 : ℕ) Φ V' := by
    have h1 : ContDiffOn ℝ (1 : ℕ) (fun t ↦ (ψ t, F (ψ t))) V' :=
      hψ.contDiffOn.prodMk (hF.comp hψ.contDiffOn fun t ht ↦ ht.2)
    exact e.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp_contDiffOn h1)
  let ℓ : E' →L[ℝ] T := T.orthogonalProjectionOnto ∘L (WithLp.fstL 2 ℝ E ℝ) ∘L
    (e.symm.toContinuousLinearEquiv : E' →L[ℝ] WithLp 2 (E × ℝ))
  have hℓΦ : ∀ t ∈ V', ℓ (Φ t) = t := fun t _ ↦ by simp [ℓ, Φ, hPψ]
  have hN := isSubmanifold_image_of_section ℓ hV' hΦ hℓΦ
  refine ⟨{q | (WithLp.ofLp (e.symm q)).1 ∈ U ∩ U'}, (hU.inter hU').preimage
    (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 E ℝ).comp e.symm.continuous)),
    by simpa using ⟨hxU, hxU'⟩, Φ '' V', hN, ?_⟩
  ext q
  constructor
  · rintro ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hq⟩
    simp only [mem_ofPred_eq, LinearIsometryEquiv.symm_apply_apply, mem_inter_iff] at hq
    have hyMU : y ∈ M ∩ U := ⟨hy, hq.1⟩
    rw [hMU] at hyMU
    have hyψ : ψ (T.orthogonalProjectionOnto y) = y := by
      have := T.starProjection_add_starProjection_orthogonal y
      rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hyMU.2] at this
      exact this
    refine ⟨⟨T.orthogonalProjectionOnto y, by simp [V', hyψ, hq.1, hq.2], ?_⟩, by simpa using hq⟩
    simp only [Φ, hyψ, hfF ⟨hy, hq.2⟩]
  · rintro ⟨⟨t, ht, rfl⟩, hq⟩
    have hmem : ψ t ∈ M := hψM t ht.1
    exact ⟨⟨_, ⟨ψ t, hmem, rfl⟩, by simp [Φ, hfF ⟨hmem, ht.2⟩]⟩, hq⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Tangent spaces are transported by linear isometries. -/
theorem tangentSpace_image (e : E ≃ₗᵢ[ℝ] E') (A : Set E) (x : E) :
    tangentSpace (e '' A) (e x) = (tangentSpace A x).map (e.toLinearEquiv : E →ₗ[ℝ] E') := by
  have h1 : MapsTo e (tangentConeAt ℝ A x) (tangentConeAt ℝ (e '' A) (e x)) :=
    (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x)).hasFDerivWithinAt.mapsTo_tangent_cone
  have h2 : MapsTo e.symm (tangentConeAt ℝ (e '' A) (e x)) (tangentConeAt ℝ A x) := by
    have := (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      (x := e x)).hasFDerivWithinAt.mapsTo_tangent_cone (s := e '' A)
    have hA : (e.symm.toContinuousLinearEquiv.toContinuousLinearMap : E' → E) '' (e '' A) = A := by
      ext z; simp
    intro v hv
    have h := this hv
    rw [hA] at h
    simpa using h
  have hcone : tangentConeAt ℝ (e '' A) (e x) = e '' tangentConeAt ℝ A x := by
    refine Subset.antisymm (fun v hv ↦ ⟨e.symm v, h2 hv, by simp⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h1 hv
  rw [tangentSpace, tangentSpace, hcone, ← Submodule.span_image]
  rfl

/-- Whitney (a) is invariant under linear isometries. -/
theorem whitneyAt_image_iff (e : E ≃ₗᵢ[ℝ] E') {A B : Set E} {y : E} :
    WhitneyAt (e '' A) (e '' B) (e y) ↔ WhitneyAt A B y := by
  rw [whitneyAt_iff, whitneyAt_iff]
  have hP : ∀ u v, (tangentSpace (e '' A) (e u)).starProjection (e v) =
      e ((tangentSpace A u).starProjection v) := fun u v ↦ by
    rw [tangentSpace_image, Submodule.starProjection_map_apply, e.symm_apply_apply]
  constructor
  · intro h v hv η hη
    obtain ⟨ε, hε, hu⟩ := h (e v) (by rw [tangentSpace_image]; exact Submodule.mem_map_of_mem hv) η hη
    refine ⟨ε, hε, fun u hu' hd ↦ ?_⟩
    have := hu (e u) (mem_image_of_mem _ hu') (by rw [← map_sub, e.norm_map]; exact hd)
    rwa [hP, ← map_sub, e.norm_map] at this
  · intro h v hv η hη
    rw [tangentSpace_image] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    obtain ⟨ε, hε, hu⟩ := h v' hv' η hη
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨u, hu', rfl⟩ hd
    rw [← map_sub, e.norm_map] at hd
    have := hu u hu' hd
    simpa [hP, ← map_sub, e.norm_map] using this

end General

/-! ### The isometry `WithLp 2 (ℝⁿ × ℝ) ≃ ℝ^{n+1}` -/

/-- The linear isometry `WithLp 2 (ℝⁿ × ℝ) ≃ ℝ^{n+1}`, `(x, s) ↦ (x₀, …, x_{n-1}, s)`. -/
noncomputable def prodEquiv (n : ℕ) : WithLp 2 ((𝔼 n) × ℝ) ≃ₗᵢ[ℝ] 𝔼 (n + 1) where
  toFun z := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2)
  invFun q := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init q.ofLp), q.ofLp (Fin.last n))
  map_add' z z' := by
    ext b
    induction b using Fin.lastCases with
    | last => simp
    | cast i => simp
  map_smul' c z := by
    ext b
    induction b using Fin.lastCases with
    | last => simp
    | cast i => simp
  left_inv z := by simp; rfl
  right_inv q := by
    ext b
    simp [Fin.snoc_init_self]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp

@[simp] theorem prodEquiv_ofLp {n : ℕ} (z : WithLp 2 ((𝔼 n) × ℝ)) :
    (prodEquiv n z).ofLp = Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2 := rfl

theorem mem_image_graphOn_iff {n : ℕ} {f : (𝔼 n) → ℝ} {M : Set (𝔼 n)} (q : 𝔼 (n + 1)) :
    q ∈ prodEquiv n '' Conservative.graphOn f M ↔
      WithLp.toLp 2 (Fin.init q.ofLp) ∈ M ∧ q.ofLp (Fin.last n) = f (WithLp.toLp 2 (Fin.init q.ofLp)) := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · rintro ⟨hM, hq⟩
    refine ⟨_, ⟨_, hM, rfl⟩, ?_⟩
    ext b
    induction b using Fin.lastCases with
    | last => simp [hq]
    | cast i => simp [Fin.init]

/-! ### Definability -/

section Def

variable {S : Real.OMinimalStructure} {n : ℕ}

theorem isDefinableEuclidean_image_graphOn {f : (𝔼 n) → ℝ} (hf : IsDefinableFunIn S f)
    {M : Set (𝔼 n)} (hM : S.IsDefinableEuclidean M) :
    S.IsDefinableEuclidean (prodEquiv n '' Conservative.graphOn f M) := by
  have hM' : IsDefinableIn S M := hM
  have hinit : DefMap S (fun q : Fin (n + 1) → ℝ ↦ Fin.init q) := fun i ↦ DefFun.proj i.castSucc
  have h : DefSet S {q : Fin (n + 1) → ℝ | WithLp.toLp 2 (Fin.init q) ∈ M ∧
      q (Fin.last n) = f (WithLp.toLp 2 (Fin.init q))} :=
    defSet_and (hM'.defSet hinit) (DefSet.eq_fun (DefFun.proj _) (hf.defFun hinit))
  refine (defSet_iff_isDefinable.mp h).of_eq ?_
  ext q
  exact (mem_image_graphOn_iff (WithLp.toLp 2 q)).symm

theorem defMap_prodEquiv_graph {f : (𝔼 n) → ℝ} (hf : IsDefinableFunIn S f) :
    DefMap S (fun x : Fin n → ℝ ↦
      (prodEquiv n (WithLp.toLp 2 (WithLp.toLp 2 x, f (WithLp.toLp 2 x)))).ofLp) :=
  fun b ↦ ((defMap_snoc (S := S) DefMap.id (hf.defFun DefMap.id)) b).congr fun x ↦ by simp

end Def

/-! ### The bad-set lemma for graphs -/

theorem graphWhitneyBad_eq {n : ℕ} (f : (𝔼 n) → ℝ) (X Y : Set (𝔼 n)) :
    graphWhitneyBad f X Y = {y | y ∈ Y ∧ prodEquiv n (WithLp.toLp 2 (y, f y)) ∈
      whitneyBad (prodEquiv n '' Conservative.graphOn f X) (prodEquiv n '' Conservative.graphOn f Y)} := by
  ext y
  simp only [graphWhitneyBad, whitneyBad, mem_ofPred_eq, whitneyAt_image_iff]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, h⟩
  · rintro ⟨hy, -, h⟩
    exact ⟨hy, h⟩

/-- **Whitney (a) bad-set lemma for graphs**, for every o-minimal structure: for a definable `f : ℝⁿ → ℝ`
which is `C¹` on definable `C¹` submanifolds `X`, `Y ≠ ∅` of `ℝⁿ`, the set of `y ∈ Y` where the graphs of
`f|X`, `f|Y` are not Whitney-(a) regular at `(y, f y)` is definable of dimension `< dim Y`. (Neither the
continuity of `f` nor the frontier condition is needed.) -/
theorem whitneyBadSetLemmaGraph (S : Real.OMinimalStructure) : WhitneyBadSetLemmaGraph S := by
  intro n f X Y hf _ hXd hYd hX hY hfX hfY _ hYne
  have hf' : IsDefinableFunIn S f := isDefinableFunIn_iff_isDefinableEuclideanFun.mpr hf
  set e := prodEquiv n
  set X' := e '' Conservative.graphOn f X
  set Y' := e '' Conservative.graphOn f Y
  have hX'd := isDefinableEuclidean_image_graphOn hf' hXd
  have hY'd := isDefinableEuclidean_image_graphOn hf' hYd
  have hX' := isSubmanifold_image_graphOn e hX hfX
  have hY' := isSubmanifold_image_graphOn e hY hfY
  have hB'd := isDefinableEuclidean_whitneyBad hX'd hY'd hX' hY'
  have hY'ne : Y'.Nonempty := (hYne.image _).image _
  have hH := defMap_prodEquiv_graph hf'
  refine ⟨?_, ?_⟩
  · -- definability
    rw [graphWhitneyBad_eq]
    have hYd' : IsDefinableIn S Y := hYd
    have hB'd' : IsDefinableIn S (whitneyBad X' Y') := hB'd
    exact defSet_iff_isDefinable.mp ((defSet_and (hYd'.defSet DefMap.id) (hB'd'.defSet hH)).of_eq
      (by ext x; exact Iff.rfl))
  · -- dimension
    set π : (𝔼 (n + 1)) → 𝔼 n := fun q ↦ WithLp.toLp 2 (Fin.init q.ofLp)
    have hsub : graphWhitneyBad f X Y ⊆ π '' whitneyBad X' Y' := by
      rw [graphWhitneyBad_eq]
      rintro y ⟨-, hy⟩
      exact ⟨_, hy, by simp [π]⟩
    have hπ : S.IsDefinableEuclideanMap (whitneyBad X' Y') π :=
      ⟨hB'd, fun i ↦ ((IsDefinableFun.proj (IsDefinable.univ S _) i.castSucc).mono hB'd
        (subset_univ _)).congr fun x _ ↦ by simp [π, Fin.init]⟩
    have hY'eq : Y' = (fun y ↦ e (WithLp.toLp 2 (y, f y))) '' Y := by
      simp only [Y', Conservative.graphOn, image_image]
    have hHY : S.IsDefinableEuclideanMap Y (fun y ↦ e (WithLp.toLp 2 (y, f y))) :=
      ⟨hYd, fun i ↦ (isDefinableFun_univ_iff_defFun.mpr (hH i)).mono hYd (subset_univ _)⟩
    calc dimE (graphWhitneyBad f X Y) ≤ dimE (π '' whitneyBad X' Y') := dimE_mono hsub
      _ ≤ dimE (whitneyBad X' Y') := dimE_image_le hπ
      _ < dimE Y' := dimE_whitneyBad_lt hX'd hY'd hX' hY' hY'ne
      _ ≤ dimE Y := by rw [hY'eq]; exact dimE_image_le hHY

end SVaiterLib.OMinimal
