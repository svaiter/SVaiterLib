import SVaiterLib.Conservative.Calculus

/-!
# The selection Jacobian of a continuous selection of `C¹` maps is conservative

Bolte, Pauwels, *A mathematical model for automatic differentiation in machine learning*, NeurIPS 2020,
selection functions (as cited by Bolte, Pauwels, Vaiter, arXiv:2206.00457v1, §3.3): for a continuous `F`
with `F(x) = F_{s(x)}(x)`, where `F_1, …, F_m` are `C¹`, the **selection Jacobian**
`J^s_F(x) = conv {F_i'(x) | i ∈ I(x)}`, `I(x) = {i | F(x) = F_i(x)}`, is a conservative mapping for `F`
(closed graph, locally bounded, nonempty values). The paper assumes the `F_i` and `s` semialgebraic;
**semialgebraicity is not needed** here: `s` is arbitrary, and the `F_i` are any finitely many `C¹` maps
between finite-dimensional real normed spaces.

## Main declarations

* `SVaiterLib.Conservative.activeSet F Fs x`: the active indices `I(x) = {i | F x = Fs i x}`.
* `SVaiterLib.Conservative.selectionJacobian F Fs x`: `conv {fderiv ℝ (Fs i) x | i ∈ I(x)}`.
* `SVaiterLib.Conservative.isConservativeMappingFor_selectionJacobian`,
  `SVaiterLib.Conservative.hasClosedGraph_selectionJacobian`,
  `SVaiterLib.Conservative.locallyBounded_selectionJacobian`,
  `SVaiterLib.Conservative.selectionJacobian_nonempty`: the selection Jacobian is conservative.
* Helpers: `SVaiterLib.Conservative.norm_sub_le_of_forall_eq_piece` (a continuous curve which coincides
  everywhere with one of finitely many `K`-Lipschitz pieces is `K`-Lipschitz),
  `SVaiterLib.Conservative.locallyLipschitz_of_selection`, `SVaiterLib.Conservative.weightsOn`,
  `SVaiterLib.Conservative.mem_convexHull_image_iff_weightsOn`,
  `SVaiterLib.Conservative.exists_bound_fderiv_closedBall`.

## Proof outline

* *Local bound*: on `closedBall x 1`, all the `‖F_i'‖` are bounded by a common `C`; the convex hull of the
  generators stays in the ball of radius `C`.
* *Local Lipschitz continuity*: along a segment of `closedBall x 1`, `F` coincides at every point with one of
  the `C`-Lipschitz pieces `F_i`; by continuous induction (only the pieces active at `t` can be active near
  `t`, the coincidence sets being closed), `F` is `C`-Lipschitz there.
* *Closed graph*: the graph is the finite union over `A ⊆ ι` of the projections of the closed sets
  `{(w, x, M) | A ⊆ I(x), M = Σ_i w_i F_i'(x)}`, `w` ranging over the compact set of probability weights
  supported on `A`; a projection along a compact factor is closed.
* *Chain rule*: along an absolutely continuous `γ`, `γ` and `F ∘ γ` are differentiable a.e. The points of
  `Z_i = {t | F(γ t) = F_i(γ t)}` isolated in `Z_i` form a countable set; at an accumulation point `t` of
  `Z_i`, the derivative of `F ∘ γ - F_i ∘ γ` vanishes, so `(F ∘ γ)'(t) = F_i'(γ t) γ'(t)` for every active
  `i`, hence `(F ∘ γ)'(t) = M γ'(t)` for every `M` in the convex hull.
-/

open MeasureTheory Set Filter Topology Metric

namespace SVaiterLib.Conservative

/-- A continuous curve `h : ℝ → W` which, at every point of `[a, b]`, coincides with one of finitely many
continuous pieces `g i`, each `K`-Lipschitz on `[a, b]`, satisfies `‖h b - h a‖ ≤ K (b - a)`. -/
theorem norm_sub_le_of_forall_eq_piece {W ι : Type*} [NormedAddCommGroup W] [Finite ι]
    {h : ℝ → W} {g : ι → ℝ → W} {a b K : ℝ} (hab : a ≤ b) (hh : Continuous h)
    (hg : ∀ i, Continuous (g i))
    (hgK : ∀ i, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖g i t - g i s‖ ≤ K * |t - s|)
    (hsel : ∀ t ∈ Icc a b, ∃ i, h t = g i t) : ‖h b - h a‖ ≤ K * (b - a) := by
  have step : ∀ x ∈ Icc a b, ∀ᶠ s in 𝓝 x, s ∈ Icc a b → ‖h s - h x‖ ≤ K * |s - x| := by
    intro x hx
    have hev : ∀ᶠ s in 𝓝 x, ∀ i, h x ≠ g i x → h s ≠ g i s := by
      rw [eventually_all]
      intro i
      by_cases hi : h x = g i x
      · exact Eventually.of_forall fun _ hne ↦ absurd hi hne
      · filter_upwards [(hh.sub (hg i)).continuousAt.eventually_ne (sub_ne_zero.2 hi)] with s hs _
        exact fun he ↦ hs (sub_eq_zero.2 he)
    filter_upwards [hev] with s hs hsI
    obtain ⟨j, hj⟩ := hsel s hsI
    have hjx : h x = g j x := by
      by_contra hne
      exact hs j hne hj
    rw [hj, hjx]
    exact hgK j x hx s hsI
  have hsub : Icc a b ⊆ {t | ‖h t - h a‖ ≤ K * (t - a)} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · exact (isClosed_le (by fun_prop) (by fun_prop)).inter isClosed_Icc
    · simp
    · rintro x ⟨hx, hxI⟩
      have hxI' : x ∈ Icc a b := Ico_subset_Icc_self hxI
      filter_upwards [nhdsWithin_le_nhds (step x hxI'), Ioo_mem_nhdsGT hxI.2] with s hs hsI
      have hsI' : s ∈ Icc a b := ⟨hxI.1.trans hsI.1.le, hsI.2.le⟩
      have h1 := hs hsI'
      rw [abs_of_pos (sub_pos.2 hsI.1)] at h1
      have hx' : ‖h x - h a‖ ≤ K * (x - a) := hx
      calc ‖h s - h a‖ = ‖(h s - h x) + (h x - h a)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖h s - h x‖ + ‖h x - h a‖ := norm_add_le _ _
        _ ≤ K * (s - x) + K * (x - a) := add_le_add h1 hx'
        _ = K * (s - a) := by ring
  exact hsub ⟨hab, le_rfl⟩

/-! ### Convex combinations with prescribed support -/

section Weights

variable {ι : Type*} [Fintype ι]

/-- Probability weights on `ι` supported on `A`. -/
def weightsOn (A : Set ι) : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i ∉ A, w i = 0}

/-- The weights supported on `A` form a compact set. -/
theorem isCompact_weightsOn (A : Set ι) : IsCompact (weightsOn A) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) ?_ ?_
  · simp only [weightsOn, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i ↦
      isClosed_le continuous_const (continuous_apply (A := fun _ : ι ↦ ℝ) i)).inter
      ((isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i)
        continuous_const))
  · rintro w ⟨h0, h1, -⟩
    refine ⟨fun i ↦ h0 i, fun i ↦ ?_⟩
    show w i ≤ 1
    rw [← h1]
    exact Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)

/-- The convex hull of the image of `A ⊆ ι` (finite) is the set of convex combinations with weights
supported on `A`. -/
theorem mem_convexHull_image_iff_weightsOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ι → E} {A : Set ι} {M : E} :
    M ∈ convexHull ℝ (z '' A) ↔ ∃ w ∈ weightsOn A, M = ∑ i, w i • z i := by
  classical
  constructor
  · intro hM
    refine convexHull_min (t := {M | ∃ w ∈ weightsOn A, M = ∑ i, w i • z i}) ?_ ?_ hM
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single i 1, ⟨fun j ↦ ?_, ?_, fun j hj ↦ ?_⟩, ?_⟩
      · by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      · simp
      · have : j ≠ i := fun hji ↦ hj (hji ▸ hi)
        simp [this]
      · simp [Pi.single_apply]
    · rintro _ ⟨w₁, ⟨h₁, h₁s, h₁A⟩, rfl⟩ _ ⟨w₂, ⟨h₂, h₂s, h₂A⟩, rfl⟩ a b ha hb hab
      refine ⟨a • w₁ + b • w₂, ⟨fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (h₁ i)) (mul_nonneg hb (h₂ i))
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h₁s, h₂s, hab]
      · simp [h₁A i hi, h₂A i hi]
      · simp [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  · rintro ⟨w, ⟨h0, h1, hA⟩, rfl⟩
    have hs : ∑ i ∈ Finset.univ.filter (· ∈ A), w i • z i = ∑ i, w i • z i :=
      Finset.sum_filter_of_ne fun i _ hne ↦ by
        by_contra hi
        exact hne (by simp [hA i hi])
    have hw : ∑ i ∈ Finset.univ.filter (· ∈ A), w i = ∑ i, w i :=
      Finset.sum_filter_of_ne fun i _ hne ↦ by
        by_contra hi
        exact hne (hA i hi)
    rw [← hs]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ h0 i) (hw.trans h1) fun i hi ↦ ?_
    exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

end Weights

/-! ### Active set and selection Jacobian -/

section Defs

variable {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The active index set `I(x) = {i | F x = Fs i x}` of a selection `F` of the maps `Fs i`. -/
def activeSet (F : V → W) (Fs : ι → V → W) (x : V) : Set ι := {i | F x = Fs i x}

/-- The **selection Jacobian** `J^s_F(x) = conv {F_i'(x) | i ∈ I(x)}` (Bolte–Pauwels, NeurIPS 2020), with
`F_i'(x) = fderiv ℝ (Fs i) x`. -/
noncomputable def selectionJacobian (F : V → W) (Fs : ι → V → W) (x : V) : Set (V →L[ℝ] W) :=
  convexHull ℝ ((fun i ↦ fderiv ℝ (Fs i) x) '' activeSet F Fs x)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem mem_activeSet {F : V → W} {Fs : ι → V → W} {x : V} {i : ι} :
    i ∈ activeSet F Fs x ↔ F x = Fs i x := Iff.rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- If `F = F_{s(·)}`, then `s(x) ∈ I(x)`. -/
theorem mem_activeSet_of_eq {F : V → W} {Fs : ι → V → W} {s : V → ι} (hs : ∀ x, F x = Fs (s x) x)
    (x : V) : s x ∈ activeSet F Fs x := hs x

/-- If `F = F_{s(·)}`, the selection Jacobian has nonempty values. -/
theorem selectionJacobian_nonempty {F : V → W} {Fs : ι → V → W} {s : V → ι}
    (hs : ∀ x, F x = Fs (s x) x) (x : V) : (selectionJacobian F Fs x).Nonempty :=
  ((Set.image_nonempty).2 ⟨s x, mem_activeSet_of_eq hs x⟩).mono (subset_convexHull ℝ _)

end Defs

/-! ### The selection Jacobian is conservative -/

section Conservative

variable {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- A common bound for the derivatives of finitely many `C¹` maps on `closedBall x 1`. -/
theorem exists_bound_fderiv_closedBall {Fs : ι → V → W} (hFs : ∀ i, ContDiff ℝ 1 (Fs i)) (x : V) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ y ∈ closedBall x 1, ‖fderiv ℝ (Fs i) y‖ ≤ C := by
  have : ∀ i, ∃ C, ∀ y ∈ closedBall x 1, ‖fderiv ℝ (Fs i) y‖ ≤ C := fun i ↦
    (isCompact_closedBall x 1).exists_bound_of_continuousOn
      ((hFs i).continuous_fderiv one_ne_zero).continuousOn
  choose C hC using this
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun i y hy ↦ ?_⟩
  exact (hC i y hy).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)))

/-- A continuous selection of finitely many `C¹` maps is locally Lipschitz. -/
theorem locallyLipschitz_of_selection {F : V → W} {Fs : ι → V → W} {s : V → ι}
    (hF : Continuous F) (hFs : ∀ i, ContDiff ℝ 1 (Fs i)) (hs : ∀ x, F x = Fs (s x) x) :
    LocallyLipschitz F := by
  intro x₀
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_closedBall hFs x₀
  refine ⟨C.toNNReal, closedBall x₀ 1, closedBall_mem_nhds x₀ one_pos,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [Real.coe_toNNReal _ hC0, dist_eq_norm, dist_eq_norm]
  have hconv := convex_closedBall x₀ 1
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ closedBall x₀ 1 := fun t ht ↦
    hconv.add_smul_sub_mem hz hy ht
  have key := norm_sub_le_of_forall_eq_piece (h := fun t ↦ F (z + t • (y - z)))
    (g := fun i t ↦ Fs i (z + t • (y - z))) (K := C * ‖y - z‖) zero_le_one
    (by fun_prop) (fun i ↦ (hFs i).continuous.comp (by fun_prop))
    (fun i a ha b hb ↦ by
      have := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ ↦ ((hFs i).differentiable one_ne_zero) p) (hC i) (hmem a ha) (hmem b hb)
      calc ‖Fs i (z + b • (y - z)) - Fs i (z + a • (y - z))‖
          ≤ C * ‖z + b • (y - z) - (z + a • (y - z))‖ := this
        _ = C * ‖y - z‖ * |b - a| := by
          rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]; ring)
    (fun t _ ↦ ⟨s (z + t • (y - z)), hs _⟩)
  simpa using key

omit [FiniteDimensional ℝ V] in
/-- The selection Jacobian of a continuous selection of `C¹` maps has closed graph. -/
theorem hasClosedGraph_selectionJacobian {F : V → W} {Fs : ι → V → W}
    (hF : Continuous F) (hFs : ∀ i, ContDiff ℝ 1 (Fs i)) : HasClosedGraph (selectionJacobian F Fs) := by
  have hD : ∀ i, Continuous (fun x ↦ fderiv ℝ (Fs i) x) := fun i ↦
    (hFs i).continuous_fderiv one_ne_zero
  have hgraph : {p : V × (V →L[ℝ] W) | p.2 ∈ selectionJacobian F Fs p.1} =
      ⋃ A : Set ι, Prod.snd '' {q : weightsOn A × (V × (V →L[ℝ] W)) |
        (∀ i ∈ A, F q.2.1 = Fs i q.2.1) ∧
          q.2.2 = ∑ i, (q.1 : ι → ℝ) i • fderiv ℝ (Fs i) q.2.1} := by
    ext ⟨x, M⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · intro hM
      obtain ⟨w, hw, hMw⟩ := mem_convexHull_image_iff_weightsOn.1 hM
      exact ⟨activeSet F Fs x, ⟨⟨w, hw⟩, (x, M)⟩, ⟨fun i hi ↦ hi, hMw⟩, rfl⟩
    · rintro ⟨A, ⟨⟨w, hw⟩, ⟨x', M'⟩⟩, ⟨hA, hp⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact convexHull_mono (image_mono (s := A) (t := activeSet F Fs x') fun i hi ↦ hA i hi)
        (mem_convexHull_image_iff_weightsOn.2 ⟨w, hw, hp⟩)
  unfold HasClosedGraph
  rw [hgraph]
  refine isClosed_iUnion_of_finite fun A ↦ ?_
  have : CompactSpace (weightsOn A) := isCompact_iff_compactSpace.1 (isCompact_weightsOn A)
  refine isClosedMap_snd_of_compactSpace _ ?_
  rw [ofPred_and]
  refine IsClosed.inter ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hF.comp (by fun_prop)) ((hFs i).continuous.comp (by fun_prop))
  · exact isClosed_eq (by fun_prop) (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        ((hD i).comp (by fun_prop)))

/-- The selection Jacobian of finitely many `C¹` maps is locally bounded. -/
theorem locallyBounded_selectionJacobian {F : V → W} {Fs : ι → V → W}
    (hFs : ∀ i, ContDiff ℝ 1 (Fs i)) : LocallyBounded (selectionJacobian F Fs) := by
  intro x
  obtain ⟨C, -, hC⟩ := exists_bound_fderiv_closedBall hFs x
  refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    (isBounded_closedBall (x := (0 : V →L[ℝ] W)) (r := C)).subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy
  exact convexHull_min (by rintro _ ⟨i, -, rfl⟩; simpa using hC i y hy) (convex_closedBall 0 C)

/-- **The selection Jacobian of a continuous selection of finitely many `C¹` maps is a conservative
mapping** (Bolte–Pauwels, NeurIPS 2020, without semialgebraicity): for `F : V → W` continuous
(finite-dimensional spaces), `C¹` maps `F_i` (`i` in a finite type) and an arbitrary selection `s` with
`F(x) = F_{s(x)}(x)`, the map `x ↦ conv {F_i'(x) | F(x) = F_i(x)}` is a conservative mapping for `F`.
With `hasClosedGraph_selectionJacobian`, `locallyBounded_selectionJacobian` and
`selectionJacobian_nonempty`, it is a conservative Jacobian. -/
theorem isConservativeMappingFor_selectionJacobian [FiniteDimensional ℝ W] {F : V → W} {Fs : ι → V → W}
    {s : V → ι} (hF : Continuous F) (hFs : ∀ i, ContDiff ℝ 1 (Fs i)) (hs : ∀ x, F x = Fs (s x) x) :
    IsConservativeMappingFor (selectionJacobian F Fs) F where
  locallyLipschitz := locallyLipschitz_of_selection hF hFs hs
  chainRule γ hγ := by
    have hFγ : AbsolutelyContinuousOnInterval (F ∘ γ) 0 1 :=
      LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux
        (locallyLipschitz_of_selection hF hFs hs) hγ
    have hiso : ∀ i, ∀ᵐ t, t ∉ {t ∈ {t | F (γ t) = Fs i (γ t)} |
        𝓝[{t | F (γ t) = Fs i (γ t)} \ {t}] t = ⊥} := fun i ↦
      measure_eq_zero_iff_ae_notMem.1 (countable_ofPred_isolated_within.measure_zero _)
    filter_upwards [hFγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc, ae_all_iff.2 hiso]
      with t hFd hd hiso hmem
    rw [uIcc_of_le zero_le_one] at hFd hd
    have hd := hd hmem
    have hFd := hFd hmem
    have key : ∀ i ∈ activeSet F Fs (γ t),
        deriv (F ∘ γ) t = fderiv ℝ (Fs i) (γ t) (deriv γ t) := by
      intro i hi
      set Z := {t | F (γ t) = Fs i (γ t)}
      have hacc : AccPt t (𝓟 Z) :=
        accPt_principal_iff_nhdsWithin.2 (neBot_iff.2 fun h ↦ hiso i ⟨hi, h⟩)
      have hg : HasDerivAt (fun u ↦ F (γ u) - Fs i (γ u))
          (deriv (F ∘ γ) t - fderiv ℝ (Fs i) (γ t) (deriv γ t)) t :=
        hFd.hasDerivAt.sub ((((hFs i).differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt
          t hd.hasDerivAt)
      have hg0 : HasDerivWithinAt (fun u ↦ F (γ u) - Fs i (γ u)) 0 Z t :=
        (hasDerivWithinAt_const t Z (0 : W)).congr (fun u hu ↦ sub_eq_zero.2 hu)
          (sub_eq_zero.2 hi)
      exact sub_eq_zero.1 (hacc.uniqueDiffWithinAt.eq_deriv _ hg.hasDerivWithinAt hg0)
    refine ⟨hFd, fun M hM ↦ ?_⟩
    have hconv : Convex ℝ {N : V →L[ℝ] W | N (deriv γ t) = deriv (F ∘ γ) t} := by
      intro N₁ h₁ N₂ h₂ a b _ _ hab
      simp only [mem_ofPred_eq] at h₁ h₂ ⊢
      simp [h₁, h₂, ← add_smul, hab]
    exact (convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact (key i hi).symm) hconv hM).symm

end Conservative

end SVaiterLib.Conservative
