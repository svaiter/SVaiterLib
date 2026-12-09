import SVaiterLib.Conservative.Calculus
import SVaiterLib.PaperLib.Analysis.ODE.DifferentialInclusion

/-!
# Conservative fields and differential inclusions

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4: the dynamical ingredients of the proof of
Theorem 10 (t:sgd, §6), stated with the ported differential inclusion library
(`SVaiterLib/PaperLib/Analysis/ODE/DifferentialInclusion.lean`, namespace `ODE`).

## Main results

* `isConservativeFieldFor_convexHull`: the convex hull of a conservative field for `f` is a
  conservative field for `f` (closed graph through Carathéodory's theorem,
  `convexHull_eq_image_aux`).
* `IsConservativeFieldFor.odeIsConservativeField`: the primary definition implies
  `ODE.IsConservativeField` (chain rule along integral curves on `[0, T]` with bounded velocity).
* `IsConservativeFieldFor.isMarchaudMap_convexHull`,
  `IsConservativeFieldFor.isMarchaudMap_of_convex`: Marchaud property.
* `IsConservativeFieldFor.isDiffInclusionLyapunovOn`: `f` is a Lyapunov function for
  `ẋ ∈ - conv D(x)` with respect to `{x | 0 ∈ conv D(x)}`.
* `isConservativeFieldFor_mean`, `isMarchaudMap_mean`, `isDiffInclusionLyapunovOn_mean`: Corollary 5
  (c:sumRule) for the mini-batch field `D_J w = (1/n) conv (∑ᵢ D_i w)` of Theorem 10, its Marchaud
  property and the Lyapunov property of `J = (1/n) ∑ᵢ f_i`.

## Implementation notes

Strict decrease along a solution from a non-critical point does not need the persistence of
non-criticality: if `f (γ T) = f (γ 0)`, the energy identity `f (γ T) = f (γ 0) - ∫₀ᵀ ‖γ'‖²` forces
`γ' = 0` a.e. on `[0, T]`, so `γ` is constant and `0 = -γ'(t) ∈ conv D(γ 0)` for some `t`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace SVaiterLib.Conservative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Convex hulls of conservative fields -/

section ConvexHull

/-- The weights `{w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}` of convex combinations of `k` points. -/
def weightsAux (k : ℕ) : Set (Fin k → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- The set of weights of convex combinations is closed. -/
theorem isClosed_weightsAux (k : ℕ) : IsClosed (weightsAux k) := by
  have : weightsAux k = (⋂ i, {w : Fin k → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
    ext w; simp [weightsAux]
  rw [this]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

/-- The set of weights of convex combinations is bounded. -/
theorem isBounded_weightsAux (k : ℕ) : Bornology.IsBounded (weightsAux k) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin k → ℝ)) (r := 1)).subset fun w hw ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hw.1 i), ← hw.2]
  exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)

/-- A property of all values of `g` and `c` holds for all values of `Function.extend e g c`. -/
theorem extend_mem_aux {ι κ β : Type*} {e : ι → κ} (he : Function.Injective e) (g : ι → β)
    (c : κ → β) (P : β → Prop) (hg : ∀ i, P (g i)) (hc : ∀ j, P (c j)) (j : κ) :
    P (Function.extend e g c j) := by
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [he.extend_apply]; exact hg i
  · rw [Function.extend_apply' _ _ _ hj]; exact hc j

/-- **Carathéodory's theorem**, in parametrized form: in a finite-dimensional space of dimension
`d`, the convex hull of `s` is the set of convex combinations of `d + 1` points of `s`. -/
theorem convexHull_eq_image_aux [FiniteDimensional ℝ E] (s : Set E) :
    convexHull ℝ s =
      (fun p : (Fin (Module.finrank ℝ E + 1) → ℝ) × (Fin (Module.finrank ℝ E + 1) → E) ↦
        ∑ i, p.1 i • p.2 i) '' (weightsAux _ ×ˢ univ.pi fun _ ↦ s) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ι, _, z, w, hzs, hz, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
      hz.card_le_finrank_succ.trans (by gcongr; exact Submodule.finrank_le _)
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · simp at hw1
    let e : ι ↪ Fin (Module.finrank ℝ E + 1) :=
      (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    refine ⟨(Function.extend e w 0, Function.extend e z fun _ ↦ z i₀), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact extend_mem_aux e.injective w 0 (0 ≤ ·) (fun i ↦ (hw i).le) fun _ ↦ le_rfl
    · rw [← hw1]
      exact Finset.sum_extend_zero_of_injective w e.injective fun _ ↦ Finset.mem_univ _
    · exact fun j _ ↦ extend_mem_aux e.injective z _ (· ∈ s) (fun i ↦ hzs ⟨i, rfl⟩)
        (fun _ ↦ hzs ⟨i₀, rfl⟩) j
    · simp only
      have : ∀ j, Function.extend e w 0 j • Function.extend e z (fun _ ↦ z i₀) j =
          Function.extend e (fun i ↦ w i • z i) 0 j := by
        intro j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          simp only [e.injective.extend_apply]
        · simp only [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]
      simp_rw [this]
      exact Finset.sum_extend_zero_of_injective _ e.injective fun _ ↦ Finset.mem_univ _
  · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ hw0 i) hw1
      fun i _ ↦ subset_convexHull ℝ s (hz i trivial)

/-- The convex hull of a conservative field for `f` is a conservative field for `f`. -/
theorem isConservativeFieldFor_convexHull [FiniteDimensional ℝ E] {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) :
    IsConservativeFieldFor (fun x ↦ convexHull ℝ (D x)) f := by
  set k := Module.finrank ℝ E + 1
  set φ : E × ((Fin k → ℝ) × (Fin k → E)) → E := fun p ↦ ∑ i, p.2.1 i • p.2.2 i
  have hφ : Continuous φ := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).smul
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hrepr : ∀ x, convexHull ℝ (D x) =
      (fun a ↦ φ (x, a)) '' (weightsAux k ×ˢ univ.pi fun _ ↦ D x) :=
    fun x ↦ convexHull_eq_image_aux (D x)
  have hAlb : LocallyBounded fun x ↦ weightsAux k ×ˢ univ.pi fun _ : Fin k ↦ D x :=
    (locallyBounded_const_aux (isBounded_weightsAux k)).prod_aux
      (LocallyBounded.pi_aux fun _ ↦ hD.locallyBounded)
  have hAcg : HasClosedGraph fun x ↦ weightsAux k ×ˢ univ.pi fun _ : Fin k ↦ D x :=
    (hasClosedGraph_const_aux (isClosed_weightsAux k)).prod_aux
      (HasClosedGraph.pi_aux fun _ ↦ hD.hasClosedGraph)
  have hrepr' := funext hrepr
  refine ⟨?_, ?_, fun x ↦ (hD.nonempty x).convexHull, fun x ↦ ?_, hD.locallyLipschitz,
    fun γ hγ ↦ ?_⟩
  · rw [hrepr']; exact locallyBounded_image_aux hAlb hφ
  · rw [hrepr']; exact hasClosedGraph_image_aux hAlb hAcg hφ
  · rw [hrepr]
    exact (isCompact_apply_aux hAlb hAcg x).image (hφ.comp (Continuous.prodMk_right x))
  filter_upwards [hD.chainRule γ hγ] with t ht htI
  obtain ⟨hd, hv⟩ := ht htI
  refine ⟨hd, fun v hv' ↦ ?_⟩
  have hconv : Convex ℝ {v : E | deriv (f ∘ γ) t = ⟪v, deriv γ t⟫} := by
    intro x hx y hy a b _ _ hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hx, ← hy, ← add_mul, hab,
      one_mul]
  exact convexHull_min (fun v hv'' ↦ hv v hv'') hconv hv'

end ConvexHull

/-! ### Bridge to the differential inclusion library (`ODE`) -/

section Bridge

omit [InnerProductSpace ℝ E] in
/-- Local boundedness in the sense of `Basic` implies `ODE.IsLocallyBoundedSetValued`. -/
theorem LocallyBounded.isLocallyBoundedSetValued_aux {H : E → Set E} (h : LocallyBounded H) :
    ODE.IsLocallyBoundedSetValued H := by
  intro x
  obtain ⟨U, hU, hb⟩ := h x
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
  exact ⟨U, hU, M, fun y hy v hv ↦ hM v (mem_biUnion hy hv)⟩

/-- A convex-valued conservative field is a Marchaud map (nonempty convex values, closed graph,
locally bounded). -/
theorem IsConservativeFieldFor.isMarchaudMap_of_convex {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) (hconv : ∀ x, Convex ℝ (D x)) : ODE.IsMarchaudMap D :=
  ⟨hD.nonempty, hconv, hD.hasClosedGraph, hD.locallyBounded.isLocallyBoundedSetValued_aux⟩

/-- The convex hull of a conservative field is a Marchaud map. -/
theorem IsConservativeFieldFor.isMarchaudMap_convexHull [FiniteDimensional ℝ E] {D : E → Set E}
    {f : E → ℝ} (hD : IsConservativeFieldFor D f) :
    ODE.IsMarchaudMap fun x ↦ convexHull ℝ (D x) :=
  (isConservativeFieldFor_convexHull hD).isMarchaudMap_of_convex fun _ ↦ convex_convexHull ℝ _

/-- A conservative field in the sense of the primary definition is a conservative field in the sense
of the ported differential inclusion library (`ODE.IsConservativeField`): chain rule along curves
`t ↦ γ 0 + ∫₀ᵗ v` on `[0, T]` with essentially bounded velocity `v`. The curve is rescaled to
`[0, 1]`, where it is Lipschitz, hence absolutely continuous. -/
theorem IsConservativeFieldFor.odeIsConservativeField [FiniteDimensional ℝ E] {D : E → Set E}
    {f : E → ℝ} (hD : IsConservativeFieldFor D f) : ODE.IsConservativeField f D := by
  intro T hT γ v ⟨M, hM⟩ hv hrep
  let Mnn : NNReal := ⟨max 0 M, le_max_left _ _⟩
  have hγlip : LipschitzOnWith Mnn γ (Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
      (hM.mono fun _ ht ↦ ht.trans (le_max_right _ _))
  -- `f ∘ γ` is absolutely continuous on `[0, T]`
  obtain ⟨L, hL⟩ := hD.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hγlip.continuousOn)
  have hfγ : AbsolutelyContinuousOnInterval (f ∘ γ) 0 T := by
    have := hL.comp hγlip (mapsTo_image γ _)
    rw [← uIcc_of_le hT.le] at this
    exact this.absolutelyContinuousOnInterval
  refine ⟨deriv (f ∘ γ), hfγ.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub : AbsolutelyContinuousOnInterval (f ∘ γ) 0 t :=
      hfγ.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
    have hftc := hsub.integral_deriv_eq_sub
    simp only [Function.comp_apply] at hftc
    linarith
  -- the rescaled curve `s ↦ γ (T s)` on `[0, 1]`
  set γ' : ℝ → E := fun s ↦ γ (T * s)
  have hγ' : AbsolutelyContinuousOnInterval γ' 0 1 := by
    have hlin : LipschitzOnWith ‖T‖₊ (fun s : ℝ ↦ T * s) (uIcc 0 1) :=
      (lipschitzWith_smul T).lipschitzOnWith
    have hmaps : MapsTo (fun s : ℝ ↦ T * s) (uIcc 0 1) (Icc 0 T) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      exact ⟨mul_nonneg hT.le hs.1, mul_le_of_le_one_right hT.le hs.2⟩
    exact (hγlip.comp hlin hmaps).absolutelyContinuousOnInterval
  have hchain := hD.chainRule γ' hγ'
  -- transfer the almost-everywhere statement through `t ↦ T⁻¹ t`
  have htrans : ∀ᵐ t, T⁻¹ * t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ (f ∘ γ') (T⁻¹ * t) ∧
      ∀ d ∈ D (γ' (T⁻¹ * t)), deriv (f ∘ γ') (T⁻¹ * t) = ⟪d, deriv γ' (T⁻¹ * t)⟫ := by
    unfold ChainRuleAlong at hchain
    rw [ae_iff] at hchain ⊢
    have := Real.volume_preimage_mul_left (inv_ne_zero hT.ne') {s | ¬(s ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (f ∘ γ') s ∧ ∀ d ∈ D (γ' s), deriv (f ∘ γ') s = ⟪d, deriv γ' s⟫)}
    rw [hchain, mul_zero] at this
    exact this
  filter_upwards [ae_restrict_of_ae htrans,
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep,
    ae_restrict_mem measurableSet_Icc] with t hP hγd htI d hd
  have hs : T⁻¹ * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (inv_nonneg.2 hT.le) htI.1, by
      rw [inv_mul_le_iff₀ hT, mul_one]; exact htI.2⟩
  have hTs : T * (T⁻¹ * t) = t := by field_simp
  obtain ⟨hdiff, hder⟩ := hP hs
  have hd' : d ∈ D (γ' (T⁻¹ * t)) := by simp only [γ', hTs]; exact hd
  have hγ'd : HasDerivAt γ' (T • v t) (T⁻¹ * t) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ T * s) T (T⁻¹ * t) := by
      simpa using (hasDerivAt_id (T⁻¹ * t)).const_mul T
    have h3 : HasDerivAt γ (v t) (T * (T⁻¹ * t)) := by rw [hTs]; exact hγd
    exact h3.scomp (T⁻¹ * t) h1
  have hfγeq : f ∘ γ = (f ∘ γ') ∘ fun u ↦ T⁻¹ * u := by
    funext u; simp only [Function.comp_apply, γ']; congr 2; field_simp
  have hfd : HasDerivAt (f ∘ γ) (deriv (f ∘ γ') (T⁻¹ * t) * T⁻¹) t := by
    rw [hfγeq]
    have h2 : HasDerivAt (fun u : ℝ ↦ T⁻¹ * u) T⁻¹ t := by
      simpa using (hasDerivAt_id t).const_mul T⁻¹
    exact hdiff.hasDerivAt.comp t h2
  rw [hfd.deriv, hder d hd', hγ'd.deriv, real_inner_smul_right]
  field_simp

end Bridge

/-! ### Lyapunov function for the differential inclusion `ẋ ∈ - conv D(x)` -/

section Lyapunov

/-- Energy identity along solutions of `ẋ ∈ - conv D(x)` on `[0, T]`:
`f (γ T) = f (γ 0) - ∫₀ᵀ ‖γ'‖²`, together with the solution data. -/
theorem IsConservativeFieldFor.energy_aux [FiniteDimensional ℝ E] {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) {T : ℝ} (hT : 0 < T) {γ : ℝ → E}
    (hγ : ODE.IsDiffInclusionSolOn (fun x ↦ convexHull ℝ (D x)) T γ) :
    ∃ v : ℝ → E, IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), -v t ∈ convexHull ℝ (D (γ t))) ∧
      IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T ∧
      f (γ T) = f (γ 0) - ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  have hC := isConservativeFieldFor_convexHull hD
  have hcont : ContinuousOn γ (Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv, hrep⟩
  obtain ⟨M, -, hM⟩ := hC.locallyBounded.isLocallyBoundedSetValued_aux.exists_bound_on_isCompact
    (isCompact_Icc.image_of_continuousOn hcont)
  have hMv : ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖v t‖ ≤ M := by
    refine ⟨M, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htI
    rw [← norm_neg]
    exact hM (γ t) (mem_image_of_mem γ htI) (-v t) ht
  obtain ⟨hint, heq⟩ := hC.odeIsConservativeField.integral_eq_sub hT hMv hv hrep
    (d := fun t ↦ -v t) hae
  have hfun : (fun t ↦ ⟪-v t, v t⟫) = fun t ↦ -(‖v t‖ ^ 2) := by
    funext t; rw [inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hfun] at hint heq
  refine ⟨v, hv, hrep, hae, by convert hint.neg using 1; funext t; simp, ?_⟩
  rw [heq T ⟨hT.le, le_rfl⟩, intervalIntegral.integral_neg, sub_eq_add_neg]

/-- **Lyapunov function** (proof of Theorem 10 (t:sgd), arXiv:1909.10300v4): if `D` is a
conservative field for `f`, then `f` is a Lyapunov function for the differential inclusion `ẋ ∈ - conv D(x)` with
respect to the critical set `{x | 0 ∈ conv D(x)}`: it decreases strictly along solutions starting
outside this set, and does not increase along the others. -/
theorem IsConservativeFieldFor.isDiffInclusionLyapunovOn [FiniteDimensional ℝ E] {D : E → Set E}
    {f : E → ℝ} (hD : IsConservativeFieldFor D f) :
    ODE.IsDiffInclusionLyapunovOn (fun x ↦ convexHull ℝ (D x)) univ
      {x | (0 : E) ∈ convexHull ℝ (D x)} f := by
  refine ⟨(isConservativeFieldFor_convexHull hD).hasClosedGraph.preimage
      (continuous_id.prodMk continuous_const),
    hD.locallyLipschitz.continuous.continuousOn, fun T hT γ hγ _ h0 ↦ ?_,
    fun T hT γ hγ _ _ ↦ ?_⟩
  · obtain ⟨v, hv, hrep, hae, hint, heq⟩ := hD.energy_aux hT hγ
    rw [heq, sub_lt_self_iff]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T ∪ Ioc T 0)] fun t ↦ ‖v t‖ ^ 2 :=
      Eventually.of_forall fun t ↦ by positivity
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by positivity)
      fun h0' ↦ h0 ?_
    have hzero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0'.symm
    rw [Ioc_eq_empty (not_lt.2 hT.le), union_empty] at hzero
    have hv0 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), v t = 0 := by
      filter_upwards [hzero] with t ht
      simpa using ht
    have hconst : ∀ t ∈ Icc 0 T, γ t = γ 0 := by
      intro t ht
      rw [hrep t ht, add_eq_left]
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : E)), intervalIntegral.integral_zero]
      rw [uIoc_of_le ht.1]
      have := (ae_restrict_iff' measurableSet_Ioc).1 hv0
      filter_upwards [this] with s hs hsI
      exact hs ⟨hsI.1, hsI.2.trans ht.2⟩
    have : (ae (volume.restrict (Ioc (0 : ℝ) T))).NeBot :=
      ae_restrict_neBot.2 (by simp [hT])
    obtain ⟨t, hvt, hmem, htI⟩ := (hv0.and ((ae_restrict_of_ae_restrict_of_subset
      Ioc_subset_Icc_self hae).and (ae_restrict_mem measurableSet_Ioc))).exists
    have := hconst t (Ioc_subset_Icc_self htI)
    rw [hvt, neg_zero, this] at hmem
    exact hmem
  · obtain ⟨v, hv, hrep, hae, hint, heq⟩ := hD.energy_aux hT hγ
    rw [heq, sub_le_self_iff]
    exact intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by positivity

/-- Lyapunov property for a convex-valued conservative field `D`: `f` is a Lyapunov function for
`ẋ ∈ - D(x)` with respect to `{x | 0 ∈ D x}`. -/
theorem IsConservativeFieldFor.isDiffInclusionLyapunovOn_of_convex [FiniteDimensional ℝ E]
    {D : E → Set E} {f : E → ℝ} (hD : IsConservativeFieldFor D f) (hconv : ∀ x, Convex ℝ (D x)) :
    ODE.IsDiffInclusionLyapunovOn D univ {x | (0 : E) ∈ D x} f := by
  simpa only [(hconv _).convexHull_eq] using hD.isDiffInclusionLyapunovOn

end Lyapunov

/-! ### The mini-batch field of Theorem 10 -/

section Mean

/-- **Corollary 5** (c:sumRule) in the form used in the proof of Theorem 10 (t:sgd) of
arXiv:1909.10300v4: if `D i` is a conservative field for `f i`, `i = 1, …, n`, then
`D_J w = (1/n) • conv (∑ᵢ D i w)` is a conservative field for `J = (1/n) ∑ᵢ f i`. -/
theorem isConservativeFieldFor_mean [FiniteDimensional ℝ E] {n : ℕ} {D : Fin n → E → Set E}
    {f : Fin n → E → ℝ} (h : ∀ i, IsConservativeFieldFor (D i) (f i)) :
    IsConservativeFieldFor (fun w ↦ (1 / n : ℝ) • convexHull ℝ (∑ i, D i w))
      fun w ↦ (1 / n : ℝ) * ∑ i, f i w :=
  (isConservativeFieldFor_convexHull (isConservativeFieldFor_sum Finset.univ fun i _ ↦ h i)).smul _

/-- The mini-batch field `D_J` of Theorem 10 is a Marchaud map. -/
theorem isMarchaudMap_mean [FiniteDimensional ℝ E] {n : ℕ} {D : Fin n → E → Set E}
    {f : Fin n → E → ℝ} (h : ∀ i, IsConservativeFieldFor (D i) (f i)) :
    ODE.IsMarchaudMap fun w ↦ (1 / n : ℝ) • convexHull ℝ (∑ i, D i w) :=
  (isConservativeFieldFor_mean h).isMarchaudMap_of_convex fun _ ↦ (convex_convexHull ℝ _).smul _

/-- In the proof of Theorem 10 (t:sgd) of arXiv:1909.10300v4, `J = (1/n) ∑ᵢ f i` is a Lyapunov
function for `ẇ ∈ - D_J(w)` with respect to `crit_J = {w | 0 ∈ D_J w}`. -/
theorem isDiffInclusionLyapunovOn_mean [FiniteDimensional ℝ E] {n : ℕ} {D : Fin n → E → Set E}
    {f : Fin n → E → ℝ} (h : ∀ i, IsConservativeFieldFor (D i) (f i)) :
    ODE.IsDiffInclusionLyapunovOn (fun w ↦ (1 / n : ℝ) • convexHull ℝ (∑ i, D i w)) univ
      {w | (0 : E) ∈ (1 / n : ℝ) • convexHull ℝ (∑ i, D i w)} fun w ↦ (1 / n : ℝ) * ∑ i, f i w :=
  (isConservativeFieldFor_mean h).isDiffInclusionLyapunovOn_of_convex
    fun _ ↦ (convex_convexHull ℝ _).smul _

end Mean

end SVaiterLib.Conservative
