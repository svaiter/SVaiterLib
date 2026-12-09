import Mathlib
import TauCeti.Analysis.Calculus.Rademacher
import SVaiterLib.Conservative.Basic
import SVaiterLib.Conservative.Lemmas
import SVaiterLib.Analysis.Clarke

/-!
# Conservative fields are gradients almost everywhere; Clarke minimality; Fermat rule

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §3.1.

## Main results

* `SVaiterLib.Conservative.IsConservativeFieldFor.ae_eq_gradient`: **Theorem 1** (t:Rade), `D = {∇f}` almost
  everywhere (for any additive Haar measure), and `ae_eq_gradient_volume` in the paper's form.
* `SVaiterLib.Conservative.IsConservativeFieldFor.clarkeGrad_subset_convexHull`,
  `isConservativeFieldFor_clarkeGrad`: **Corollary 1** (cor:clarkeMinimal), the Clarke subdifferential is a
  conservative field for `f`, contained in `conv D`.
* `SVaiterLib.Conservative.IsConservativeFieldFor.zero_mem_convexHull_of_isLocalExtr`: **Proposition 2**
  (t:fermat), Fermat rule.
* `SVaiterLib.Conservative.absField`: the remark after Proposition 2 (`D(x) = {sign x}`, `D(0) = {-1, 1}` is
  conservative for `|·|` and `0 ∉ D 0`).
* `SVaiterLib.Conservative.exoticField`: the example at the end of §3.2 (`D(0) = {-1, 0, 1}`, `D(1) = [0, 2]`,
  `D(x) = {0}` otherwise is conservative for every constant function).

## Proof of Theorem 1

The paper uses measurable selections. We avoid them: for a direction `e`, the "bad set"
`{x | f differentiable at x, max_{v ∈ D x} ⟪e, v⟫ ≠ ⟪e, ∇f(x)⟫}` is Borel (the support function of `D` is upper
semicontinuous by closed graph and local boundedness), and it meets almost every point of every line directed by
`e` in a null set, by the chain rule along `t ↦ y + t e`. Fubini (on `E × [0, 1]`, through the shear
`(y, t) ↦ y + t e`) shows it is null. Taking `±e` over a basis and Rademacher's theorem gives `D x = {∇f(x)}`
almost everywhere.
-/

open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

open VariationalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Support functions -/

omit [FiniteDimensional ℝ E] in
theorem le_supportMax {K : Set E} (hK : IsCompact K) {v : E} (hv : v ∈ K) (u : E) :
    ⟪u, v⟫ ≤ supportMax K u :=
  le_csSup (hK.image (continuous_const.inner continuous_id)).bddAbove ⟨v, hv, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem exists_eq_supportMax {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (u : E) :
    ∃ v ∈ K, ⟪u, v⟫ = supportMax K u :=
  (hK.image (continuous_const.inner continuous_id)).sSup_mem (hne.image _)

omit [FiniteDimensional ℝ E] in
theorem supportMax_eq_of_forall {K : Set E} (hne : K.Nonempty) {u : E} {c : ℝ}
    (h : ∀ v ∈ K, ⟪u, v⟫ = c) : supportMax K u = c := by
  have : (fun v ↦ ⟪u, v⟫) '' K = {c} := by
    ext r; constructor
    · rintro ⟨v, hv, rfl⟩; exact h v hv
    · rintro rfl; obtain ⟨v, hv⟩ := hne; exact ⟨v, hv, h v hv⟩
  rw [supportMax, this, csSup_singleton]

/-- The support function `x ↦ max_{v ∈ D x} ⟪u, v⟫` of a locally bounded map with closed graph and nonempty
compact values is upper semicontinuous: its superlevel sets are closed. -/
theorem isClosed_setOf_le_supportMax {D : E → Set E} (hB : LocallyBounded D) (hG : HasClosedGraph D)
    (hne : ∀ x, (D x).Nonempty) (hK : ∀ x, IsCompact (D x)) (u : E) (c : ℝ) :
    IsClosed {x | c ≤ supportMax (D x) u} := by
  refine isSeqClosed_iff_isClosed.1 fun x x₀ hx hlim ↦ ?_
  choose v hv hveq using fun n ↦ exists_eq_supportMax (hK (x n)) (hne (x n)) u
  obtain ⟨a, ha, φ, hφ, hva⟩ := hB.exists_subseq_tendsto_mem hG hlim hv
  have hle : c ≤ ⟪u, a⟫ :=
    ge_of_tendsto (((continuous_const.inner continuous_id).tendsto a).comp hva)
      (.of_forall fun n ↦ by simp only [Function.comp_apply, id]; rw [hveq]; exact hx (φ n))
  exact hle.trans (le_supportMax (hK x₀) ha u)

theorem measurable_supportMax [MeasurableSpace E] [BorelSpace E] {D : E → Set E}
    (hB : LocallyBounded D) (hG : HasClosedGraph D) (hne : ∀ x, (D x).Nonempty)
    (hK : ∀ x, IsCompact (D x)) (u : E) : Measurable fun x ↦ supportMax (D x) u :=
  measurable_of_Ici fun c ↦ (isClosed_setOf_le_supportMax hB hG hne hK u c).measurableSet

/-! ### Fubini along lines -/

/-- If a measurable set `N` meets almost every point of `[0, 1]` of every line `t ↦ y + t e` in a null set,
then `N` is null (Fubini on `E × [0, 1]`, through the shear `(y, t) ↦ y + t e`). -/
theorem measure_eq_zero_of_ae_line [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {N : Set E} (hN : MeasurableSet N) (e : E)
    (h : ∀ y, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), y + t • e ∉ N) : μ N = 0 := by
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hA : MeasurableSet {p : E × ℝ | p.1 + p.2 • e ∈ N} :=
    hN.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have h1 : (μ.prod ν) {p : E × ℝ | p.1 + p.2 • e ∈ N} = 0 := by
    have hz (y : E) : ν (Prod.mk y ⁻¹' {p : E × ℝ | p.1 + p.2 • e ∈ N}) = 0 := by
      have := ae_iff.1 (h y)
      simpa using this
    rw [Measure.prod_apply hA, lintegral_congr (g := fun _ ↦ 0) hz, lintegral_zero]
  have h2 : (μ.prod ν) {p : E × ℝ | p.1 + p.2 • e ∈ N} = μ N := by
    rw [Measure.prod_apply_symm hA]
    have hz (s : ℝ) : μ ((fun w : E ↦ (w, s)) ⁻¹' {p : E × ℝ | p.1 + p.2 • e ∈ N}) = μ N := by
      change μ ((fun w : E ↦ w + s • e) ⁻¹' N) = μ N
      rw [measure_preimage_add_right]
    simp only [hz, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one, ν]
  rw [← h2, h1]

/-! ### Theorem 1 -/

/-- The set of points where `f` is differentiable but the support function of `D` in direction `e` differs
from `⟪e, ∇f⟫`. -/
def badSet (D : E → Set E) (f : E → ℝ) (e : E) : Set E :=
  {x | DifferentiableAt ℝ f x ∧ supportMax (D x) e ≠ ⟪e, gradient f x⟫}

theorem measurableSet_badSet [MeasurableSpace E] [BorelSpace E] {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) (e : E) : MeasurableSet (badSet D f e) := by
  have hm1 := measurable_supportMax hD.locallyBounded hD.hasClosedGraph hD.nonempty hD.isCompact e
  have hgrad : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  have hm2 : Measurable fun x ↦ ⟪e, gradient f x⟫ :=
    (continuous_const.inner continuous_id).measurable.comp hgrad
  exact (measurableSet_of_differentiableAt ℝ f).inter (measurableSet_eq_fun hm1 hm2).compl

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_line (y e : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ y + s • e) e t := by
  simpa using ((hasDerivAt_id t).smul_const e).const_add y

omit [FiniteDimensional ℝ E] in
private lemma absolutelyContinuousOnInterval_line (y e : E) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ y + s • e) 0 1 := by
  have : LipschitzWith ‖e‖₊ (fun s : ℝ ↦ y + s • e) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, mul_comm,
      coe_nnNorm, Real.norm_eq_abs]
  exact this.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Along every line `t ↦ y + t e`, almost every `t ∈ [0, 1]` gives a point outside `badSet D f e`
(chain rule). -/
theorem IsConservativeFieldFor.ae_line_notMem_badSet {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) (e y : E) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), y + t • e ∉ badSet D f e := by
  have hc := (ae_restrict_iff' measurableSet_Icc).2
    (hD.chainRule _ (absolutelyContinuousOnInterval_line y e))
  filter_upwards [hc] with t ht ⟨hdiff, hne⟩
  apply hne
  have hγ : deriv (fun s : ℝ ↦ y + s • e) t = e := (hasDerivAt_line y e t).deriv
  have hfγ : deriv (f ∘ fun s : ℝ ↦ y + s • e) t = ⟪e, gradient f (y + t • e)⟫ := by
    rw [(hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line y e t)).deriv, real_inner_comm,
      gradient, InnerProductSpace.toDual_symm_apply]
  refine supportMax_eq_of_forall (hD.nonempty _) fun v hv ↦ ?_
  rw [← hfγ, ht.2 v hv, hγ, real_inner_comm]

/-- **Theorem 1** (t:Rade), arXiv:1909.10300v4: if `D` is a conservative field for `f`, then for almost every
`x` (for any additive Haar measure `μ`), `f` is differentiable at `x` and `D x = {∇f(x)}`. -/
theorem IsConservativeFieldFor.ae_eq_gradient [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {D : E → Set E} {f : E → ℝ} (hD : IsConservativeFieldFor D f) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ D x = {gradient f x} := by
  let b := Module.finBasis ℝ E
  have hae (e : E) : ∀ᵐ x ∂μ, x ∉ badSet D f e :=
    measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_ae_line (measurableSet_badSet hD e) e
      (hD.ae_line_notMem_badSet e))
  have hrad : ∀ᵐ x ∂μ, x ∈ univ → DifferentiableAt ℝ f x :=
    (hD.locallyLipschitz.locallyLipschitzOn (s := univ)).ae_differentiableAt_of_mem isOpen_univ
  filter_upwards [hrad, ae_all_iff.2 fun i ↦ hae (b i), ae_all_iff.2 fun i ↦ hae (-b i)]
    with x hdiff h1 h2
  have hdiff := hdiff (mem_univ x)
  refine ⟨hdiff, ?_⟩
  have key : ∀ v ∈ D x, v = gradient f x := by
    intro v hv
    refine InnerProductSpace.ext_inner_left_basis b fun i ↦ ?_
    have e1 : supportMax (D x) (b i) = ⟪b i, gradient f x⟫ := by
      by_contra hne; exact h1 i ⟨hdiff, hne⟩
    have e2 : supportMax (D x) (-b i) = ⟪-b i, gradient f x⟫ := by
      by_contra hne; exact h2 i ⟨hdiff, hne⟩
    have l1 := le_supportMax (hD.isCompact x) hv (b i)
    have l2 := le_supportMax (hD.isCompact x) hv (-b i)
    rw [e1] at l1; rw [e2, inner_neg_left, inner_neg_left] at l2
    linarith
  ext w
  refine ⟨fun hw ↦ key w hw, fun hw ↦ ?_⟩
  obtain ⟨v, hv⟩ := hD.nonempty x
  rw [mem_singleton_iff.1 hw, ← key v hv]; exact hv

/-- **Theorem 1** (t:Rade), arXiv:1909.10300v4, in the paper's form: `D = {∇f}` Lebesgue almost everywhere. -/
theorem IsConservativeFieldFor.ae_eq_gradient_volume [MeasurableSpace E] [BorelSpace E]
    {D : E → Set E} {f : E → ℝ} (hD : IsConservativeFieldFor D f) :
    ∀ᵐ x, D x = {gradient f x} :=
  hD.ae_eq_gradient.mono fun _ h ↦ h.2

/-! ### Corollary 1 and Proposition 2 -/

/-- **Corollary 1** (cor:clarkeMinimal), inclusion, arXiv:1909.10300v4: if `D` is a conservative field for `f`,
then `∂^c f(x) ⊆ conv (D x)` for every `x`. -/
theorem IsConservativeFieldFor.clarkeGrad_subset_convexHull {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) (x : E) : clarkeGrad f x ⊆ _root_.convexHull ℝ (D x) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set S : Set E := {y | ¬ (DifferentiableAt ℝ f y ∧ D y = {gradient f y})}
  have hS : (Module.Basis.ofVectorSpace ℝ E).addHaar S = 0 := ae_iff.1 hD.ae_eq_gradient
  have hf := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hD.locallyLipschitz
  rw [clarkeGrad_eq_convexHull_limGradAvoid hS (hf x)]
  refine convexHull_mono fun v ⟨y, hy, hyS, hg⟩ ↦ hD.hasClosedGraph.mem_of_tendsto hy hg
    (.of_forall fun k ↦ ?_)
  have := not_not.1 (hyS k).1
  rw [this.2]; exact mem_singleton _

/-- **Corollary 1** (cor:clarkeMinimal), arXiv:1909.10300v4: if `f` admits a conservative field, then the
Clarke subdifferential is a conservative field for `f`. -/
theorem IsConservativeFieldFor.isConservativeFieldFor_clarkeGrad {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) : IsConservativeFieldFor (clarkeGrad f) f :=
  hD.convexHull.mono hD.clarkeGrad_subset_convexHull (hasClosedGraph_clarkeGrad hD.locallyLipschitz)
    fun x ↦ nonempty_clarkeGrad (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      hD.locallyLipschitz x)

/-- **Corollary 1** (cor:clarkeMinimal), arXiv:1909.10300v4, both statements. -/
theorem IsConservativeFieldFor.clarkeGrad_minimal {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) :
    IsConservativeFieldFor (clarkeGrad f) f ∧ ∀ x, clarkeGrad f x ⊆ _root_.convexHull ℝ (D x) :=
  ⟨hD.isConservativeFieldFor_clarkeGrad, hD.clarkeGrad_subset_convexHull⟩

/-- **Proposition 2** (t:fermat), arXiv:1909.10300v4, Fermat rule: if `D` is a conservative field for `f` and
`x` is a local minimum or maximum of `f`, then `0 ∈ conv (D x)`. -/
theorem IsConservativeFieldFor.zero_mem_convexHull_of_isLocalExtr {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) {x : E} (hx : IsLocalExtr f x) : (0 : E) ∈ _root_.convexHull ℝ (D x) :=
  hD.clarkeGrad_subset_convexHull x <| zero_mem_clarkeGrad_of_isLocalExtr
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hD.locallyLipschitz x) hx

/-! ### Examples on `ℝ` -/

/-- For any `γ : ℝ → ℝ` and `c`, for almost every `t`, `γ t = c` implies `γ'(t) = 0`: the points of the level
set where `γ` has a nonzero derivative are isolated in it, hence countably many. -/
theorem ae_deriv_eq_zero_of_eq (γ : ℝ → ℝ) (c : ℝ) : ∀ᵐ t, γ t = c → deriv γ t = 0 := by
  set L : Set ℝ := {t | γ t = c}
  have hsub : {t | ¬ (γ t = c → deriv γ t = 0)} ⊆ {t ∈ L | 𝓝[L ∩ Ioi t] t = ⊥} := by
    intro t ht
    simp only [mem_ofPred_eq, not_imp] at ht
    obtain ⟨hγt, hd⟩ := ht
    refine ⟨hγt, ?_⟩
    have hev : ∀ᶠ s in 𝓝[≠] t, γ s ≠ c :=
      (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd
    have hle : 𝓝[L ∩ Ioi t] t ≤ 𝓝[≠] t :=
      nhdsWithin_mono t fun s hs ↦ ne_of_gt hs.2
    have hev2 : ∀ᶠ s in 𝓝[L ∩ Ioi t] t, γ s ≠ c := hle hev
    have hev' : ∀ᶠ s in 𝓝[L ∩ Ioi t] t, False :=
      (hev2.and self_mem_nhdsWithin).mono fun s ⟨h1, h2⟩ ↦ h1 h2.1
    exact eventually_false_iff_eq_bot.1 hev'
  exact ae_iff.2 (measure_mono_null hsub (countable_setOfPred_isolated_right_within.measure_zero _))

/-- The set valued field of the remark after Proposition 2: `D(x) = {sign x}` for `x ≠ 0`, `D(0) = {-1, 1}`. -/
noncomputable def absField (x : ℝ) : Set ℝ := if 0 < x then {1} else if x < 0 then {-1} else {-1, 1}

theorem absField_subset (x : ℝ) : absField x ⊆ Icc (-1) 1 := by
  unfold absField; split_ifs <;> intro v hv <;> simp at hv <;> rcases hv with rfl | rfl <;>
    norm_num

theorem hasClosedGraph_absField : HasClosedGraph absField := by
  have : {p : ℝ × ℝ | p.2 ∈ absField p.1} = Ici 0 ×ˢ {1} ∪ Iic 0 ×ˢ {-1} := by
    ext ⟨x, v⟩
    simp only [mem_ofPred_eq, absField, mem_union, mem_prod, mem_Ici, mem_Iic, mem_singleton_iff]
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [h, not_lt.2 h.le, h.le, not_le.2 h]
    · simp; tauto
    · simp [h, h.le, not_le.2 h]
  rw [HasClosedGraph, this]
  exact (isClosed_Ici.prod isClosed_singleton).union (isClosed_Iic.prod isClosed_singleton)

private lemma hasDerivAt_abs_comp_of_eq_zero {γ : ℝ → ℝ} {t : ℝ} (hγ : HasDerivAt γ 0 t)
    (h0 : γ t = 0) : HasDerivAt (fun s ↦ |γ s|) 0 t := by
  refine hasDerivAt_iff_isLittleO.2 ((hasDerivAt_iff_isLittleO.1 hγ).norm_left.congr_left fun s ↦ ?_)
  simp [h0, Real.norm_eq_abs]

/-- The remark after Proposition 2, arXiv:1909.10300v4: `D(x) = {sign x}`, `D(0) = {-1, 1}` is a conservative
field for `|·|` on `ℝ`. -/
theorem isConservativeFieldFor_absField : IsConservativeFieldFor absField (fun x ↦ |x|) where
  locallyBounded x := ⟨univ, univ_mem, (Metric.isBounded_Icc (-1 : ℝ) 1).subset
    (iUnion₂_subset fun y _ ↦ absField_subset y)⟩
  hasClosedGraph := hasClosedGraph_absField
  nonempty x := by unfold absField; split_ifs <;> simp
  isCompact x := by unfold absField; split_ifs <;> exact (toFinite _).isCompact
  locallyLipschitz := by
    have : (fun x : ℝ ↦ |x|) = norm := funext fun x ↦ (Real.norm_eq_abs x).symm
    rw [this]; exact lipschitzWith_one_norm.locallyLipschitz
  chainRule γ hγ := by
    filter_upwards [hγ.ae_differentiableAt, ae_deriv_eq_zero_of_eq γ 0] with t hd hz ht
    have hd := hd (by rwa [uIcc_of_le zero_le_one])
    rcases lt_trichotomy (γ t) 0 with h | h | h
    · have hder := (hasDerivAt_abs h.ne).comp t hd.hasDerivAt
      refine ⟨hder.differentiableAt, fun v hv ↦ ?_⟩
      simp only [absField, not_lt.2 h.le, h, ite_false, ite_true, mem_singleton_iff] at hv
      rw [hder.deriv, hv, Real.inner_apply, sign_neg h]; simp
    · have hder := hasDerivAt_abs_comp_of_eq_zero (hz h ▸ hd.hasDerivAt) h
      refine ⟨hder.differentiableAt, fun v _ ↦ ?_⟩
      rw [show ((fun x : ℝ ↦ |x|) ∘ γ) = fun s ↦ |γ s| from rfl, hder.deriv, hz h, inner_zero_right]
    · have hder := (hasDerivAt_abs h.ne').comp t hd.hasDerivAt
      refine ⟨hder.differentiableAt, fun v hv ↦ ?_⟩
      simp only [absField, h, ite_true, mem_singleton_iff] at hv
      rw [hder.deriv, hv, Real.inner_apply, sign_pos h]; simp

/-- The remark after Proposition 2, arXiv:1909.10300v4: the convex hull in Fermat's rule is necessary. `0` is a
global minimum of `|·|`, a potential of the conservative field `absField`, but `0 ∉ absField 0`; Proposition 2
gives `0 ∈ conv (absField 0)`. -/
theorem absField_convexHull_needed :
    IsConservativeFieldFor absField (fun x ↦ |x|) ∧ IsLocalMin (fun x : ℝ ↦ |x|) 0 ∧
      (0 : ℝ) ∉ absField 0 ∧ (0 : ℝ) ∈ convexHull ℝ (absField 0) :=
  ⟨isConservativeFieldFor_absField, .of_forall fun x ↦ by simp,
    by simp [absField], isConservativeFieldFor_absField.zero_mem_convexHull_of_isLocalExtr
      (Or.inl (.of_forall fun x ↦ by simp))⟩

/-- The example at the end of §3.2 of arXiv:1909.10300v4: `D(0) = {-1, 0, 1}`, `D(1) = [0, 2]`, `D(x) = {0}`
otherwise. -/
noncomputable def exoticField (x : ℝ) : Set ℝ := if x = 0 then {-1, 0, 1} else if x = 1 then Icc 0 2 else {0}

theorem exoticField_subset (x : ℝ) : exoticField x ⊆ Icc (-1) 2 := by
  unfold exoticField; split_ifs
  · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> norm_num
  · exact Icc_subset_Icc (by norm_num) le_rfl
  · intro v hv; simp at hv; subst hv; norm_num

theorem hasClosedGraph_exoticField : HasClosedGraph exoticField := by
  have : {p : ℝ × ℝ | p.2 ∈ exoticField p.1} =
      univ ×ˢ {0} ∪ {0} ×ˢ {-1, 1} ∪ {1} ×ˢ Icc 0 2 := by
    ext ⟨x, v⟩
    simp only [mem_ofPred_eq, exoticField, mem_union, mem_prod, mem_univ, mem_singleton_iff,
      mem_insert_iff, mem_Icc, true_and]
    by_cases h0 : x = 0
    · subst h0; simp; tauto
    · by_cases h1 : x = 1
      · subst h1; simp; intro h; norm_num [h]
      · simp [h0, h1]
  rw [HasClosedGraph, this]
  exact ((isClosed_univ.prod isClosed_singleton).union
    (isClosed_singleton.prod ((toFinite _).isClosed))).union (isClosed_singleton.prod isClosed_Icc)

/-- The example at the end of §3.2, arXiv:1909.10300v4: `exoticField` is a conservative field for every
constant function on `ℝ`. -/
theorem isConservativeFieldFor_exoticField (c : ℝ) :
    IsConservativeFieldFor exoticField (fun _ ↦ c) where
  locallyBounded x := ⟨univ, univ_mem, (Metric.isBounded_Icc (-1 : ℝ) 2).subset
    (iUnion₂_subset fun y _ ↦ exoticField_subset y)⟩
  hasClosedGraph := hasClosedGraph_exoticField
  nonempty x := by unfold exoticField; split_ifs <;> simp
  isCompact x := by
    unfold exoticField; split_ifs
    · exact (toFinite _).isCompact
    · exact isCompact_Icc
    · exact isCompact_singleton
  locallyLipschitz := LocallyLipschitz.const c
  chainRule γ _ := by
    filter_upwards [ae_deriv_eq_zero_of_eq γ 0, ae_deriv_eq_zero_of_eq γ 1] with t h0 h1 _
    have hc : ((fun _ : ℝ ↦ c) ∘ γ) = fun _ ↦ c := rfl
    refine ⟨hc ▸ differentiableAt_const c, fun v hv ↦ ?_⟩
    rw [hc, deriv_const, Real.inner_apply]
    unfold exoticField at hv
    split_ifs at hv with ha hb
    · simp [h0 ha]
    · simp [h1 hb]
    · simp [mem_singleton_iff.1 hv]

end SVaiterLib.Conservative
