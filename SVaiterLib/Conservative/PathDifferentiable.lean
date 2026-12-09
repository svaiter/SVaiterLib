import Mathlib
import SVaiterLib.Conservative.Basic
import SVaiterLib.Conservative.Lemmas
import SVaiterLib.Conservative.AEGradient
import SVaiterLib.Conservative.Circulation
import SVaiterLib.Analysis.Clarke
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ProxRegularity

/-!
# Path differentiable functions

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §3.2 (sec:differentiability).

## Main results

* `SVaiterLib.Conservative.isPathDifferentiable_tfae`: **Corollary 3** (cor:clarkeCharacterization), for `f`
  locally Lipschitz: `f` is path differentiable ⇔ `∂^c f` is a conservative field (Definition 1,
  `IsConservativeField`, or equivalently for some potential) ⇔ `f` has the chain rule for `∂^c f`.
* `SVaiterLib.Conservative.IsConservativeFieldFor.of_clarkeGrad`: the step (ii) ⇒ (iii), Valadier's
  [Valadier 1989, Proposition 3]: if `∂^c f` has some potential `g`, then `f` is a potential of `∂^c f`.
* `SVaiterLib.Conservative.exists_sub_eq_const_of_clarkeGrad_subset`: **Corollary 4** (integrability), two path
  differentiable functions with `∂^c g ⊆ ∂^c f` differ by a constant.
* `SVaiterLib.Conservative.isPathDifferentiable_of_convexOn`, `_of_concaveOn`, `_of_isClarkeRegularAt`,
  `_of_neg_isClarkeRegularAt`, `_of_isProxRegularAt`, `_of_neg_isProxRegularAt`: **Proposition 3** (i)–(iii),
  sufficient conditions for path differentiability (convex/concave, Clarke regular, prox-regular).

## Proof of the chain rules

The central fact (`hasDerivAt_line_of_hasDerivAt_comp`) is that, for `f` locally Lipschitz, if `γ` and `f ∘ γ`
are differentiable at `t`, then `s ↦ f (γ t + s • γ'(t))` is differentiable at `0` with the same derivative
`(f ∘ γ)'(t)` (the Lipschitz bound replaces `γ (t + s)` by `γ t + s • γ'(t)` up to `o(s)`). Hence
`(f ∘ γ)'(t) ≤ f°(γ t; γ'(t)) = max_{v ∈ ∂^c f(γ t)} ⟪v, γ'(t)⟫` and, in the direction `-γ'(t)`,
`(f ∘ γ)'(t) ≥ min_{v ∈ ∂^c f(γ t)} ⟪v, γ'(t)⟫`. Whenever `min = max`, the chain rule follows.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped RealInnerProductSpace NNReal Pointwise

namespace SVaiterLib.Conservative

open VariationalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Derivatives along curves and along lines -/

section Line

omit [FiniteDimensional ℝ E]

/-- If `f` is locally Lipschitz, `γ'(0) = w` and `(f ∘ γ)'(0) = a`, then `s ↦ f (γ 0 + s • w)` has derivative `a`
at `0`. -/
theorem hasDerivAt_line_of_hasDerivAt_comp_zero {f : E → ℝ} (hf : LocallyLipschitz f) {γ : ℝ → E} {w : E}
    {a : ℝ} (hγ : HasDerivAt γ w 0) (hfγ : HasDerivAt (f ∘ γ) a 0) :
    HasDerivAt (fun s : ℝ ↦ f (γ 0 + s • w)) a 0 := by
  obtain ⟨K, U, hU, hK⟩ := hf (γ 0)
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ U := hγ.continuousAt.eventually_mem hU
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), γ 0 + s • w ∈ U := by
    have hc : ContinuousAt (fun s : ℝ ↦ γ 0 + s • w) 0 := by fun_prop
    exact hc.eventually_mem (by simpa using hU)
  rw [hasDerivAt_iff_isLittleO] at hγ hfγ ⊢
  have hO : (fun s : ℝ ↦ f (γ 0 + s • w) - f (γ s)) =O[𝓝 0] fun s ↦ γ s - γ 0 - (s - 0) • w := by
    refine IsBigO.of_bound K ?_
    filter_upwards [h1, h2] with s hs1 hs2
    have := hK.dist_le_mul _ hs2 _ hs1
    rw [Real.dist_eq, dist_eq_norm] at this
    rw [Real.norm_eq_abs, sub_zero]
    calc |f (γ 0 + s • w) - f (γ s)| ≤ K * ‖γ 0 + s • w - γ s‖ := this
      _ = K * ‖γ s - γ 0 - s • w‖ := by rw [← norm_neg]; congr 2; abel
  refine ((hO.trans_isLittleO hγ).add hfγ).congr_left fun s ↦ ?_
  simp only [Function.comp, zero_smul, add_zero, smul_eq_mul]
  ring

/-- If `f` is locally Lipschitz, `γ'(t) = w` and `(f ∘ γ)'(t) = a`, then `s ↦ f (γ t + s • w)` has derivative `a`
at `0`. -/
theorem hasDerivAt_line_of_hasDerivAt_comp {f : E → ℝ} (hf : LocallyLipschitz f) {γ : ℝ → E} {w : E}
    {t a : ℝ} (hγ : HasDerivAt γ w t) (hfγ : HasDerivAt (f ∘ γ) a t) :
    HasDerivAt (fun s : ℝ ↦ f (γ t + s • w)) a 0 := by
  have hγ' : HasDerivAt γ w (t + 0) := by simpa using hγ
  have hfγ' : HasDerivAt (f ∘ γ) a (t + 0) := by simpa using hfγ
  simpa using hasDerivAt_line_of_hasDerivAt_comp_zero hf (γ := fun s ↦ γ (t + s))
    (hγ'.comp_const_add t 0) (hfγ'.comp_const_add t 0)

/-- Reversing the direction of a line: if `s ↦ f (x + s • w)` has derivative `a` at `0`, then
`s ↦ f (x + s • (-w))` has derivative `-a` at `0`. -/
theorem hasDerivAt_line_neg {f : E → ℝ} {x w : E} {a : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ f (x + s • w)) a 0) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • (-w))) (-a) 0 := by
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_neg (0 : ℝ))
  have h' : HasDerivAt (fun s : ℝ ↦ f (x + s • w)) a (-0) := by simpa using h
  have := h'.comp (0 : ℝ) hn
  convert this using 1
  · ext s; simp [Function.comp, smul_neg, neg_smul]
  · ring

/-- A derivative along a line is a right directional derivative. -/
theorem hasRightDirDerivAt_of_hasDerivAt_line {f : E → ℝ} {x w : E} {a : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ f (x + s • w)) a 0) : HasRightDirDerivAt f x w a := by
  refine (HasDerivAt.tendsto_slope_zero_right h).congr fun s ↦ ?_
  simp [div_eq_inv_mul]

/-- A derivative along a line is bounded by the Clarke directional derivative: `a ≤ f°(x; w)`. -/
theorem coe_le_clarkeDirDeriv_of_hasDerivAt_line {f : E → ℝ} {x w : E} {a : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ f (x + s • w)) a 0) : (a : EReal) ≤ clarkeDirDeriv f x w := by
  have ht := EReal.tendsto_coe.2 (hasRightDirDerivAt_of_hasDerivAt_line h)
  have : upperDirDeriv f x w = a := ht.limsup_eq
  exact this ▸ upperDirDeriv_le_clarkeDirDeriv f x w

end Line

/-- A derivative along a line is bounded by the support function of the Clarke subdifferential:
`a ≤ max_{v ∈ ∂^c f(x)} ⟪w, v⟫`. -/
theorem le_supportMax_clarkeGrad_of_hasDerivAt_line {f : E → ℝ} {x w : E} {a : ℝ}
    (hx : IsLocallyLipschitzAt f x) (h : HasDerivAt (fun s : ℝ ↦ f (x + s • w)) a 0) :
    a ≤ supportMax (clarkeGrad f x) w := by
  obtain ⟨K, hK⟩ := hx
  rw [supportMax_clarkeGrad ⟨K, hK⟩, ← EReal.coe_le_coe_iff, hK.coe_toReal_clarkeDirDeriv]
  exact coe_le_clarkeDirDeriv_of_hasDerivAt_line h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A locally Lipschitz function composed with an absolutely continuous curve is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_comp_of_locallyLipschitz
    {f : E → ℝ} (hf : LocallyLipschitz f) {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    AbsolutelyContinuousOnInterval (f ∘ γ) 0 1 := by
  have hK : IsCompact (γ '' uIcc 0 1) := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγ

/-- For `f` locally Lipschitz and `γ` absolutely continuous on `[0, 1]`, for almost every `t ∈ [0, 1]`, both `γ`
and `f ∘ γ` are differentiable at `t`. -/
theorem ae_differentiableAt_curve_comp {f : E → ℝ} (hf : LocallyLipschitz f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t ∧ DifferentiableAt ℝ (f ∘ γ) t := by
  have h1 := hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have h2 := (absolutelyContinuousOnInterval_comp_of_locallyLipschitz hf hγ).ae_differentiableAt
  filter_upwards [h1, h2] with t ht1 ht2 ht
  rw [uIcc_of_le zero_le_one] at ht1 ht2
  exact ⟨ht1 ht, ht2 ht⟩

/-- **Chain rule for the Clarke subdifferential from a one-sided bound along lines.** Let `f` be locally Lipschitz
and assume that, whenever `s ↦ f (x + s • w)` has derivative `a` at `0`, every `v ∈ ∂^c f(x)` satisfies
`⟪v, w⟫ ≤ a`. Then `∂^c f` is a conservative field for `f`. -/
theorem isConservativeFieldFor_clarkeGrad_of_line {f : E → ℝ} (hf : LocallyLipschitz f)
    (h : ∀ x w : E, ∀ a : ℝ, HasDerivAt (fun s : ℝ ↦ f (x + s • w)) a 0 → ∀ v ∈ clarkeGrad f x, ⟪v, w⟫ ≤ a) :
    IsConservativeFieldFor (clarkeGrad f) f where
  locallyBounded := locallyBounded_clarkeGrad hf
  hasClosedGraph := hasClosedGraph_clarkeGrad hf
  nonempty x := (SVaiterLib.LocallyLipschitz.clarkeGrad_props hf x).1
  isCompact x := (SVaiterLib.LocallyLipschitz.clarkeGrad_props hf x).2.1
  locallyLipschitz := hf
  chainRule γ hγ := by
    filter_upwards [ae_differentiableAt_curve_comp hf hγ] with t ht h01
    obtain ⟨hdγ, hdf⟩ := ht h01
    refine ⟨hdf, fun v hv ↦ ?_⟩
    have hl := hasDerivAt_line_of_hasDerivAt_comp hf hdγ.hasDerivAt hdf.hasDerivAt
    have h₁ := h _ _ _ hl v hv
    have h₂ := h _ _ _ (hasDerivAt_line_neg hl) v hv
    rw [inner_neg_right] at h₂
    linarith

/-! ### Corollary 3 -/

/-- **Valadier's lemma** ([Valadier 1989, Proposition 3]; arXiv:1909.10300v4, proof of Corollary 3,
(ii) ⇒ (iii)): if `f` is locally Lipschitz and the Clarke subdifferential `∂^c f` is a conservative field for
some potential `g`, then it is a conservative field for `f`. Along an absolutely continuous `γ`, at almost every
`t`, `min_{v ∈ ∂^c f(γ t)} ⟪v, γ'(t)⟫ ≤ (f ∘ γ)'(t) ≤ max_{v ∈ ∂^c f(γ t)} ⟪v, γ'(t)⟫`, and both bounds equal
`(g ∘ γ)'(t)`. -/
theorem IsConservativeFieldFor.of_clarkeGrad {f g : E → ℝ} (hf : LocallyLipschitz f)
    (hg : IsConservativeFieldFor (clarkeGrad f) g) : IsConservativeFieldFor (clarkeGrad f) f where
  locallyBounded := hg.locallyBounded
  hasClosedGraph := hg.hasClosedGraph
  nonempty := hg.nonempty
  isCompact := hg.isCompact
  locallyLipschitz := hf
  chainRule γ hγ := by
    filter_upwards [hg.chainRule γ hγ, ae_differentiableAt_curve_comp hf hγ] with t hgt ht h01
    obtain ⟨hdγ, hdf⟩ := ht h01
    obtain ⟨-, hgv⟩ := hgt h01
    refine ⟨hdf, fun v hv ↦ ?_⟩
    have hx := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf (γ t)
    have hl := hasDerivAt_line_of_hasDerivAt_comp hf hdγ.hasDerivAt hdf.hasDerivAt
    have hne := hg.nonempty (γ t)
    have e₁ : supportMax (clarkeGrad f (γ t)) (deriv γ t) = deriv (g ∘ γ) t :=
      supportMax_eq_of_forall hne fun u hu ↦ by rw [hgv u hu, real_inner_comm]
    have e₂ : supportMax (clarkeGrad f (γ t)) (-deriv γ t) = -deriv (g ∘ γ) t :=
      supportMax_eq_of_forall hne fun u hu ↦ by rw [hgv u hu, inner_neg_left, real_inner_comm]
    have h₁ := le_supportMax_clarkeGrad_of_hasDerivAt_line hx hl
    have h₂ := le_supportMax_clarkeGrad_of_hasDerivAt_line hx (hasDerivAt_line_neg hl)
    rw [e₁] at h₁
    rw [e₂] at h₂
    rw [hgv v hv] at *
    linarith

/-- **Corollary 3** (cor:clarkeCharacterization), arXiv:1909.10300v4: for `f` locally Lipschitz, the following
are equivalent:
(i) `f` is path differentiable;
(ii) the Clarke subdifferential `∂^c f` is a conservative field, in the sense of Definition 1
(`IsConservativeField`, vanishing circulation), equivalently it admits some potential `g`;
(iii) `f` has the chain rule for the Clarke subdifferential (`∂^c f` is a conservative field for `f`). -/
theorem isPathDifferentiable_tfae {f : E → ℝ} (hf : LocallyLipschitz f) :
    [IsPathDifferentiable f, IsConservativeField (clarkeGrad f), ∃ g, IsConservativeFieldFor (clarkeGrad f) g,
      IsConservativeFieldFor (clarkeGrad f) f].TFAE := by
  tfae_have 1 → 4 := fun ⟨_, hD⟩ ↦ hD.isConservativeFieldFor_clarkeGrad
  tfae_have 2 ↔ 3 := isConservativeField_iff_exists_isConservativeFieldFor
  tfae_have 4 → 3 := fun h ↦ ⟨f, h⟩
  tfae_have 3 → 4 := fun ⟨_, hg⟩ ↦ hg.of_clarkeGrad hf
  tfae_have 4 → 1 := fun h ↦ ⟨_, h⟩
  tfae_finish

/-- Corollary 3 (cor:clarkeCharacterization), arXiv:1909.10300v4, (i) ⇔ (iii). -/
theorem isPathDifferentiable_iff_isConservativeFieldFor_clarkeGrad {f : E → ℝ} :
    IsPathDifferentiable f ↔ IsConservativeFieldFor (clarkeGrad f) f :=
  ⟨fun ⟨_, hD⟩ ↦ hD.isConservativeFieldFor_clarkeGrad, fun h ↦ ⟨_, h⟩⟩

/-! ### Corollary 4 -/

omit [FiniteDimensional ℝ E] in
/-- If `D` is a conservative field for both `f` and `g`, then `f - g` is constant. -/
theorem IsConservativeFieldFor.sub_eq_sub {D : E → Set E} {f g : E → ℝ} (hf : IsConservativeFieldFor D f)
    (hg : IsConservativeFieldFor D g) (x y : E) : f y - g y = f x - g x := by
  set γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : AbsolutelyContinuousOnInterval γ 0 1 := ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hh : AbsolutelyContinuousOnInterval ((fun z ↦ f z - g z) ∘ γ) 0 1 :=
    (absolutelyContinuousOnInterval_comp_of_locallyLipschitz hf.locallyLipschitz hγ).sub
      (absolutelyContinuousOnInterval_comp_of_locallyLipschitz hg.locallyLipschitz hγ)
  have hint : ∫ t in (0 : ℝ)..1, deriv ((fun z ↦ f z - g z) ∘ γ) t = ∫ t in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hf.chainRule γ hγ, hg.chainRule γ hγ] with t hft hgt ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    obtain ⟨v, hv⟩ := hf.nonempty (γ t)
    have hc : (fun z ↦ f z - g z) ∘ γ = (f ∘ γ) - (g ∘ γ) := rfl
    rw [hc, ((hft ht').1.hasDerivAt.sub (hgt ht').1.hasDerivAt).deriv, (hft ht').2 v hv, (hgt ht').2 v hv,
      sub_self]
  rw [hh.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
  simpa [γ, sub_eq_zero] using hint

/-- **Corollary 4** (integrability and Clarke subdifferential), arXiv:1909.10300v4: if `f` and `g` are path
differentiable and `∂^c g(x) ⊆ ∂^c f(x)` for all `x`, then `f - g` is constant. -/
theorem exists_sub_eq_const_of_clarkeGrad_subset {f g : E → ℝ} (hf : IsPathDifferentiable f)
    (hg : IsPathDifferentiable g) (hsub : ∀ x, clarkeGrad g x ⊆ clarkeGrad f x) :
    ∃ c : ℝ, ∀ x, f x - g x = c := by
  have hF := isPathDifferentiable_iff_isConservativeFieldFor_clarkeGrad.1 hf
  have hG := isPathDifferentiable_iff_isConservativeFieldFor_clarkeGrad.1 hg
  have hF' : IsConservativeFieldFor (clarkeGrad g) f := hF.mono hsub hG.hasClosedGraph hG.nonempty
  exact ⟨f 0 - g 0, fun x ↦ hF'.sub_eq_sub hG 0 x⟩

/-! ### Proposition 3 -/

omit [FiniteDimensional ℝ E] in
/-- Path differentiability is invariant under negation. -/
theorem IsPathDifferentiable.neg {f : E → ℝ} (hf : IsPathDifferentiable f) :
    IsPathDifferentiable (fun x ↦ -f x) :=
  let ⟨_, hD⟩ := hf; ⟨_, hD.neg⟩

omit [FiniteDimensional ℝ E] in
theorem isPathDifferentiable_neg_iff {f : E → ℝ} :
    IsPathDifferentiable (fun x ↦ -f x) ↔ IsPathDifferentiable f :=
  ⟨fun h ↦ by simpa using h.neg, IsPathDifferentiable.neg⟩

/-- **Proposition 3 (ii)**, arXiv:1909.10300v4: a locally Lipschitz function that is Clarke regular at every point
has the chain rule for its Clarke subdifferential. At a point where `γ` and `f ∘ γ` are differentiable,
`(f ∘ γ)'(t) = f'(γ t; γ'(t)) = f°(γ t; γ'(t)) = max_{v ∈ ∂^c f(γ t)} ⟪v, γ'(t)⟫`, and the same in the direction
`-γ'(t)` gives the minimum. -/
theorem isConservativeFieldFor_clarkeGrad_of_isClarkeRegularAt {f : E → ℝ} (hf : LocallyLipschitz f)
    (hreg : ∀ x, IsClarkeRegularAt f x) : IsConservativeFieldFor (clarkeGrad f) f := by
  refine isConservativeFieldFor_clarkeGrad_of_line hf fun x w a hl v hv ↦ ?_
  have hx := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  have h₁ := ((isClarkeRegularAt_iff_hasRightDirDerivAt hx).1 (hreg x) w).unique (hasRightDirDerivAt_of_hasDerivAt_line hl)
  have h₂ := le_supportMax (SVaiterLib.LocallyLipschitz.clarkeGrad_props hf x).2.1 hv w
  rw [supportMax_clarkeGrad hx, h₁, real_inner_comm] at h₂
  exact h₂

/-- **Proposition 3 (ii)**, arXiv:1909.10300v4: a locally Lipschitz Clarke regular function is path
differentiable. -/
theorem isPathDifferentiable_of_isClarkeRegularAt {f : E → ℝ} (hf : LocallyLipschitz f)
    (hreg : ∀ x, IsClarkeRegularAt f x) : IsPathDifferentiable f :=
  ⟨_, isConservativeFieldFor_clarkeGrad_of_isClarkeRegularAt hf hreg⟩

/-- **Proposition 3 (ii)**, arXiv:1909.10300v4: if `f` is locally Lipschitz and `-f` is Clarke regular, then `f` is
path differentiable. -/
theorem isPathDifferentiable_of_neg_isClarkeRegularAt {f : E → ℝ} (hf : LocallyLipschitz f)
    (hreg : ∀ x, IsClarkeRegularAt (fun y ↦ -f y) x) : IsPathDifferentiable f :=
  isPathDifferentiable_neg_iff.1 (isPathDifferentiable_of_isClarkeRegularAt hf.neg hreg)

/-- **Proposition 3 (i)**, arXiv:1909.10300v4: a convex function `E → ℝ` (finite dimension) is path
differentiable (it is locally Lipschitz and Clarke regular). -/
theorem isPathDifferentiable_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ univ f) : IsPathDifferentiable f :=
  have hl := hf.locallyLipschitz
  isPathDifferentiable_of_isClarkeRegularAt hl fun x ↦ isClarkeRegularAt_of_convexOn isOpen_univ
    (mem_univ x) hf (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hl x)

/-- **Proposition 3 (i)**, arXiv:1909.10300v4: a concave function `E → ℝ` (finite dimension) is path
differentiable. -/
theorem isPathDifferentiable_of_concaveOn {f : E → ℝ} (hf : ConcaveOn ℝ univ f) : IsPathDifferentiable f :=
  isPathDifferentiable_neg_iff.1 (isPathDifferentiable_of_convexOn hf.neg)

/-- **Prox-regular functions have the chain rule** (arXiv:1909.10300v4, Proposition 3 (iii)): a locally
Lipschitz `f` prox-regular at every point (R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*,
Definition 13.27) has the chain rule for its Clarke subdifferential. If `s ↦ f (x + s • w)` has derivative `a`
at `0`, the upper Dini derivative of `-f` at `x` in the direction `w` is `-a`, and for prox-regular `f` it equals
`min_{u ∈ -∂^c f(x)} ⟪u, w⟫` (`IsProxRegularAt.upperDirDeriv_neg_eq_sInf_neg_innerLimitingSubdiff`), so
`⟪v, w⟫ ≤ a` for all `v ∈ ∂^c f(x)`. -/
theorem isConservativeFieldFor_clarkeGrad_of_isProxRegularAt {f : E → ℝ} (hf : LocallyLipschitz f)
    (hprox : ∀ x, IsProxRegularAt (fun z ↦ (f z : EReal)) x) : IsConservativeFieldFor (clarkeGrad f) f := by
  refine isConservativeFieldFor_clarkeGrad_of_line hf fun x w a hl v hv ↦ ?_
  have hx := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  have hU := (hprox x).upperDirDeriv_neg_eq_sInf_neg_innerLimitingSubdiff hx w
  rw [(hprox x).innerLimitingSubdiff_eq_clarkeGradSubdiff hx, ← clarkeGrad_eq_clarkeGradSubdiff hx] at hU
  have hn : HasDerivAt (fun s : ℝ ↦ (-f) (x + s • w)) (-a) 0 := hl.neg
  have ht := EReal.tendsto_coe.2 (hasRightDirDerivAt_of_hasDerivAt_line hn)
  have hlim : upperDirDeriv (-f) x w = ((-a : ℝ) : EReal) := ht.limsup_eq
  rw [hlim, EReal.coe_eq_coe_iff] at hU
  have hcpt : IsCompact (-clarkeGrad f x) := (SVaiterLib.LocallyLipschitz.clarkeGrad_props hf x).2.1.neg
  have hle : sInf ((fun u : E ↦ ⟪u, w⟫) '' (-clarkeGrad f x)) ≤ ⟪-v, w⟫ :=
    csInf_le (hcpt.image (continuous_id.inner continuous_const)).bddBelow
      ⟨-v, by simpa using hv, rfl⟩
  rw [← hU, inner_neg_left] at hle
  linarith

/-- **Proposition 3 (iii)**, arXiv:1909.10300v4: a locally Lipschitz function prox-regular at every point is path
differentiable. -/
theorem isPathDifferentiable_of_isProxRegularAt {f : E → ℝ} (hf : LocallyLipschitz f)
    (hprox : ∀ x, IsProxRegularAt (fun z ↦ (f z : EReal)) x) : IsPathDifferentiable f :=
  ⟨_, isConservativeFieldFor_clarkeGrad_of_isProxRegularAt hf hprox⟩

/-- **Proposition 3 (iii)**, arXiv:1909.10300v4: if `f` is locally Lipschitz and `-f` is prox-regular at every
point, then `f` is path differentiable. -/
theorem isPathDifferentiable_of_neg_isProxRegularAt {f : E → ℝ} (hf : LocallyLipschitz f)
    (hprox : ∀ x, IsProxRegularAt (fun z ↦ ((-f z : ℝ) : EReal)) x) : IsPathDifferentiable f :=
  isPathDifferentiable_neg_iff.1 (isPathDifferentiable_of_isProxRegularAt hf.neg hprox)

end SVaiterLib.Conservative
