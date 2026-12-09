import SVaiterLib.Conservative.Basic
import SVaiterLib.Conservative.Tame.Stratification

/-!
# Integrability of variational stratifications

Bolte, Pauwels, arXiv:1909.10300v4, Theorem 4 (th:projImpliesChainRule), after Davis–Drusvyatskiy–Kakade–Lee
2018, Theorem 5.8: if `f` is locally Lipschitz, `D` is compact valued with closed graph, and `(f, D)` has a `C¹`
variational stratification, then `f` is a potential of `D`.

## Main results

* `SVaiterLib.Conservative.chainRuleAlong_of_projection`: the chain rule along absolutely continuous curves,
  under much weaker hypotheses: a countable cover of `E` by arbitrary sets `M i` on which `f` is differentiable
  along `M i` (local differentiable extensions) and the projection formula holds. Neither the submanifold
  structure, nor the frontier condition, nor Whitney (a), nor finiteness is used.
* `SVaiterLib.Conservative.isConservativeFieldFor_of_hasVariationalStratification`: Theorem 4.

## Fidelity

The conclusion "`f` is a potential of `D`" is our primary notion `IsConservativeFieldFor D f` (chain-rule form,
equivalent to Definition 2 by Lemma 2). It requires `D` locally bounded, which is added as a hypothesis: it does not follow from the other
assumptions. On `ℝ²` with `f = 0`, strata `{0}`, the two open half-axes `(±∞, 0) × {0}` and the two open
half-planes, put `D (x, 0) = {0, (0, 1/|x|)}` for `x ≠ 0` and `D = {0}` elsewhere: `D` is compact valued with
closed graph (values above `(x, 0)` either vanish or blow up as `x → 0`), the projection formula holds on every
stratum, but `D` is unbounded near the origin. The chain rule itself (`chainRuleAlong_of_projection`) needs no
local boundedness. Nonemptiness of `D x` follows from the projection formula.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A locally Lipschitz function composed with a curve absolutely continuous on `[0, 1]` is absolutely
continuous on `[0, 1]`. -/
theorem _root_.LocallyLipschitz.comp_absolutelyContinuousOnInterval {f : E → ℝ} (hf : LocallyLipschitz f)
    {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    AbsolutelyContinuousOnInterval (f ∘ γ) 0 1 := by
  have hK : IsCompact (γ '' uIcc 0 1) := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγ

/-- **Chain rule from projection formulas.** Let `f` be locally Lipschitz and `(M i)` a countable cover of `E`
such that, at each `x ∈ M i`, `f` agrees on `M i` near `x` with a function differentiable at `x`, and the
projection formula `Proj_{T_x M i} v = grad_{M i} f (x)` holds for all `v ∈ D x`. Then the chain rule of `D` for
`f` holds along every curve absolutely continuous on `[0, 1]`. This is the argument of the proof of
arXiv:1909.10300v4, Theorem 4 (th:projImpliesChainRule). -/
theorem chainRuleAlong_of_projection {ι : Type*} [Countable ι] {M : ι → Set E} {f : E → ℝ}
    {D : E → Set E} (hf : LocallyLipschitz f) (hcover : ∀ x, ∃ i, x ∈ M i)
    (hdiff : ∀ i, ∀ x ∈ M i, ∃ F : E → ℝ, DifferentiableAt ℝ F x ∧ f =ᶠ[𝓝[M i] x] F)
    (hproj : ∀ i, ∀ x ∈ M i, ∀ v ∈ D x,
      (tangentSpace (M i) x).starProjection v = stratumGrad (M i) f x)
    {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) : ChainRuleAlong D f γ := by
  have hfγ : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ (f ∘ γ) t := by
    simpa [uIcc_of_le zero_le_one] using (hf.comp_absolutelyContinuousOnInterval hγ).ae_differentiableAt
  filter_upwards [hγ.ae_differentiableAt_Icc, hfγ, ae_accPt_preimage M γ] with t h1 h2 h3 ht
  refine ⟨h2 ht, fun v hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcover (γ t)
  obtain ⟨F, hF, hfF⟩ := hdiff i (γ t) hi
  have htan : deriv γ t ∈ tangentSpace (M i) (γ t) :=
    tangentConeAt_subset_tangentSpace _ _ (deriv_mem_tangentConeAt (h1 ht) (h3 i hi))
  rw [deriv_comp_eq_inner_stratumGrad (h1 ht) (h2 ht) hi (h3 i hi) hF hfF, ← hproj i _ hi v hv,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr htan]

/-- **Integrability**, arXiv:1909.10300v4, Theorem 4 (th:projImpliesChainRule), from Davis–Drusvyatskiy–
Kakade–Lee 2018: if `f` is locally Lipschitz, `D` is locally bounded, compact valued with closed graph, and
`(f, D)` has a `C^r` (`r ≥ 1`) variational stratification, then `D` is a conservative field for `f` (`f` is a
potential of `D`). Local boundedness is added (part of our notion of conservative field); nonemptiness of the
values follows from the projection formula. Whitney (a) and the frontier condition are not used. -/
theorem isConservativeFieldFor_of_hasVariationalStratification {r : ℕ} (hr : 1 ≤ r) {f : E → ℝ}
    {D : E → Set E} (hf : LocallyLipschitz f) (hDb : LocallyBounded D) (hDc : HasClosedGraph D)
    (hDK : ∀ x, IsCompact (D x)) (hvar : HasVariationalStratification r f D) :
    IsConservativeFieldFor D f := by
  obtain ⟨n, M, hM, -, hfM, hproj⟩ := hvar
  refine ⟨hDb, hDc, fun x ↦ ?_, hDK, hf, fun γ hγ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hM.exists_mem x
    rw [← image_nonempty (f := (tangentSpace (M i) x).starProjection), hproj i x hi]
    exact singleton_nonempty _
  · refine chainRuleAlong_of_projection hf hM.exists_mem
      (fun i x hx ↦ (hfM i).exists_differentiableAt hr hx) (fun i x hx v hv ↦ ?_) hγ
    have : (tangentSpace (M i) x).starProjection v ∈ (tangentSpace (M i) x).starProjection '' D x :=
      mem_image_of_mem _ hv
    rwa [hproj i x hx, mem_singleton_iff] at this

end SVaiterLib.Conservative
