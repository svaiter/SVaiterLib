import SVaiterLib.Conservative.Tame.Definable
import SVaiterLib.OMinimal.WhitneyStratification

/-!
# Definable locally Lipschitz functions: projection formula and path differentiability

Bolte, Pauwels, arXiv:1909.10300v4, Theorem 3 (th:stratification) and Proposition 3 (iv), for every
o-minimal structure `S`. The o-minimal geometry of §4 (cell decomposition, dimension theory, frontier
inequality, the Whitney (a) bad-set lemma `SVaiterLib.OMinimal.whitneyBadSetLemma` and its graph form
`SVaiterLib.OMinimal.whitneyBadSetLemmaGraph`, construction of the stratification) is proved in
`SVaiterLib/OMinimal/`. The unprimed theorems take the bad-set lemmas as hypotheses (kept for
compatibility); the primed ones are unconditional.

## Main results

* `SVaiterLib.Conservative.hasVariationalStratification_clarkeGrad_of_definable`: a definable locally
  Lipschitz `f : ℝ^p → ℝ` has a `C¹` variational stratification for its Clarke subdifferential (Theorem 3).
* `SVaiterLib.Conservative.isConservativeFieldFor_clarkeGrad_of_definable`,
  `SVaiterLib.Conservative.isPathDifferentiable_of_definable`: such an `f` is path differentiable, with
  conservative field `∂^c f` (Proposition 3 (iv)).
* `SVaiterLib.Conservative.exists_whitneyStratification_of_definable`: the underlying Whitney
  stratification.
-/

open Set
open SVaiterLib.OMinimal

namespace SVaiterLib.Conservative

variable {S : Real.OMinimalStructure} {p : ℕ}

/-- **Whitney stratification adapted to a definable locally Lipschitz function** (the o-minimal part of
arXiv:1909.10300v4, Theorem 3; van den Dries–Miller 1996, 4.8; Loi 1998), conditional on the bad-set lemma:
a finite definable `C¹` Whitney-(a) stratification of `ℝ^p`, on whose strata `f` is `C¹`, and whose graph
stratification is Whitney-(a). -/
theorem exists_whitneyStratification_of_definable_of_badSet (hW : WhitneyBadSetLemma S)
    (hWg : WhitneyBadSetLemmaGraph S) {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f)
    (hf : LocallyLipschitz f) :
    ∃ (N : ℕ) (M : Fin N → Set (EuclideanSpace ℝ (Fin p))), IsStratification 1 M ∧ HasWhitneyA M ∧
      (∀ i, IsCrOn 1 f (M i)) ∧ HasWhitneyA (fun i ↦ graphOn f (M i)) := by
  obtain ⟨N, M, hM, hWM, hfM, hWG, -, -⟩ := exists_whitneyStratification_of_badSet hW hWg ∅ (by simp)
    (isDefinableFunIn_iff_isDefinableEuclideanFun.mp hdef) hf.continuous
  exact ⟨N, M, hM, hWM, hfM, hWG⟩

/-- **Projection formula for definable functions**, arXiv:1909.10300v4, Theorem 3 (th:stratification): a
definable locally Lipschitz `f : ℝ^p → ℝ` has a `C¹` variational stratification for its Clarke
subdifferential, i.e. a `C¹` Whitney stratification with `Proj_{T_x M_x} ∂^c f(x) = {grad_{M_x} f(x)}`
(conditional on the Whitney (a) bad-set lemma for `S`). -/
theorem hasVariationalStratification_clarkeGrad_of_definable_of_badSet (hW : WhitneyBadSetLemma S)
    (hWg : WhitneyBadSetLemmaGraph S) {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f)
    (hf : LocallyLipschitz f) : HasVariationalStratification 1 f (clarkeGrad f) := by
  obtain ⟨N, M, hM, hWM, hfM, hWG⟩ := exists_whitneyStratification_of_definable_of_badSet hW hWg hdef hf
  exact hasVariationalStratification_clarkeGrad hf hM hWM hfM hWG

/-- arXiv:1909.10300v4, Proposition 3 (iv) (with Theorem 4): the Clarke subdifferential of a definable
locally Lipschitz function is a conservative field for it (conditional on the bad-set lemma for `S`). -/
theorem isConservativeFieldFor_clarkeGrad_of_definable_of_badSet (hW : WhitneyBadSetLemma S)
    (hWg : WhitneyBadSetLemmaGraph S) {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f)
    (hf : LocallyLipschitz f) : IsConservativeFieldFor (clarkeGrad f) f := by
  obtain ⟨N, M, hM, hWM, hfM, hWG⟩ := exists_whitneyStratification_of_definable_of_badSet hW hWg hdef hf
  exact isConservativeFieldFor_clarkeGrad_of_whitney hf hM hWM hfM hWG

/-- **Definable locally Lipschitz functions are path differentiable**, arXiv:1909.10300v4, Proposition 3
(iv) (conditional on the Whitney (a) bad-set lemma for `S`). -/
theorem isPathDifferentiable_of_definable_of_badSet (hW : WhitneyBadSetLemma S) (hWg : WhitneyBadSetLemmaGraph S)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f) (hf : LocallyLipschitz f) :
    IsPathDifferentiable f :=
  ⟨_, isConservativeFieldFor_clarkeGrad_of_definable_of_badSet hW hWg hdef hf⟩

/-! ### Unconditional versions -/

/-- **Whitney stratification adapted to a definable locally Lipschitz function** (the o-minimal part of
arXiv:1909.10300v4, Theorem 3; van den Dries–Miller 1996, 4.8; Loi 1998): a finite definable `C¹`
Whitney-(a) stratification of `ℝ^p`, on whose strata `f` is `C¹`, and whose graph stratification is
Whitney-(a). -/
theorem exists_whitneyStratification_of_definable {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hdef : IsDefinableFunIn S f) (hf : LocallyLipschitz f) :
    ∃ (N : ℕ) (M : Fin N → Set (EuclideanSpace ℝ (Fin p))), IsStratification 1 M ∧ HasWhitneyA M ∧
      (∀ i, IsCrOn 1 f (M i)) ∧ HasWhitneyA (fun i ↦ graphOn f (M i)) :=
  exists_whitneyStratification_of_definable_of_badSet (whitneyBadSetLemma S) (whitneyBadSetLemmaGraph S) hdef hf

/-- **Projection formula for definable functions**, arXiv:1909.10300v4, Theorem 3 (th:stratification): a
definable locally Lipschitz `f : ℝ^p → ℝ` has a `C¹` variational stratification for its Clarke
subdifferential, i.e. a `C¹` Whitney stratification with `Proj_{T_x M_x} ∂^c f(x) = {grad_{M_x} f(x)}`. -/
theorem hasVariationalStratification_clarkeGrad_of_definable {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hdef : IsDefinableFunIn S f) (hf : LocallyLipschitz f) :
    HasVariationalStratification 1 f (clarkeGrad f) :=
  hasVariationalStratification_clarkeGrad_of_definable_of_badSet (whitneyBadSetLemma S)
    (whitneyBadSetLemmaGraph S) hdef hf

/-- arXiv:1909.10300v4, Proposition 3 (iv) (with Theorem 4): the Clarke subdifferential of a definable
locally Lipschitz function is a conservative field for it. -/
theorem isConservativeFieldFor_clarkeGrad_of_definable {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hdef : IsDefinableFunIn S f) (hf : LocallyLipschitz f) : IsConservativeFieldFor (clarkeGrad f) f :=
  isConservativeFieldFor_clarkeGrad_of_definable_of_badSet (whitneyBadSetLemma S) (whitneyBadSetLemmaGraph S)
    hdef hf

/-- **Definable locally Lipschitz functions are path differentiable**, arXiv:1909.10300v4, Proposition 3
(iv). -/
theorem isPathDifferentiable_of_definable {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hdef : IsDefinableFunIn S f) (hf : LocallyLipschitz f) : IsPathDifferentiable f :=
  isPathDifferentiable_of_definable_of_badSet (whitneyBadSetLemma S) (whitneyBadSetLemmaGraph S) hdef hf

end SVaiterLib.Conservative
