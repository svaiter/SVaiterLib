import SVaiterLib.Conservative.Tame.Definable
import SVaiterLib.OMinimal.Whitney

/-!
# Definable locally Lipschitz functions: projection formula and path differentiability

Bolte, Pauwels, arXiv:1909.10300v4, Theorem 3 (th:stratification) and Proposition 3 (iv), for an o-minimal
structure `S` satisfying the Whitney (a) bad-set lemma (`SVaiterLib.OMinimal.WhitneyBadSetLemma S` and its
graph form `WhitneyBadSetLemmaGraph S`; Kurdyka–Raby, Loi, van den Dries–Miller 4.8), which is the only
part of the o-minimal geometry of §4 that is not yet formalized: everything else (cell decomposition,
dimension theory, frontier inequality, construction of the stratification) is proved in
`SVaiterLib/OMinimal/`.

## Main results

* `SVaiterLib.Conservative.hasVariationalStratification_clarkeGrad_of_definable`: a definable locally Lipschitz
  `f : ℝ^p → ℝ` has a `C¹` variational stratification for its Clarke subdifferential (Theorem 3).
* `SVaiterLib.Conservative.isConservativeFieldFor_clarkeGrad_of_definable`,
  `SVaiterLib.Conservative.isPathDifferentiable_of_definable`: such an `f` is path differentiable, with
  conservative field `∂^c f` (Proposition 3 (iv)).
-/

open Set
open SVaiterLib.OMinimal

namespace SVaiterLib.Conservative

variable {S : Real.OMinimalStructure} {p : ℕ}

/-- **Whitney stratification adapted to a definable locally Lipschitz function** (the o-minimal part of
arXiv:1909.10300v4, Theorem 3; van den Dries–Miller 1996, 4.8; Loi 1998), conditional on the bad-set lemma:
a finite definable `C¹` Whitney-(a) stratification of `ℝ^p`, on whose strata `f` is `C¹`, and whose graph
stratification is Whitney-(a). -/
theorem exists_whitneyStratification_of_definable (hW : WhitneyBadSetLemma S)
    (hWg : WhitneyBadSetLemmaGraph S) {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f)
    (hf : LocallyLipschitz f) :
    ∃ (N : ℕ) (M : Fin N → Set (EuclideanSpace ℝ (Fin p))), IsStratification 1 M ∧ HasWhitneyA M ∧
      (∀ i, IsCrOn 1 f (M i)) ∧ HasWhitneyA (fun i ↦ graphOn f (M i)) := by
  obtain ⟨N, M, hM, hWM, hfM, hWG, -, -⟩ := exists_whitneyStratification hW hWg ∅ (by simp)
    (isDefinableFunIn_iff_isDefinableEuclideanFun.mp hdef) hf.continuous
  exact ⟨N, M, hM, hWM, hfM, hWG⟩

/-- **Projection formula for definable functions**, arXiv:1909.10300v4, Theorem 3 (th:stratification): a
definable locally Lipschitz `f : ℝ^p → ℝ` has a `C¹` variational stratification for its Clarke
subdifferential, i.e. a `C¹` Whitney stratification with `Proj_{T_x M_x} ∂^c f(x) = {grad_{M_x} f(x)}`
(conditional on the Whitney (a) bad-set lemma for `S`). -/
theorem hasVariationalStratification_clarkeGrad_of_definable (hW : WhitneyBadSetLemma S)
    (hWg : WhitneyBadSetLemmaGraph S) {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f)
    (hf : LocallyLipschitz f) : HasVariationalStratification 1 f (clarkeGrad f) := by
  obtain ⟨N, M, hM, hWM, hfM, hWG⟩ := exists_whitneyStratification_of_definable hW hWg hdef hf
  exact hasVariationalStratification_clarkeGrad hf hM hWM hfM hWG

/-- arXiv:1909.10300v4, Proposition 3 (iv) (with Theorem 4): the Clarke subdifferential of a definable
locally Lipschitz function is a conservative field for it (conditional on the bad-set lemma for `S`). -/
theorem isConservativeFieldFor_clarkeGrad_of_definable (hW : WhitneyBadSetLemma S)
    (hWg : WhitneyBadSetLemmaGraph S) {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f)
    (hf : LocallyLipschitz f) : IsConservativeFieldFor (clarkeGrad f) f := by
  obtain ⟨N, M, hM, hWM, hfM, hWG⟩ := exists_whitneyStratification_of_definable hW hWg hdef hf
  exact isConservativeFieldFor_clarkeGrad_of_whitney hf hM hWM hfM hWG

/-- **Definable locally Lipschitz functions are path differentiable**, arXiv:1909.10300v4, Proposition 3
(iv) (conditional on the Whitney (a) bad-set lemma for `S`). -/
theorem isPathDifferentiable_of_definable (hW : WhitneyBadSetLemma S) (hWg : WhitneyBadSetLemmaGraph S)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hdef : IsDefinableFunIn S f) (hf : LocallyLipschitz f) :
    IsPathDifferentiable f :=
  ⟨_, isConservativeFieldFor_clarkeGrad_of_definable hW hWg hdef hf⟩

end SVaiterLib.Conservative
