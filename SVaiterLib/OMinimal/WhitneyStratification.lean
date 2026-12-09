import Mathlib
import SVaiterLib.OMinimal.BadSetGraph

/-!
# Whitney (a) stratifications of definable functions, unconditionally

`exists_whitneyStratification_of_badSet` (in `SVaiterLib.OMinimal.Whitney`) is conditional on the bad-set lemmas
`WhitneyBadSetLemma D` and `WhitneyBadSetLemmaGraph D`, which are proved for every o-minimal structure in
`SVaiterLib.OMinimal.BadSetLemma` and `SVaiterLib.OMinimal.BadSetGraph`. This file states the
unconditional theorem.
-/

open Set
open Real.OMinimalStructure
open SVaiterLib.Conservative (IsSubmanifold IsCrOn HasWhitneyA IsStratification)

namespace SVaiterLib.OMinimal

variable {D : Real.OMinimalStructure} {n : ℕ}

/-- **Whitney stratification** (van den Dries–Miller, *Geometric categories and o-minimal structures*, 4.8;
Loi 1998). For an o-minimal structure `D`, finitely many definable subsets `𝒜` of `ℝ^n` and a continuous
definable `f : ℝ^n → ℝ`, there is a finite `C¹` stratification `(M i)` of `ℝ^n` (definable strata, frontier
condition) compatible with `𝒜`, Whitney-(a) regular, such that `f` is `C¹` on every stratum and the graph
stratification `(graph f|M i)` is Whitney-(a) regular. -/
theorem exists_whitneyStratification (𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinableEuclidean A) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : D.IsDefinableEuclideanFun univ f) (hfc : Continuous f) :
    ∃ (N : ℕ) (M : Fin N → Set (EuclideanSpace ℝ (Fin n))), IsStratification 1 M ∧ HasWhitneyA M ∧
      (∀ i, IsCrOn 1 f (M i)) ∧ HasWhitneyA (fun i ↦ Conservative.graphOn f (M i)) ∧
      (∀ i, D.IsDefinableEuclidean (M i)) ∧ ∀ i, ∀ A ∈ 𝒜, M i ⊆ A ∨ Disjoint (M i) A :=
  exists_whitneyStratification_of_badSet (whitneyBadSetLemma D) (whitneyBadSetLemmaGraph D) 𝒜 h𝒜 hf hfc

end SVaiterLib.OMinimal
