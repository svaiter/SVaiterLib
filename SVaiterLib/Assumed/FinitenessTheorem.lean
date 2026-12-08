import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Assumed result: finiteness theorem for closed semialgebraic sets

**ASSUMED RESULT — a hypothesis, not a theorem.** This file states a published result as a hypothesis class.
A theorem that uses it carries the binder `[Assumed.FinitenessTheorem]` in its signature.
Status and citation: `assumed.yaml`. A proof, when there is one, is in
`SVaiterLib/Assumed/Proofs/FinitenessTheorem.lean`.
-/

namespace SVaiterLib.Assumed

set_option linter.concreteInstances false in
/-- **ASSUMED RESULT — a hypothesis, not a theorem.**
Finiteness theorem (Benedetti–Risler, *Real Algebraic and Semi-algebraic Sets*, Hermann 1990, Exercise 2.5.7;
citation status: `assumed.yaml`): every closed
semialgebraic subset of `ℝⁿ` is a finite union of sets of the form `{x | P₁(x) ≥ 0, …, P_J(x) ≥ 0}`. -/
class FinitenessTheorem : Prop where
  exists_eq_iUnion_iInter_nonneg {ι : Type} [Fintype ι] {s : Set (ι → ℝ)} :
    TauCeti.IsSemialgebraic s → IsClosed s →
    ∃ (I J : ℕ) (P : Fin I → Fin J → MvPolynomial ι ℝ),
      s = ⋃ i, ⋂ j, {x | 0 ≤ MvPolynomial.eval x (P i j)}

end SVaiterLib.Assumed
