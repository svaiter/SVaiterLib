import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Assumed result: polynomial growth of semialgebraic functions

**ASSUMED RESULT — a hypothesis, not a theorem.** This file states a published result as a hypothesis class.
A theorem that uses it carries the binder `[Assumed.PolynomialGrowth]` in its signature.
Status and citation: `assumed.yaml`. A proof, when there is one, is in
`SVaiterLib/Assumed/Proofs/PolynomialGrowth.lean`.

**Corrected statement.** The form "every semialgebraic `f : ℝⁿ → ℝ` satisfies `|f x| ≤ ‖x‖^N` for `‖x‖ ≥ C`" is
false for `n ≥ 2` (e.g. `f x = 1 / (x₀ - x₁)` off the diagonal, `0` on it). The class assumes `f` bounded on
bounded sets, the standard hypothesis under which polynomial growth holds.
-/

namespace SVaiterLib.Assumed

set_option linter.concreteInstances false in
/-- **ASSUMED RESULT — a hypothesis, not a theorem.**
Polynomial growth, corrected form (van den Dries–Miller, *Geometric categories and o-minimal structures*,
Duke Math. J. 84 (1996), §4.12; citation status: `assumed.yaml`):
a function `f : ℝⁿ → ℝ` with semialgebraic graph that is bounded on bounded sets satisfies
`|f x| ≤ B + (1 + ‖x‖²)^M` for some `B` and `M`. The graph is written as the subset of `ℝ^(n+1)`
`{z | f (z ∘ Sum.inl) = z (Sum.inr ())}`. -/
class PolynomialGrowth : Prop where
  growth {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    TauCeti.IsSemialgebraic {z : Fin n ⊕ Unit → ℝ | f (z ∘ Sum.inl) = z (Sum.inr ())} →
    (∀ r : ℝ, ∃ B : ℝ, ∀ x, ∑ i, x i ^ 2 ≤ r → |f x| ≤ B) →
    ∃ (B : ℝ) (M : ℕ), ∀ x, |f x| ≤ B + (1 + ∑ i, x i ^ 2) ^ M

end SVaiterLib.Assumed
