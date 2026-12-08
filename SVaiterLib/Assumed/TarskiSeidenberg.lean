import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Assumed result: Tarski–Seidenberg theorem (projection form)

**ASSUMED RESULT — a hypothesis, not a theorem.** This file states a published result as a hypothesis class.
A theorem that uses it carries the binder `[Assumed.TarskiSeidenberg]` in its signature.
Status and citation: `assumed.yaml`. A proof, when there is one, is in
`SVaiterLib/Assumed/Proofs/TarskiSeidenberg.lean`.
-/

namespace SVaiterLib.Assumed

set_option linter.concreteInstances false in
/-- **ASSUMED RESULT — a hypothesis, not a theorem.**
Tarski–Seidenberg theorem, projection form (citation and its status: `assumed.yaml`): the image of a semialgebraic subset of `ℝ^(m+k)` under the projection onto the first `m`
coordinates is semialgebraic. Here the coordinates are indexed by `α ⊕ β` and the projection forgets the
finitely many coordinates in `β`. -/
class TarskiSeidenberg : Prop where
  image_comp_inl {α β : Type} [Fintype α] [Finite β] {S : Set (α ⊕ β → ℝ)} :
    TauCeti.IsSemialgebraic S →
      TauCeti.IsSemialgebraic ((fun z : α ⊕ β → ℝ => z ∘ Sum.inl) '' S)

end SVaiterLib.Assumed
