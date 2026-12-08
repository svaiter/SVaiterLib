import SVaiterLib.Analysis.Existence
import SVaiterLib.Analysis.InfDist
import SVaiterLib.Assumed
import SVaiterLib.Assumed.Proofs
import SVaiterLib.Matrix.Galerkin
import SVaiterLib.Matrix.Norms
import SVaiterLib.Matrix.Orthogonal
import SVaiterLib.Matrix.Pinv
import SVaiterLib.OnlineLearning.ExpertAggregation
import SVaiterLib.OnlineLearning.RegretMixture
import SVaiterLib.OnlineLearning.Softmax
import SVaiterLib.Optimization.FirstOrder
import SVaiterLib.Optimization.Sign
import SVaiterLib.Order.Consecutive
import SVaiterLib.Probability.BlockIndep
import SVaiterLib.Probability.HoeffdingUnion
import SVaiterLib.Probability.PastFubini
import SVaiterLib.Semialgebraic.Finiteness.Cells
import SVaiterLib.Semialgebraic.Finiteness.Lojasiewicz
import SVaiterLib.Semialgebraic.Finiteness.Main
import SVaiterLib.Semialgebraic.Growth.IsLUB
import SVaiterLib.Semialgebraic.Growth.Main
import SVaiterLib.Semialgebraic.Growth.OneVar

/-!
# SVaiterLib

Shared Lean library of the formalized preprints of S. Vaiter (https://github.com/svaiter/mypubs), built on
Mathlib and TauCeti.

* `SVaiterLib.Assumed` — assumed literature results, one `Prop` class each, with **no instance**; registry,
  citations and status in `assumed.yaml`.
* `SVaiterLib.Assumed.Proofs` — proved instances of these classes.
* `SVaiterLib.Semialgebraic` — real semialgebraic geometry on top of TauCeti: polynomial growth, a Łojasiewicz
  inequality with polynomial weight, the finiteness theorem for closed and open semialgebraic sets
  (namespace `Semialgebraic`).
* `SVaiterLib.OnlineLearning` — softmax on a finite type (concentration on the argmax, Lipschitz bound), expert
  aggregation and the EWA regret bound (namespace `OnlineLearning`).
* `SVaiterLib.Probability` — two-sided Hoeffding with a finite union bound, independence of functions of disjoint
  blocks of an infinite product measure, conditioning on the past in `infinitePi` (namespace
  `SVaiterLib.Probability`).
* `SVaiterLib.Matrix`, `SVaiterLib.Analysis`, `SVaiterLib.Optimization`, `SVaiterLib.Order` — `ℓ^r` and induced
  `(r, s)` operator norms of real matrices, the Moore–Penrose inverse and dot-product orthogonality, the inverse of
  `ΦᵀΦ` on a subspace, distance to a subspace, existence of minimizers of coercive functions, signs and the `ℓ¹`
  subdifferential, first-order conditions for `½ xᵀQx − bᵀx + λ‖Bx‖₁` on a subspace, consecutive elements of a
  finite set (namespace `SVaiterLib`).
-/
