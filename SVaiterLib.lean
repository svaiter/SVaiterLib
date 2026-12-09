import SVaiterLib.Analysis.Clarke
import SVaiterLib.Analysis.CoerciveOperator
import SVaiterLib.Analysis.Existence
import SVaiterLib.Analysis.InfDist
import SVaiterLib.Analysis.LipschitzDeriv
import SVaiterLib.Analysis.PartialDeriv
import SVaiterLib.Assumed
import SVaiterLib.Assumed.Proofs
import SVaiterLib.Conservative.AEGradient
import SVaiterLib.Conservative.AutoDiff
import SVaiterLib.Conservative.Backprop
import SVaiterLib.Conservative.BackpropGeneral
import SVaiterLib.Conservative.Basic
import SVaiterLib.Conservative.Calculus
import SVaiterLib.Conservative.Circulation
import SVaiterLib.Conservative.ClarkeJacobian
import SVaiterLib.Conservative.Curves
import SVaiterLib.Conservative.DeepLearning
import SVaiterLib.Conservative.DefinableAD
import SVaiterLib.Conservative.Dynamics
import SVaiterLib.Conservative.Jacobian
import SVaiterLib.Conservative.KushnerClarkLog
import SVaiterLib.Conservative.Lemmas
import SVaiterLib.Conservative.PathDifferentiable
import SVaiterLib.Conservative.SGD
import SVaiterLib.Conservative.Selection
import SVaiterLib.Conservative.Tame.AEGradientOpen
import SVaiterLib.Conservative.Tame.Definable
import SVaiterLib.Conservative.Tame.DefinableClarke
import SVaiterLib.Conservative.Tame.FiniteLength
import SVaiterLib.Conservative.Tame.Generic
import SVaiterLib.Conservative.Tame.Integrability
import SVaiterLib.Conservative.Tame.KL
import SVaiterLib.Conservative.Tame.MorseSard
import SVaiterLib.Conservative.Tame.ProjectionFormula
import SVaiterLib.Conservative.Tame.Stratification
import SVaiterLib.Conservative.Tame.VariationalStratification
import SVaiterLib.Matrix.Galerkin
import SVaiterLib.Matrix.Norms
import SVaiterLib.Matrix.Orthogonal
import SVaiterLib.Matrix.Pinv
import SVaiterLib.OMinimal.BadSetAux
import SVaiterLib.OMinimal.BadSetGraph
import SVaiterLib.OMinimal.BadSetLemma
import SVaiterLib.OMinimal.Cells
import SVaiterLib.OMinimal.Dimension
import SVaiterLib.OMinimal.TangentProjection
import SVaiterLib.OMinimal.Whitney
import SVaiterLib.OMinimal.WhitneyCriterion
import SVaiterLib.OMinimal.WhitneyStratification
import SVaiterLib.OnlineLearning.ExpertAggregation
import SVaiterLib.OnlineLearning.RegretMixture
import SVaiterLib.OnlineLearning.Softmax
import SVaiterLib.Optimization.BilevelImplicit
import SVaiterLib.Optimization.FirstOrder
import SVaiterLib.Optimization.ParametricArgmin
import SVaiterLib.Optimization.Sign
import SVaiterLib.Order.Consecutive
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.CellSlicing
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.LocalMonotonicity
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.EuclideanDefinable
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OrderStatistics
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import SVaiterLib.PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import SVaiterLib.PaperLib.Analysis.ODE.Caratheodory
import SVaiterLib.PaperLib.Analysis.ODE.DifferentialInclusion
import SVaiterLib.PaperLib.Analysis.ODE.FilippovSignum
import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.CesaroAveraging
import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.KushnerClark
import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.LyapunovConvergence
import SVaiterLib.PaperLib.Analysis.ODE.InclusionInvariance.PerturbedTracking
import SVaiterLib.PaperLib.Analysis.ODE.InclusionLaSalle
import SVaiterLib.PaperLib.Analysis.ODE.PerturbedInclusion
import SVaiterLib.PaperLib.Analysis.SpecificLimits.StolzCesaro
import SVaiterLib.PaperLib.Analysis.Variational.MoreauDecomposition
import SVaiterLib.PaperLib.Dynamics.Semigroup.Defs
import SVaiterLib.PaperLib.Dynamics.Semigroup.GlobalAttractor
import SVaiterLib.PaperLib.Dynamics.Semigroup.HausdorffSemidistance
import SVaiterLib.PaperLib.Dynamics.Semigroup.LyapunovFunction
import SVaiterLib.PaperLib.Dynamics.Semigroup.OmegaLimit
import SVaiterLib.PaperLib.Geometry.Euclidean.FedererReach
import SVaiterLib.PaperLib.Geometry.Euclidean.MedialAxis
import SVaiterLib.PaperLib.Geometry.RealAnalytic.OneDim
import SVaiterLib.PaperLib.Geometry.RealAnalytic.SemianalyticMap
import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Basic
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.Selector
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Defs
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Global
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Local
import SVaiterLib.PaperLib.ModelTheory.OMinimality.RealClosedField
import SVaiterLib.PaperLib.ModelTheory.Stability.DefinableClosure
import SVaiterLib.PaperLib.ModelTheory.Stability.Pregeometry
import SVaiterLib.PaperLib.Optimization.Conic.ProperCone
import SVaiterLib.PaperLib.Optimization.FirstOrder.PolyakStepsize
import SVaiterLib.PaperLib.Optimization.FirstOrder.ProximalGradient
import SVaiterLib.PaperLib.Optimization.FirstOrder.Smoothness
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.NormalCone
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ProxRegularity
import SVaiterLib.PaperLib.Probability.Martingale.Transform.Basic
import SVaiterLib.PaperLib.Probability.Martingale.Transform.Isometry
import SVaiterLib.PaperLib.Probability.StochasticApproximation.LyapunovLimit
import SVaiterLib.PaperLib.Probability.StochasticApproximation.MartingaleDifference
import SVaiterLib.PaperLib.Probability.StochasticApproximation.MartingaleNoise
import SVaiterLib.PaperLib.Probability.StochasticApproximation.Pseudotrajectory
import SVaiterLib.PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import SVaiterLib.PaperLib.Probability.StochasticApproximation.StepSize
import SVaiterLib.Probability.BlockIndep
import SVaiterLib.Probability.HoeffdingUnion
import SVaiterLib.Probability.IndexedScheme
import SVaiterLib.Probability.PastFubini
import SVaiterLib.Probability.UniformAvg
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
* `SVaiterLib.Analysis.{LipschitzDeriv, CoerciveOperator, PartialDeriv}`, `SVaiterLib.Optimization.{ParametricArgmin,
  BilevelImplicit}`, `SVaiterLib.Probability.{UniformAvg, IndexedScheme}` — Taylor bounds for Lipschitz derivatives,
  inverses of coercive operators, partial gradients and Hessian blocks on `E × X`, the argmin map of a parametric
  strongly convex function (implicit function theorem), the adjoint solution and value function of a bilevel
  problem, uniform averages and stochastic iterations driven by uniform indices (namespace `SVaiterLib`).
-/
