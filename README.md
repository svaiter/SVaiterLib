# SVaiterLib

Shared Lean 4 library of the [formalized preprints of Samuel Vaiter](https://github.com/svaiter/mypubs),
built on [Mathlib](https://github.com/leanprover-community/mathlib4) and
[TauCeti](https://github.com/TauCetiProject/TauCeti). Each paper is a separate repository pinning a tag of this
library; the rules they follow are in [CONVENTIONS.md](https://github.com/svaiter/mypubs/blob/main/CONVENTIONS.md).

Fully auto-formalized, without human intervention on the Lean code: Lean checks the proofs, not that the statements
say what they should. Read the statements and the registry below before relying on them.

## Assumed literature results

A paper often uses a published result that is not (yet) proved in Lean. Such a result is **never an axiom**: it is a
`Prop` class in namespace `SVaiterLib.Assumed`, and every theorem that uses it carries the binder
(`[Assumed.FinitenessTheorem]`) in its signature. A false axiom would make everything provable; a false hypothesis
only makes the theorems that carry it vacuous, visibly.

| class | result | status | proof |
|---|---|---|---|
| `Assumed.TarskiSeidenberg` | Tarski–Seidenberg, projection form | **proved** | TauCeti (cylindrical algebraic decomposition) |
| `Assumed.FinitenessTheorem` | closed semialgebraic sets are finite unions of basic closed sets | **proved** | `SVaiterLib/Semialgebraic/Finiteness` |
| `Assumed.PolynomialGrowth` | polynomial growth of semialgebraic functions bounded on bounded sets (**corrected** statement) | **proved** | `SVaiterLib/Semialgebraic/Growth` |

* [`assumed.yaml`](assumed.yaml) is the registry: citation, literature statement, fidelity, corrected statement,
  status. Citations marked `locator_checked: false` have not been checked against the source itself.
* `SVaiterLib/Assumed/<Name>.lean` states the class; `SVaiterLib/Assumed/Proofs/<Name>.lean` proves it, as an
  instance. No instance exists anywhere else. `import SVaiterLib.Assumed` brings the classes without any instance.
* `lake exe assumed` extracts, from Lean, which assumed results a declaration takes as hypotheses and uses, which
  proved instances discharge them, and its axioms:

  ```sh
  lake exe assumed --list --import SVaiterLib
  lake exe assumed --import SVaiterLib SVaiterLib.Assumed.instFinitenessTheorem
  ```

## Contents

* `SVaiterLib/Semialgebraic` (namespace `Semialgebraic`), on TauCeti's `TauCeti.IsSemialgebraic`:
  polynomial growth (`Semialgebraic.exists_polynomial_growth`), a Łojasiewicz inequality with polynomial weight
  (`Semialgebraic.exists_lojasiewicz`), the finiteness theorem for closed and open semialgebraic sets
  (`Semialgebraic.exists_eq_iUnion_iInter_nonneg`, `Semialgebraic.exists_eq_iUnion_iInter_pos`).
  This was the `Semialgebraic` repository; its development notes are in `notes/semialgebraic/`.
* `SVaiterLib/OnlineLearning` (namespace `OnlineLearning`): probability vectors and softmax on a finite type, with
  concentration on the argmax set (`OnlineLearning.softmax_argmax_concentration`) and the `|η|`-Lipschitz bound
  (`OnlineLearning.lipschitzWith_softmax_smul`); expert aggregation, regret and the EWA regret bound
  (`OnlineLearning.ewa_regret_le`, `OnlineLearning.ewa_regret_le_opt`).
* `SVaiterLib/Probability` (namespace `SVaiterLib.Probability`): two-sided Hoeffding with a finite union bound
  (`SVaiterLib.Probability.measureReal_exists_abs_sum_sub_integral_ge_le`), independence of functions of disjoint
  blocks of coordinates under `infinitePi` (`SVaiterLib.Probability.iIndepFun_of_dependsOn_blocks`), conditioning
  on the past in `infinitePi` over `ℕ` (`SVaiterLib.Probability.integral_prod_eval_of_dependsOnLT`).
  Both come from the formalization of [jaffard2026chani](https://github.com/svaiter/jaffard2026chani).
* `SVaiterLib/Matrix`, `SVaiterLib/Analysis`, `SVaiterLib/Optimization`, `SVaiterLib/Order` (namespace
  `SVaiterLib`), for vectors `ι → ℝ` and `Matrix`:
  `ℓ^r` norms `vnorm`, `l1`, `l2` and the induced `(r, s)` operator norm `opNorm` with its characterizations
  (`Matrix/Norms`); the Moore–Penrose inverse `pinv` at matrix level (`Matrix/Pinv`, from TauCeti); range/kernel
  duality and the dot-product orthogonal complement `dotOrth` (`Matrix/Orthogonal`); `U (UᵀΦᵀΦU)⁻¹ Uᵀ` as the
  inverse of `ΦᵀΦ` on a subspace (`Matrix/Galerkin`); attainment, convexity and Lipschitz bounds for
  `infDist` to a subspace (`Analysis/InfDist`); minimizers of coercive functions on a subspace
  (`Analysis/Existence`); signs and the `ℓ¹` subdifferential (`Optimization/Sign`); first-order conditions for
  `½ xᵀQx − bᵀx + λ‖Bx‖₁` on a subspace, `SVaiterLib.isMinOn_iff_exists_subgrad` (`Optimization/FirstOrder`);
  consecutive elements of a `Finset` (`Order/Consecutive`).
  They come from the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust).
* Smooth bilevel optimization and uniform sampling (namespace `SVaiterLib`, `SVaiterLib.Probability`): quadratic
  Taylor bound for a Lipschitz derivative (`Analysis/LipschitzDeriv`); inverses of coercive operators
  (`Analysis/CoerciveOperator`); partial gradients and Hessian blocks on `E × X`, `SVaiterLib.partialGrad₁`,
  `SVaiterLib.partialHess₁₁`, … with Lipschitz bounds and commutation with finite averages
  (`Analysis/PartialDeriv`); the argmin map of a parametric strongly convex function, `SVaiterLib.argminMap`,
  Lipschitz and differentiable by the implicit function theorem (`Optimization/ParametricArgmin`); the adjoint
  solution `SVaiterLib.bilevelAdjoint` and the value function `SVaiterLib.bilevelValue` of a bilevel problem with
  their gradient and smoothness constants (`Optimization/BilevelImplicit`); uniform averages
  `SVaiterLib.Probability.avg` (Jensen, variance, tower property; bridge to Mathlib's `𝔼`) and stochastic
  iterations driven by uniformly drawn indices, `SVaiterLib.Probability.IndexedScheme`
  (`Probability/UniformAvg`, `Probability/IndexedScheme`).
  They come from the formalization of [dagreou2022bilevel](https://github.com/svaiter/dagreou2022bilevel).
* `SVaiterLib/Conservative` (namespace `SVaiterLib.Conservative`): conservative set-valued fields and conservative
  mappings, a formalization of J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation,
  stochastic gradient method and deep learning* (arXiv:1909.10300v4), including the Clarke subdifferential
  (`SVaiterLib.clarkeGrad`, `Analysis/Clarke`), the a.e. gradient theorem (also for conservative Jacobians,
  `Conservative/Jacobian`), Clarke Jacobians of definable and semialgebraic maps (`Conservative/ClarkeJacobian`),
  selection Jacobians (`Conservative/Selection`), calculus rules, path-differentiable
  and definable functions, variational stratifications (Theorems 3 and 5), Morse–Sard, KL and finite length for
  definable conservative fields, automatic differentiation and backpropagation, and mini-batch SGD convergence.
  Correspondence table and statement observations in `notes/conservative/`.
* `SVaiterLib/OMinimal` (namespace `SVaiterLib.OMinimal`): o-minimal dimension, `C¹` cell decompositions as
  submanifolds, definable tangent projections, the Whitney (a) bad-set lemma and Whitney `C¹` stratifications
  adapted to finitely many definable sets and to a definable continuous function
  (`SVaiterLib.OMinimal.exists_whitneyStratification`).
* `SVaiterLib/PaperLib` (original namespaces): modules ported from PaperLib
  ([google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), Apache-2.0) with attribution
  in each file header (o-minimal structures and cell decomposition, Clarke subdifferential and Jacobians).

## Build

Requires `uv` (for the registry check). Lean `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`, TauCeti `d91980bd` (pinned in `lakefile.toml`).

```sh
scripts/setup.sh     # once: Mathlib oleans, mappings of TauCeti's olean cache
. scripts/env.sh     # in every shell: lets Lake fetch TauCeti modules instead of compiling them
lake build
scripts/check.sh     # build, forbidden tokens, registry <-> Lean, axioms of the proofs
```

## License

[Apache-2.0](LICENSE).
