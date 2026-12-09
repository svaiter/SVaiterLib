# Common brief for the Bolte–Pauwels formalization (all agents read this)

Paper: J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4. TeX (read-only, do not copy into the repo):
`/tmp/claude-1000/s/421915023481/scratchpad/src/v4/nonSmoothBackProp.tex`.
Notes and statement observations: `notes/conservative/README.md`.

## Repository and rules (binding)

* Library: `/home/svaiter/code/mypubs/lib` (SVaiterLib, branch `conservative`). Read `/home/svaiter/code/mypubs/CONVENTIONS.md` §3.
* Forbidden everywhere: `sorry`, `admit`, `axiom`, `native_decide`, `@[implemented_by]`, `@[extern]`,
  `set_option debug.*`. No `instance` of an `SVaiterLib.Assumed` class. Never weaken a statement to make it
  provable without saying so in your report.
* `SVaiterLib/Conservative/Basic.lean` holds the definitions (owner: the coordinator). **Do not edit it.** If a
  definition looks wrong or inconvenient, stop and report with a concrete argument.
* `SVaiterLib/PaperLib/**` is ported from DeepMind's PaperLib (Apache-2.0). Reuse it freely. Do not edit it,
  except when a lemma you need is `private`: you may then make it public, and must add a line to that file's
  "Changes:" header comment saying so.
* Only edit the files assigned to you. Other agents work in parallel on other files in the same directory.
* Do NOT run `lake build` on the whole project, and never `lake clean` or `lake update`. Check your file with
  `cd /home/svaiter/code/mypubs/lib && . scripts/env.sh && lake env lean -DautoImplicit=false -DmaxSynthPendingDepth=3 SVaiterLib/Conservative/YourFile.lean`
  (plain `lake env lean` ignores the lakefile options), and finally `lake build <YourModule>` (single module).
  If your file imports another new (non-ported) module, build that one module first:
  `lake build SVaiterLib.Conservative.Basic` (building a single named module is fine).
* Style: Mathlib style, `autoImplicit false`, module docstring with the paper's statement numbers and TeX labels,
  a docstring on every main theorem citing "arXiv:1909.10300v4, Theorem N (label)". Every main result must have
  `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}: check with a temporary `#print axioms` and remove it.
* Namespace `SVaiterLib.Conservative` (or `SVaiterLib` for general analysis files under `SVaiterLib/Analysis/`).

## Setting

* `E` is a finite-dimensional real inner product space (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]`), replacing `ℝ^p`. For §4 (o-minimal), `EuclideanSpace ℝ (Fin p)`.
* Primary definition `IsConservativeFieldFor D f`: locally bounded, closed graph, nonempty compact values,
  `f` locally Lipschitz, chain rule a.e. along every curve absolutely continuous on `[0,1]` (Mathlib's
  `AbsolutelyContinuousOnInterval γ 0 1`), with `deriv`.
* Local boundedness is part of the definitions (observation O1 in the notes).

## Useful existing material

* Mathlib: `AbsolutelyContinuousOnInterval` (+ `.integral_deriv_eq_sub`, `.ae_differentiableAt`,
  `LipschitzOnWith.comp_absolutelyContinuousOnInterval`), Rademacher `LipschitzWith.ae_differentiableAt`,
  `LocallyLipschitz`.
* TauCeti: Kuratowski–Ryll-Nardzewski `TauCeti.exists_measurable_forall_mem`
  (`TauCeti/MeasureTheory/MeasurableSpace/Selection.lean`).
* Ported PaperLib (namespaces unchanged):
  * Clarke: `VariationalAnalysis.clarkeDirDeriv`, `clarkeSubdiff` (dual form), `clarkeGradSubdiff` (Hilbert form,
    `HilbertClarke.lean`), `bouligandJacobian`, `clarkeJacobian`, `clarkeJacobian_eq_clarkeSubdiff`,
    null-set-avoiding `bouligandJacobianAvoid` (private in `ClarkeJacobian.lean`), Fermat rule
    `zero_mem_clarkeGradSubdiff_of_isLocalMin`, closed graph `mem_clarkeGradSubdiff_of_tendsto`, compactness,
    convex case, `IsClarkeRegularAt` (`ClarkeRegularity.lean`), prox-regularity (`ProxRegularity.lean`).
  * ODE: `ODE.IsConservativeField f D` (chain rule along integral-representation curves,
    `Analysis/ODE/DifferentialInclusion.lean`), Marchaud maps, Lyapunov functions, existence for differential
    inclusions (`InclusionLaSalle.lean`), set-valued stochastic approximation
    (`Analysis/ODE/InclusionInvariance/LyapunovConvergence.lean`, `KushnerClark.lean`,
    `Probability/StochasticApproximation/Pseudotrajectory.lean`).
  * O-minimal: `Real.OMinimalStructure` (`Analysis/AnalyticOMinimality/OMinimalStructure/Basic.lean`), semialgebraic
    structure, cell decomposition (`CellDecomposition.lean`, `SmoothCell.lean`, C¹/C² cells), definable choice
    (`DefinableCalculus.lean`), monotonicity, curve selection, `EuclideanDefinable.lean`.
* `lean-OMIN` (github.com/tonysf/lean-OMIN, local clone `/tmp/claude-1000/s/421915023481/scratchpad/ext/omin`) has
  **no licence**: you may read it for mathematical ideas, but never copy its code. Cite it in a docstring when you
  follow one of its arguments.

## Report

End with: the declarations proved (name + one-line statement), anything not proved and why, the fidelity of each
paper statement (exact / clarified / specialized / generalized / corrected / partial), and every statement
observation (a place where the paper's statement or proof is wrong, incomplete or ambiguous), with a precise
argument or counterexample.
