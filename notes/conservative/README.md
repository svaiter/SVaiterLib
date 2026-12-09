# Conservative set valued fields (Bolte–Pauwels, arXiv:1909.10300v4)

J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and
deep learning*, Math. Program. 188 (2021) 19–51, arXiv:1909.10300v4 (2020-04-09). Not a paper of S. Vaiter: it is
integrated in SVaiterLib (modules `SVaiterLib/Conservative/`, namespace `SVaiterLib.Conservative`), with no paper
repository and no explorer page. The arXiv licence is the non-exclusive distribution licence: the TeX is not
vendored.

## Setting

* `ℝ^p` is replaced by any finite-dimensional real inner product space `E`; matrices by `E →L[ℝ] F`.
* Conservative mappings (`IsConservativeMappingFor`) need no inner product: their domain is any real normed space.
* Outside the paper: the selection Jacobian of a continuous selection of finitely many `C¹` maps (Bolte–Pauwels,
  NeurIPS 2020) is conservative, without semialgebraicity (`Conservative/Selection`,
  `isConservativeMappingFor_selectionJacobian`).
* Primary definition: `IsConservativeFieldFor D f`, the chain rule along absolutely continuous curves (Lemma 2),
  with the standing assumptions (closed graph, nonempty compact values) and local boundedness. The paper's
  integral definitions (Definitions 1–2) are `IsConservativeField`, `IsPotential`; they are proved equivalent.

## Correspondence

All names are in namespace `SVaiterLib.Conservative` unless written in full. "Primary definition" =
`IsConservativeFieldFor`. Paper numbering of arXiv:1909.10300v4 (theorem-like environments share one counter per kind).

| paper | Lean | fidelity |
|---|---|---|
| §2 Clarke subgradient | `SVaiterLib.clarkeGrad`; `SVaiterLib.clarkeGrad_eq_clarkeGradSubdiff` (= Clarke's definition via `clarkeDirDeriv`), `SVaiterLib.clarkeGrad_eq_convexHull_limGradAvoid` (Clarke Thm 2.5.1) | exact |
| Lemma 1 (th:integrability) | `aestronglyMeasurable_supportMax`, `intervalIntegrable_supportMax` | exact |
| Definition 1 (def:conservative) | `IsConservativeField` | clarified (local boundedness, O1) |
| Remark 1 (rem:min) | `IsConservativeField.integral_supportMin_eq_zero`, `.ae_supportMax_eq_supportMin` | generalized (any path) |
| Remark 2 (rem:aumannIntegral) | `IsConservativeFieldFor.sub_eq_integral_inner`, `IsConservativeField.integral_inner_eq_zero` | partial (one direction; any selection) |
| Definition 2 (def:conservativeMapForF) | `IsPotential` | clarified (O1) |
| Remark 3(a),(d),(e) | `IsConservativeField.integral_supportMax_eq`, `IsPotential.locallyLipschitz`, `IsConservativeField.mono`, `.convexHull`, `IsConservativeFieldFor.mono`, `.convexHull` | clarified (O1) |
| Lemma 2 (lem:chainRuleAC) | `isPotential_iff_forall_chainRuleAlong`, `isConservativeFieldFor_iff_isPotential`, `isConservativeField_iff_exists_isConservativeFieldFor` | exact |
| Theorem 1 (t:Rade) | `IsConservativeFieldFor.ae_eq_gradient_volume` (also any Haar measure, with differentiability) | exact |
| Corollary 1 (cor:clarkeMinimal) | `IsConservativeFieldFor.clarkeGrad_minimal` | exact |
| Proposition 2 (t:fermat) + remark | `IsConservativeFieldFor.zero_mem_convexHull_of_isLocalExtr`, `absField_convexHull_needed` | exact |
| Definition 4 (path differentiability) | `IsPathDifferentiable` | exact |
| Corollary 3 (cor:clarkeCharacterization) | `isPathDifferentiable_tfae`, `IsConservativeFieldFor.of_clarkeGrad` (Valadier) | exact (O7) |
| Corollary 4 (integrability) | `exists_sub_eq_const_of_clarkeGrad_subset` | exact |
| Proposition 3 (i)–(iii) | `isPathDifferentiable_of_convexOn`, `_of_concaveOn`, `_of_isClarkeRegularAt`, `_of_neg_isClarkeRegularAt`, `_of_isProxRegularAt`, `_of_neg_isProxRegularAt` | generalized (locally Lipschitz) |
| Proposition 3 (iv) | `isPathDifferentiable_of_definable`, `isConservativeFieldFor_clarkeGrad_of_definable` | exact |
| Example end of §3.2 | `isConservativeFieldFor_exoticField` | exact |
| Definition 5 (def:DIjacobian) | `IsConservativeMappingFor` | exact |
| Remark 4, Lemma 3 | `IsConservativeFieldFor.isConservativeMappingFor`, `isConservativeMappingFor_rowAggregate` | exact |
| Lemma 4 (lem:projRowJacobian) | `IsConservativeMappingFor.chainRuleAlong_rowField`, `.isConservativeFieldFor_rowField_of` | corrected (O3) |
| Theorem 1 (t:Rade), Jacobian form | `IsConservativeMappingFor.ae_eq_fderiv` (finite-dimensional normed `E`, `F`), `.ae_eq_fderiv_pi` (rows, `E → (ι → ℝ)`) | generalized (conservative mappings) |
| Proposition 3 (iv), Jacobian form | `isConservativeMappingFor_clarkeJacobian_of_definable`, `_of_isSemialgebraicMap`, `_of_rows`; `hasClosedGraph_clarkeJacobian`, `locallyBounded_clarkeJacobian`, `clarkeJacobian_nonempty` (`VariationalAnalysis.clarkeJacobian`) | generalized (maps, row by row) |
| Lemma 5 (lem:compositionJacobian) | `IsConservativeMappingFor.comp` | generalized (O5 typo) |
| Lemma 6 (lem:compositionSubgradient) | `isConservativeFieldFor_outerChainField` | corrected (O4) |
| Corollary 5 (c:sumRule) | `isConservativeFieldFor_sum` | exact |
| §4.1 o-minimal structure | `IsPaperOMinimal`, `isPaperOMinimal_iff` (= `Real.IsOMinimalCollection`), `isPaperOMinimal_semialgebraic` | exact |
| §4.1 stratifications, Whitney (a) | `IsSubmanifold`, `tangentSpace`, `IsStratification`, `HasWhitneyA` (`Tame/Stratification`) | clarified (encoding) |
| Definition 6 (def:projectionFormula) | `HasVariationalStratification` | exact |
| Theorem 3 (th:stratification) | `hasVariationalStratification_clarkeGrad_of_definable`; analytic part `image_starProjection_clarkeGrad`; Whitney stratifications `SVaiterLib.OMinimal.exists_whitneyStratification`, bad-set lemmas `SVaiterLib.OMinimal.whitneyBadSetLemma`, `whitneyBadSetLemmaGraph` | specialized (C¹) |
| Theorem 4 (th:projImpliesChainRule) | `isConservativeFieldFor_of_hasVariationalStratification`, `chainRuleAlong_of_projection` | clarified (O8) |
| Theorem 5 (t:var) | `IsConservativeFieldFor.hasVariationalStratification_of_definable` | specialized (C¹) |
| Theorem 6 (th:morseSard) | `finite_criticalValues` | exact |
| Theorem 7 (th:KLinequality) | `exists_KL` (also `exists_KL_of_norm_le`) | exact |
| Theorem 8 (th:finiteLength) | `finiteLength` | corrected (O11) |
| Algorithms 1–3 | `Program`, `Program.forward`, `Program.reverse` | exact |
| Theorem 9 (l:autodiff) | `Program.isConservativeFieldFor_forwardField`, `.isConservativeFieldFor_backwardField`, `.backwardField_eq_forwardField` | exact |
| Remark after Theorem 9 | `outerChainField_absMax_zero`, `not_convex_remarkSet` | exact |
| Corollary 6 | `Program.ae_eq_gradient_forwardField`, `Program.eval_sub_eq_integral`, `Program.exists_submanifolds_forwardField_eq_gradient` | clarified (O16) |
| Theorem 10 (t:sgd) | `sgd_converges_definable` (abstract: `sgd_converges`), `IsMiniBatchSGD`, `ae_isKushnerClarkNoise_of_bounded_of_log` (Benaïm Prop. 4.4) | corrected (O2, O12) |
| Lemma 7 | `FFNet.program_eval`, `GFFNet.program_eval` | exact |
| Corollary 7 (l:BP) | `FFNet.isConservativeFieldFor_bpField`, `.isConservativeFieldFor_bpEmpLoss`, `.ae_eq_gradient_bpEmpLoss`, `.empLoss_sub_eq_integral`, `FFNet.exists_submanifolds_bpField_eq_gradient`, `GFFNet.isConservativeFieldFor_bpField` | clarified (O14, O16) |
| Corollary 8 | `reluNet_sgd_converges` | corrected (O15) |

## Statement observations

**O1. Local boundedness.** Remark 3(d) asserts that a conservative field (closed graph, nonempty compact values)
is locally bounded, citing [Borwein–Moors, Lemma 3], and deduces that potentials are locally Lipschitz. Closed graph
and compact values do not imply local boundedness, even for conservative fields: on `ℝ²`, `D(x) = {0}` except on
the axis `{(s, 0) : s ≠ 0}`, where `D(s, 0) = {0, (0, 1/s)}`, has closed graph and compact values, every circulation
integral of Definition 1 exists and vanishes, and it is a conservative field for `f = 0` (chain rule: the times
where a curve is on the axis with a nonzero vertical velocity form a null set); it is unbounded near the origin.
On `ℝ`, `D(x) = {1/x}`, `D(0) = {0}` has closed graph and compact values, but its circulation integrals need not
exist. Lemma 2 assumes local boundedness; the Lean definitions include it.

**O2. Step sizes in Theorem 10 (t:sgd).** The hypothesis `α_k = o(1/log k)` does not include `∑ α_k = ∞`, which
the cited stochastic approximation results require (e.g. `α_k = 0` satisfies the stated hypothesis). The
probabilistic model of the mini-batches is described in words only.

**O3. Lemma 4 (lem:projRowJacobian).** Definition 5 puts no topological condition on a conservative mapping, so
its rows need not be conservative fields (which have closed graph and nonempty compact values): on `ℝ`, `F = 0`,
`J(0) = {h ↦ c h : c ∈ [0, 1)}`, `J(x) = {0}` otherwise, is a conservative mapping for `F` (an absolutely
continuous curve has zero velocity at almost every time it spends at `0`), and its row at `0` is `[0, 1)`; with
`J ≡ ∅` the rows are empty. The chain rule for the rows always holds
(`IsConservativeMappingFor.chainRuleAlong_rowField`); the row is a conservative field when `J` is locally bounded
with closed graph and nonempty values (`isConservativeFieldFor_rowField_of`).

**O4. Lemma 6 (lem:compositionSubgradient).** If `D_F` is only a set of matrices whose rows are conservative fields
(rather than the product of its rows, as in Lemma 3), `D_F(x)ᵀ D_g(F(x))` need not be closed: `F = (0, 0)` on `ℝ`,
`D_F(0) = {(a, a) : a ∈ [0, 1)} ∪ {(1, 0), (0, 1)}`, `D_F(x) = {0}` otherwise (rows: `[0, 1]` at `0`), `g(y) = y₁ + y₂`,
`D_g = {(1, 1)}` give `[0, 2)` at `0`. Proved under: `D_F` a conservative mapping, locally bounded with closed graph
and nonempty values (`isConservativeFieldFor_outerChainField`); this covers the product case.

**O5. Typos.** Lemma 5: `J₂ : ℝ^p ⇉ ℝ^{l×m}` should read `ℝ^m ⇉ ℝ^{l×m}`. Lemma 6: `[D_F(γ(t))]_i` should read
`[D_F]_i`. Lemma 2: `D_f(x(t))` should read `D(x(t))`. End of §3.2: "`D(x) = 0` otherwise" means `{0}`.

**O6. Proofs that use more than they state.** Theorem 1's proof uses measurability and integrability that rely on
local boundedness (O1); Measurable selections are not needed (the support functions are semicontinuous). Theorem
10's proof uses that the convex hull of a conservative field is conservative, which needs Carathéodory's theorem and
local boundedness (`isConservativeFieldFor_convexHull`).

**O7. Corollary 3, proof.** "(ii) and (iii) are equivalent by Lemma 2" gives only (iii) ⇒ (ii): that `∂^c f` has
some potential does not by itself make `f` a potential. The real argument is the one given for (ii) ⇒ (i): min = max
a.e. (Remark 1) and Valadier's Proposition 3, proved here directly (`IsConservativeFieldFor.of_clarkeGrad`).

**O8. Theorem 4 (th:projImpliesChainRule) uses much less than stated.** Neither Whitney (a), nor the frontier
condition, nor the manifold structure, nor finiteness is used: a countable cover of `ℝ^p` by sets on which `f` has
local differentiable extensions and the projection formula holds suffices (`chainRuleAlong_of_projection`).

**O9. Theorem 3 (th:stratification).** The projection formula for the Clarke subdifferential uses Whitney (a) of
the stratification of the *graph* of `f` (as in Bolte–Daniilidis–Lewis–Shiota), not of the stratification of
`ℝ^p` stated in Definition 6. Proved given such a stratification (`image_starProjection_clarkeGrad`).

**O10. Theorem 5 (t:var), proof.** (a) From "the max of `‖P_{T_x M} v‖` exceeds `m` on a ball" one needs a stratum
where the selection `H` is continuous before integrating it; the uniform bound needs the function to be stratified
first. (b) "`D − grad f` is convex valued" is unjustified (`D` is not assumed convex) and unused. (c) The exhaustion
produces a definable partition with the projection formula; the final refinement to a Whitney stratification is not
mentioned (it preserves the formula since `P_{T'} P_T = P_{T'}` for `T' ⊆ T`), and the recursion on lower-dimensional
pieces `R` needs `P_{T R} D` to satisfy the chain rule along curves in `R`, which is not argued. The Lean proof
follows the paper's "Alternative proof" remark instead: pulling `D` back through a global graph chart of each
stratum and applying Theorem 1 shows that the set `pfBad M f D` of points where some `v ∈ D x` is not a gradient of
`f` along `M` is definable of lower dimension; being good is monotone under taking subsets, so any refinement
(including the Whitney one) keeps the projection formula. Theorem 5 is stated for `C¹` strata (the theorem claims
`C^r`; the proof does not address higher regularity).

**O11. Theorem 8 (th:finiteLength).** The statement assumes only "`D` a definable conservative field"; the proof
applies Theorem 7 to a potential, which must be definable, and the paper's own Remark (Definability) says a potential
of a definable field need not be definable. The §4.4 heading says "with definable potential function"; the Lean
statement assumes it. The proof's "WLOG convex values" needs that `cl conv D` is again a definable conservative field
(proved); the step `d/dt f(x(t)) = −‖D(x(t))‖²` holds with `‖ẋ(t)‖²`.

**O12. Theorem 10 (t:sgd), model.** With `α_k = 2^{-k}` (positive, `o(1/log k)`), `n = 1`, `f₁ = ⟪a, ·⟫`,
`D₁ = {a}`, `a ≠ 0`: the iterates converge, are bounded, and `crit_J = ∅`, so the conclusion fails without
`∑ α_k = ∞` (O2). "Uniformly random" mini-batches are used only through `E[1_{i∈B_k}/|B_k| | ℱ_k] = 1/n`; with
batches of random size, equal inclusion probabilities do not suffice. `P(B) > 0` is not needed.

**O13. §5, choices for `|·|` at `0`.** `D₆(0) = {0}` or `[0, 1]` with `D₆(x) = {sign x}` elsewhere (after
Algorithm 1, d)) do not have closed graph, hence are not conservative fields; `[0,1]` at `0` is a conservative field
for ReLU, and the implementation choice `relu'(0) = 0` is not one by itself but is an admissible choice in it.

**O14. §5–6, minor.** Corollary 7: "manifolds of dimension at most `d − 1`" should read `p − 1`. Proof of
Theorem 9: "`∂x₁/∂x_{1,…,p} = d₁`" refers to node `p + 1`. Lemma 7 needs nodes with no parents (data). The integral
formulas (intDfSegment) and in Corollary 7 hold for every `v, w` and every selection, with no definability.

**O15. Corollary 8, critical set.** Theorem 10 yields convergence to the critical set of
`D_J = (1/n) conv ∑ BP_{f_i}`, which contains the `BP_J`-critical set (`{0 ∈ (1/n) ∑ BP_{f_i}}`, notation (JBP))
and can be strictly larger. The literal claim fails for general conservative fields in Theorem 10's setting:
`J = |·|` on `ℝ` with the conservative field `{sign w}`, `D(0) = {−1, 1}`: the iterates `w_{k+1} = w_k − α_k d_k`
with `α_k → 0`, `∑ α_k = ∞` converge to `0`, which is `conv D`-critical but `0 ∉ D(0)`. Lean proves Corollary 8 with
`crit_{D_J}` (`reluNet_sgd_converges`).

**O16. Corollaries 6–7, manifolds.** "Finitely many smooth manifolds of dimension at most `p − 1`": proved with
definable, pairwise disjoint C¹ submanifolds whose union is exactly the set where `D_f ≠ {∇f}` or `f` is not
differentiable, by Theorem 1 + dimension theory + cell decomposition (no variational stratification needed). In a
general o-minimal structure "smooth" can only mean `C^k` for a fixed finite `k`.

## Not formalized

* `C^r` strata for `r > 1` (Theorems 3, 5, Corollaries 6–7): only `C¹` cell decompositions are available
  (`OMinimal/Cells`); PaperLib's `exists_cellPartition_smooth_fin` would give `C^k` cells.
* Remark 2, converse direction (zero Aumann integral along loops implies conservativity).
* Corollary 8 for the `BP_J`-critical set itself (see O15; false in general).

## Sources and attribution

* PaperLib (google-deepmind/formal-papers, Apache-2.0): material ported with attribution, file by file.
* lean-OMIN (github.com/tonysf/lean-OMIN): no licence file as of 2026-12-02 (commit 6fb90e5), so no code is copied.
  It is cited in `SVaiterLib/OMinimal/Dimension.lean`, whose dimension argument is compared with it; the Whitney
  (a) bad-set lemma (`OMinimal/BadSetLemma`) follows Kurdyka–Raby / Łoi / van den Dries–Miller 4.8, not lean-OMIN.
