import SVaiterLib.Analysis.PartialDeriv
import SVaiterLib.Analysis.CoerciveOperator
import TauCeti.Analysis.Convex.Strong

/-!
# The minimizer of a parametric strongly convex function

For `G : E × X → ℝ` (finite-dimensional real inner product spaces) such that `z ↦ G(z, x)` is `μ`-strongly
convex for every `x`:

* first-order inequality, strong monotonicity of `∇₁ G(·, x)` and `μ`-coercivity of `∇²₁₁ G`
  (`partialGrad₁_first_order`, `partialGrad₁_strongMono`, `partialHess₁₁_coercive`);
* `argminMap G x`: a minimizer of `G(·, x)` (junk value `0` if none), and, under
  `ParametricStrongConvex G μ L₁ L₂` (`G` of class `C²`, `μ`-strongly convex in `z`, `∇G` and `∇²G` Lipschitz
  with constants `L₁`, `L₂` for the max norm of `E × X`):
  * existence and characterization: `argminMap G x` minimizes `G(·, x)` and is the unique zero of
    `∇₁ G(·, x)` (`argminMap_isMin`, `partialGrad₁_argminMap`, `eq_argminMap_of_partialGrad₁`);
  * `argminMap G` is `L₁/μ`-Lipschitz (`norm_argminMap_sub_le`);
  * the **implicit function theorem**: `argminMap G` is differentiable with derivative
    `argminDeriv G x = -[∇²₁₁ G]⁻¹ ∇²₁₂ G` at `(argminMap G x, x)` (`hasFDerivAt_argminMap`), of norm at most
    `L₁/μ`, Lipschitz with an explicit constant (`norm_argminDeriv_sub_le`), and the quadratic Taylor bound
    (`norm_argminMap_taylor_le`);
  * the inverse Hessian `[∇²₁₁ G]⁻¹` (`Ring.inverse`): bounds and symmetry.

Originally developed for the formalization of M. Dagréou et al., arXiv:2201.13409v4
(https://github.com/svaiter/dagreou2022bilevel).
-/

open scoped InnerProductSpace RealInnerProductSpace Topology
open Filter Set Metric

namespace SVaiterLib

noncomputable section

set_option linter.unusedSectionVars false

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-! ## Strong convexity in the first variable -/

section StrongConvexity

variable {f : E × X → ℝ} {μ : ℝ} {x : X}

/-- First-order inequality: `f(z', x) ≥ f(z, x) + ⟪∇₁ f(z, x), z' - z⟫ + μ/2 ‖z' - z‖²` when `f(·, x)` is
`μ`-strongly convex. -/
theorem partialGrad₁_first_order (hf : Differentiable ℝ f) (hc : StrongConvexOn univ μ (fun z : E => f (z, x)))
    (z z' : E) : f (z, x) + ⟪partialGrad₁ f z x, z' - z⟫ + μ / 2 * ‖z' - z‖ ^ 2 ≤ f (z', x) := by
  have := hc.add_add_le_of_hasFDerivWithinAt (mem_univ z) (mem_univ z')
    (hasFDerivAt_partial_left hf z x).hasFDerivWithinAt
  simpa [InnerProductSpace.toDual_apply_apply] using this

/-- Strong monotonicity of `∇₁ f(·, x)` when `f(·, x)` is `μ`-strongly convex. -/
theorem partialGrad₁_strongMono (hf : Differentiable ℝ f) (hc : StrongConvexOn univ μ (fun z : E => f (z, x)))
    (z z' : E) : μ * ‖z - z'‖ ^ 2 ≤ ⟪partialGrad₁ f z x - partialGrad₁ f z' x, z - z'⟫ := by
  have h1 := partialGrad₁_first_order hf hc z z'
  have h2 := partialGrad₁_first_order hf hc z' z
  rw [inner_sub_left]
  have e1 : ⟪partialGrad₁ f z x, z' - z⟫ = -⟪partialGrad₁ f z x, z - z'⟫ := by
    rw [← inner_neg_right, neg_sub]
  have e2 : ‖z' - z‖ = ‖z - z'‖ := norm_sub_rev _ _
  rw [e1, e2] at h1
  linarith

/-- `∇²₁₁ f(z, x)` is `μ`-coercive when `f` is `C²` and `f(·, x)` is `μ`-strongly convex. -/
theorem partialHess₁₁_coercive (hf : ContDiff ℝ 2 f) (hc : StrongConvexOn univ μ (fun z : E => f (z, x)))
    (z v : E) : μ * ‖v‖ ^ 2 ≤ ⟪partialHess₁₁ f z x v, v⟫ := by
  have hd : HasDerivAt (fun t : ℝ => partialGrad₁ f (z + t • v) x) (partialHess₁₁ f z x v) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hh : HasFDerivAt (fun z' => partialGrad₁ f z' x) (partialHess₁₁ f z x) (z + (0 : ℝ) • v) := by
      simpa using hasFDerivAt_partialGrad₁_left hf z x
    exact hh.comp_hasDerivAt (0 : ℝ) hpath
  have hlim : Tendsto (fun t : ℝ =>
      ⟪t⁻¹ • (partialGrad₁ f (z + (0 + t) • v) x - partialGrad₁ f (z + (0 : ℝ) • v) x), v⟫)
      (𝓝[≠] 0) (𝓝 ⟪partialHess₁₁ f z x v, v⟫) :=
    ((continuous_id.inner continuous_const).tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hd)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hm := partialGrad₁_strongMono (hf.differentiable (by norm_num)) hc (z + t • v) z
  simp only [zero_add, zero_smul, add_zero, add_sub_cancel_left, inner_smul_left, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hm ⊢
  simp only [RCLike.conj_to_real]
  have htt : 0 < t ^ 2 := by positivity
  have : μ * ‖v‖ ^ 2 * t ^ 2 ≤ t * ⟪partialGrad₁ f (z + t • v) x - partialGrad₁ f z x, v⟫ := by nlinarith
  have key : t⁻¹ * ⟪partialGrad₁ f (z + t • v) x - partialGrad₁ f z x, v⟫
      = (t * ⟪partialGrad₁ f (z + t • v) x - partialGrad₁ f z x, v⟫) / t ^ 2 := by
    field_simp
  rw [key, le_div_iff₀ htt]
  linarith

end StrongConvexity

/-! ## The argmin map -/

/-- The standing assumptions on a parametric strongly convex function `G : E × X → ℝ`: `G` is `C²`,
`z ↦ G(z, x)` is `μ`-strongly convex for every `x` (with `μ > 0`), and `∇G`, `∇²G` are Lipschitz with constants
`L1`, `L2` (for the max norm of `E × X`). -/
structure ParametricStrongConvex (G : E × X → ℝ) (μ : ℝ) (L1 L2 : NNReal) : Prop where
  contDiff : ContDiff ℝ 2 G
  strongConvex : ∀ x : X, StrongConvexOn Set.univ μ (fun z : E => G (z, x))
  mu_pos : 0 < μ
  lip1 : LipschitzWith L1 (iteratedFDeriv ℝ 1 G)
  lip2 : LipschitzWith L2 (iteratedFDeriv ℝ 2 G)

open Classical in
/-- `argminMap G x`: a minimizer of `G(·, x)` (unique under strong convexity); junk value `0` when `G(·, x)`
has no minimizer. -/
def argminMap (G : E × X → ℝ) (x : X) : E :=
  if h : ∃ z, ∀ z', G (z, x) ≤ G (z', x) then h.choose else 0

/-- `‖(g x, x) - (g x', x')‖ ≤ (1 + K) ‖x - x'‖` whenever `g` is `K`-Lipschitz (max norm on `E × X`). -/
theorem norm_graph_sub_le {g : X → E} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x x' : X, ‖g x - g x'‖ ≤ K * ‖x - x'‖)
    (x x' : X) : ‖(g x, x) - (g x', x')‖ ≤ (1 + K) * ‖x - x'‖ := by
  rw [Prod.mk_sub_mk, norm_prod_le_iff]
  have := norm_nonneg (x - x')
  constructor
  · nlinarith [hK x x']
  · nlinarith

namespace ParametricStrongConvex

variable {G : E × X → ℝ} {μ : ℝ} {L1 L2 : NNReal} (hG : ParametricStrongConvex G μ L1 L2)
include hG

/-- `G` is differentiable. -/
theorem differentiable : Differentiable ℝ G :=
  hG.contDiff.differentiable (by norm_num)

/-- First-order inequality: `G(z', x) ≥ G(z, x) + ⟪∇₁G(z, x), z' - z⟫ + μ/2 ‖z' - z‖²`. -/
theorem first_order (z z' : E) (x : X) :
    G (z, x) + ⟪partialGrad₁ G z x, z' - z⟫ + μ / 2 * ‖z' - z‖ ^ 2 ≤ G (z', x) :=
  partialGrad₁_first_order hG.differentiable (hG.strongConvex x) z z'

/-- Strong monotonicity of `∇₁G(·, x)`. -/
theorem strongMono (x : X) (z z' : E) :
    μ * ‖z - z'‖ ^ 2 ≤ ⟪partialGrad₁ G z x - partialGrad₁ G z' x, z - z'⟫ :=
  partialGrad₁_strongMono hG.differentiable (hG.strongConvex x) z z'

/-- `∇²₁₁G(z, x)` is `μ`-coercive. -/
theorem partialHess₁₁_coercive (z : E) (x : X) (v : E) :
    μ * ‖v‖ ^ 2 ≤ ⟪partialHess₁₁ G z x v, v⟫ :=
  SVaiterLib.partialHess₁₁_coercive hG.contDiff (hG.strongConvex x) z v

/-- `μ ≤ L1` when `E` is nontrivial (`∇₁G(·, x)` is `L1`-Lipschitz and `μ`-strongly monotone). -/
theorem mu_le [Nontrivial E] : μ ≤ L1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := hG.strongMono (0 : X) v 0
  have h2 := real_inner_le_norm (partialGrad₁ G v 0 - partialGrad₁ G 0 0) (v - 0)
  have h3 := norm_partialGrad₁_sub_left_le hG.lip1 v 0 (0 : X)
  have hpos : 0 < ‖v - 0‖ := by simpa using hv
  have h4 : ‖partialGrad₁ G v 0 - partialGrad₁ G 0 0‖ * ‖v - 0‖ ≤ L1 * ‖v - 0‖ * ‖v - 0‖ :=
    mul_le_mul_of_nonneg_right h3 hpos.le
  have : μ * ‖v - 0‖ ^ 2 ≤ L1 * ‖v - 0‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-! ### Existence and characterization -/

/-- `G(·, x)` has a minimizer. -/
theorem exists_min (x : X) : ∃ z, ∀ z', G (z, x) ≤ G (z', x) := by
  set g : E → ℝ := fun z => G (z, x) with hg
  have hcont : Continuous g := hG.differentiable.continuous.comp (continuous_id.prodMk continuous_const)
  set c := partialGrad₁ G 0 x
  set R := 2 * ‖c‖ / μ
  have hR : 0 ≤ R := by have := hG.mu_pos; positivity
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR⟩ hcont.continuousOn
  refine ⟨z0, fun z' => ?_⟩
  by_cases hz' : z' ∈ closedBall (0 : E) R
  · exact hmin hz'
  · have h0 : g z0 ≤ g 0 := hmin (mem_closedBall_self hR)
    have hfo := hG.first_order 0 z' x
    simp only [sub_zero] at hfo
    have hlt : R < ‖z'‖ := by simpa using hz'
    have hc : ⟪c, z'⟫ ≥ -(‖c‖ * ‖z'‖) := by
      have := abs_real_inner_le_norm c z'
      linarith [neg_abs_le ⟪c, z'⟫]
    have hμ := hG.mu_pos
    have hR' : 2 * ‖c‖ < μ * ‖z'‖ := by
      have := (div_lt_iff₀ hμ).1 hlt
      linarith
    have hpos : 0 ≤ μ / 2 * ‖z'‖ ^ 2 - ‖c‖ * ‖z'‖ := by
      have : μ / 2 * ‖z'‖ ^ 2 - ‖c‖ * ‖z'‖ = ‖z'‖ * (μ * ‖z'‖ - 2 * ‖c‖) / 2 := by ring
      rw [this]
      have : 0 ≤ ‖z'‖ := norm_nonneg _
      have : 0 ≤ μ * ‖z'‖ - 2 * ‖c‖ := by linarith
      positivity
    show g z0 ≤ g z'
    simp only [hg] at h0 ⊢
    linarith

/-- `argminMap G x` minimizes `G(·, x)`. -/
theorem argminMap_isMin (x : X) (z' : E) : G (argminMap G x, x) ≤ G (z', x) := by
  have h := hG.exists_min x
  unfold argminMap
  simp only [h, ↓reduceDIte]
  exact h.choose_spec z'

/-- `∇₁G(argminMap G x, x) = 0`. -/
theorem partialGrad₁_argminMap (x : X) : partialGrad₁ G (argminMap G x) x = 0 := by
  have hmin : IsLocalMin (fun z => G (z, x)) (argminMap G x) :=
    Filter.Eventually.of_forall fun z' => hG.argminMap_isMin x z'
  have := hmin.hasFDerivAt_eq_zero (hasFDerivAt_partial_left hG.differentiable (argminMap G x) x)
  exact (InnerProductSpace.toDual ℝ E).map_eq_zero_iff.1 this

/-- A zero of `∇₁G(·, x)` is `argminMap G x`. -/
theorem eq_argminMap_of_partialGrad₁ {z : E} {x : X} (h : partialGrad₁ G z x = 0) : z = argminMap G x := by
  have hm := hG.strongMono x z (argminMap G x)
  rw [h, hG.partialGrad₁_argminMap, sub_self, inner_zero_left] at hm
  have hμ := hG.mu_pos
  have : ‖z - argminMap G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖z - argminMap G x‖]
  have : ‖z - argminMap G x‖ = 0 := by nlinarith [norm_nonneg (z - argminMap G x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- A minimizer of `G(·, x)` is `argminMap G x`. -/
theorem eq_argminMap_of_isMin {z : E} {x : X} (h : ∀ z', G (z, x) ≤ G (z', x)) : z = argminMap G x := by
  refine hG.eq_argminMap_of_partialGrad₁ ?_
  have hmin : IsLocalMin (fun z => G (z, x)) z := Filter.Eventually.of_forall h
  have := hmin.hasFDerivAt_eq_zero (hasFDerivAt_partial_left hG.differentiable z x)
  exact (InnerProductSpace.toDual ℝ E).map_eq_zero_iff.1 this

/-! ### Lipschitz continuity -/

/-- `argminMap G` is `L1/μ`-Lipschitz. -/
theorem norm_argminMap_sub_le (x x' : X) :
    ‖argminMap G x - argminMap G x'‖ ≤ L1 / μ * ‖x - x'‖ := by
  set a := argminMap G x
  set b := argminMap G x'
  have hμ := hG.mu_pos
  have hm := hG.strongMono x' a b
  have hb : partialGrad₁ G b x' = 0 := hG.partialGrad₁_argminMap x'
  have ha : partialGrad₁ G a x = 0 := hG.partialGrad₁_argminMap x
  have e : partialGrad₁ G a x' - partialGrad₁ G b x' = partialGrad₁ G a x' - partialGrad₁ G a x := by
    rw [ha, hb]
  rw [e] at hm
  have h1 := real_inner_le_norm (partialGrad₁ G a x' - partialGrad₁ G a x) (a - b)
  have h2 := norm_partialGrad₁_sub_right_le hG.lip1 a x' x
  rw [norm_sub_rev x' x] at h2
  have h3 : μ * ‖a - b‖ ^ 2 ≤ L1 * ‖x - x'‖ * ‖a - b‖ :=
    hm.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
  rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h0 | hpos
  · rw [← h0]; have : 0 ≤ ‖x - x'‖ := norm_nonneg _; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    nlinarith

/-- `argminMap G` is `K`-Lipschitz for every `K ≥ L1/μ`. -/
theorem norm_argminMap_sub_le_of_le {K : ℝ} (hK : L1 / μ ≤ K) (x x' : X) :
    ‖argminMap G x - argminMap G x'‖ ≤ K * ‖x - x'‖ :=
  (hG.norm_argminMap_sub_le x x').trans (by gcongr)

/-- `‖(argminMap G x, x) - (argminMap G x', x')‖ ≤ (1 + K) ‖x - x'‖` for every `K ≥ L1/μ`. -/
theorem norm_argminGraph_sub_le {K : ℝ} (hK : L1 / μ ≤ K) (x x' : X) :
    ‖(argminMap G x, x) - (argminMap G x', x')‖ ≤ (1 + K) * ‖x - x'‖ :=
  norm_graph_sub_le (le_trans (by have := hG.mu_pos; positivity) hK) (hG.norm_argminMap_sub_le_of_le hK) x x'

/-! ### The inverse Hessian -/

/-- `∇²₁₁G(z, x)` is invertible. -/
theorem isUnit_partialHess₁₁ (z : E) (x : X) : IsUnit (partialHess₁₁ G z x) :=
  coercive_isUnit hG.mu_pos (hG.partialHess₁₁_coercive z x)

/-- `‖[∇²₁₁G(z, x)]⁻¹‖ ≤ 1/μ`. -/
theorem norm_inverse_partialHess₁₁_le (z : E) (x : X) :
    ‖Ring.inverse (partialHess₁₁ G z x)‖ ≤ 1 / μ :=
  norm_inverse_le_of_coercive hG.mu_pos (hG.partialHess₁₁_coercive z x)

/-- `(z, x) ↦ [∇²₁₁G(z, x)]⁻¹` is `L2/μ²`-Lipschitz. -/
theorem norm_inverse_partialHess₁₁_sub_le (z z' : E) (x x' : X) :
    ‖Ring.inverse (partialHess₁₁ G z x) - Ring.inverse (partialHess₁₁ G z' x')‖
      ≤ 1 / μ ^ 2 * (L2 * ‖(z, x) - (z', x')‖) :=
  (norm_inverse_sub_le_of_coercive hG.mu_pos (hG.partialHess₁₁_coercive z x)
    (hG.partialHess₁₁_coercive z' x')).trans
    (by gcongr; exact norm_partialHess₁₁_sub_le hG.contDiff hG.lip2 z z' x x')

/-- `∇²₁₁G(z, x) ([∇²₁₁G(z, x)]⁻¹ w) = w`. -/
theorem partialHess₁₁_inverse_apply (z : E) (x : X) (w : E) :
    partialHess₁₁ G z x (Ring.inverse (partialHess₁₁ G z x) w) = w :=
  apply_inverse_of_coercive hG.mu_pos (hG.partialHess₁₁_coercive z x) w

/-- `[∇²₁₁G(z, x)]⁻¹ (∇²₁₁G(z, x) w) = w`. -/
theorem inverse_partialHess₁₁_apply (z : E) (x : X) (w : E) :
    Ring.inverse (partialHess₁₁ G z x) (partialHess₁₁ G z x w) = w :=
  inverse_apply_of_coercive hG.mu_pos (hG.partialHess₁₁_coercive z x) w

/-- The inverse Hessian is self-adjoint. -/
theorem inner_inverse_partialHess₁₁_comm (z : E) (x : X) (a b : E) :
    ⟪Ring.inverse (partialHess₁₁ G z x) a, b⟫ = ⟪a, Ring.inverse (partialHess₁₁ G z x) b⟫ :=
  inner_inverse_comm_of_coercive hG.mu_pos (hG.partialHess₁₁_coercive z x)
    (partialHess₁₁_symm hG.contDiff z x) a b

end ParametricStrongConvex

/-! ### Differentiability of the argmin map -/

/-- The derivative of the argmin map (implicit function theorem): `-[∇²₁₁G]⁻¹ ∇²₁₂G` at
`(argminMap G x, x)`. -/
def argminDeriv (G : E × X → ℝ) (x : X) : X →L[ℝ] E :=
  -((Ring.inverse (partialHess₁₁ G (argminMap G x) x)).comp (partialHess₁₂ G (argminMap G x) x))

/-- The derivative of `x ↦ (argminMap G x, x)`. -/
def argminGraphDeriv (G : E × X → ℝ) (x : X) : X →L[ℝ] E × X :=
  (argminDeriv G x).prod (ContinuousLinearMap.id ℝ X)

/-- The derivatives of `x ↦ (argminMap G x, x)` differ as those of `argminMap G`. -/
theorem norm_argminGraphDeriv_sub_le (G : E × X → ℝ) (x y : X) :
    ‖argminGraphDeriv G x - argminGraphDeriv G y‖ ≤ ‖argminDeriv G x - argminDeriv G y‖ := by
  have e : argminGraphDeriv G x - argminGraphDeriv G y = (argminDeriv G x - argminDeriv G y).prod 0 := by
    ext k <;> simp [argminGraphDeriv]
  rw [e, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  simp

namespace ParametricStrongConvex

variable {G : E × X → ℝ} {μ : ℝ} {L1 L2 : NNReal} (hG : ParametricStrongConvex G μ L1 L2)
include hG

/-- **Implicit function theorem** for the argmin map: `argminMap G` is differentiable with derivative
`argminDeriv G x = -[∇²₁₁G]⁻¹ ∇²₁₂G`, with the explicit quadratic remainder
`‖z*(x + k) - z*(x) - dz*(x) k‖ ≤ 1/μ (L2/2 (1 + L1/μ)²) ‖k‖²`. -/
theorem hasFDerivAt_argminMap (x : X) : HasFDerivAt (argminMap G) (argminDeriv G x) x := by
  have hμ := hG.mu_pos
  refine hasFDerivAt_of_norm_sub_le_sq (C := 1 / μ * (L2 / 2 * (1 + L1 / μ) ^ 2)) fun k => ?_
  set z0 := argminMap G x
  set z1 := argminMap G (x + k)
  set B := Ring.inverse (partialHess₁₁ G z0 x)
  -- Taylor expansion of `∇₁G` between `(z0, x)` and `(z1, x + k)`
  have hT := norm_sub_sub_fderiv_le (f := fun q : E × X => partialGrad₁ G q.1 q.2)
    (f' := partialGrad₁Deriv G) (L := L2)
    (fun p => hasFDerivAt_partialGrad₁ hG.contDiff p)
    (fun p q => norm_partialGrad₁Deriv_sub_le hG.lip2 p q) (z0, x) (z1, x + k)
  have e1 : partialGrad₁ G z1 (x + k) = 0 := hG.partialGrad₁_argminMap _
  have e0 : partialGrad₁ G z0 x = 0 := hG.partialGrad₁_argminMap _
  simp only [e1, e0, sub_zero, zero_sub, norm_neg, Prod.mk_sub_mk, add_sub_cancel_left] at hT
  rw [partialGrad₁Deriv_apply_prod hG.contDiff] at hT
  -- size of the increment
  have hpair : ‖(z1 - z0, k)‖ ≤ (1 + L1 / μ) * ‖k‖ := by
    have := hG.norm_argminGraph_sub_le le_rfl (x + k) x
    simpa [Prod.mk_sub_mk] using this
  have hT' : ‖partialHess₁₁ G z0 x (z1 - z0) + partialHess₁₂ G z0 x k‖
      ≤ L2 / 2 * ((1 + L1 / μ) ^ 2 * ‖k‖ ^ 2) := by
    refine hT.trans ?_
    rw [← mul_pow]
    gcongr
  have e : z1 - z0 - argminDeriv G x k = B (partialHess₁₁ G z0 x (z1 - z0) + partialHess₁₂ G z0 x k) := by
    rw [map_add, hG.inverse_partialHess₁₁_apply]
    simp [argminDeriv, B, z0]
  rw [e]
  calc ‖B (partialHess₁₁ G z0 x (z1 - z0) + partialHess₁₂ G z0 x k)‖
      ≤ ‖B‖ * ‖partialHess₁₁ G z0 x (z1 - z0) + partialHess₁₂ G z0 x k‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 / μ * (L2 / 2 * ((1 + L1 / μ) ^ 2 * ‖k‖ ^ 2)) := by
        gcongr
        exact hG.norm_inverse_partialHess₁₁_le z0 x
    _ = 1 / μ * (L2 / 2 * (1 + L1 / μ) ^ 2) * ‖k‖ ^ 2 := by ring

/-- `argminMap G` is differentiable. -/
theorem differentiable_argminMap : Differentiable ℝ (argminMap G : X → E) :=
  fun x => (hG.hasFDerivAt_argminMap x).differentiableAt

/-- The derivative of `argminMap G` is `argminDeriv G`. -/
theorem fderiv_argminMap (x : X) : fderiv ℝ (argminMap G) x = argminDeriv G x :=
  (hG.hasFDerivAt_argminMap x).fderiv

/-- `‖argminDeriv G x‖ ≤ L1/μ`. -/
theorem norm_argminDeriv_le (x : X) : ‖argminDeriv G x‖ ≤ L1 / μ := by
  rw [argminDeriv, norm_neg]
  calc _ ≤ ‖Ring.inverse (partialHess₁₁ G (argminMap G x) x)‖ * ‖partialHess₁₂ G (argminMap G x) x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 / μ * L1 := mul_le_mul (hG.norm_inverse_partialHess₁₁_le _ _)
        (norm_partialHess₁₂_le hG.lip1 _ _) (norm_nonneg _) (by have := hG.mu_pos; positivity)
    _ = L1 / μ := by ring

/-- The derivative of the argmin map is Lipschitz, with constant `L2 (1 + K)/μ + L1 L2 (1 + K)/μ²` for any
`K ≥ L1/μ`. -/
theorem norm_argminDeriv_sub_le {K : ℝ} (hK : L1 / μ ≤ K) (x x' : X) :
    ‖argminDeriv G x - argminDeriv G x'‖ ≤ (L2 * (1 + K) / μ + L1 * L2 * (1 + K) / μ ^ 2) * ‖x - x'‖ := by
  have hμ := hG.mu_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hp := hG.norm_argminGraph_sub_le hK x x'
  rw [argminDeriv, argminDeriv, neg_sub_neg, norm_sub_rev]
  refine (norm_comp_sub_comp_le _ _ _ _).trans ?_
  have h1 := hG.norm_inverse_partialHess₁₁_sub_le (argminMap G x) (argminMap G x') x x'
  have h2 := norm_partialHess₁₂_le hG.lip1 (argminMap G x) x
  have h3 := hG.norm_inverse_partialHess₁₁_le (argminMap G x') x'
  have h4 := norm_partialHess₁₂_sub_le hG.contDiff hG.lip2 (argminMap G x) (argminMap G x') x x'
  have hd := norm_nonneg (x - x')
  calc _ ≤ 1 / μ ^ 2 * (L2 * ((1 + K) * ‖x - x'‖)) * L1 + 1 / μ * (L2 * ((1 + K) * ‖x - x'‖)) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h4.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- Quadratic Taylor bound for the argmin map, given a Lipschitz constant `L` of its derivative. -/
theorem norm_argminMap_taylor_le {L : ℝ} (hL : ∀ x x' : X, ‖argminDeriv G x - argminDeriv G x'‖ ≤ L * ‖x - x'‖)
    (x x' : X) :
    ‖argminMap G x' - argminMap G x - fderiv ℝ (argminMap G) x (x' - x)‖ ≤ L / 2 * ‖x' - x‖ ^ 2 := by
  rw [hG.fderiv_argminMap]
  exact norm_sub_sub_fderiv_le (fun p => hG.hasFDerivAt_argminMap p) hL x x'

/-- `x ↦ (argminMap G x, x)` has derivative `argminGraphDeriv G x`. -/
theorem hasFDerivAt_argminGraph (x : X) :
    HasFDerivAt (fun y => (argminMap G y, y)) (argminGraphDeriv G x) x :=
  (hG.hasFDerivAt_argminMap x).prodMk (hasFDerivAt_id x)

/-- `‖d/dx (argminMap G x, x)‖ ≤ 1 + K` for any `K ≥ L1/μ`. -/
theorem norm_argminGraphDeriv_le {K : ℝ} (hK : L1 / μ ≤ K) (x : X) : ‖argminGraphDeriv G x‖ ≤ 1 + K := by
  rw [argminGraphDeriv, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le ?_ ?_
  · have := hG.norm_argminDeriv_le x
    have : (0 : ℝ) ≤ 1 := zero_le_one
    linarith
  · have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)
    have : 0 ≤ K := le_trans (by have := hG.mu_pos; positivity) hK
    linarith

end ParametricStrongConvex

end

end SVaiterLib
