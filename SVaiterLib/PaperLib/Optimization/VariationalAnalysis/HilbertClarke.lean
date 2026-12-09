/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/HilbertClarke.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/HilbertClarke.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Geometry.Euclidean.FedererReach
public import SVaiterLib.PaperLib.Optimization.Conic.ProperCone
public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Hilbert-Space Clarke Generalized Gradients, Normal Cones, and Conic Distance

Hilbert-space first-order nonsmooth calculus, Clarke strong convexity and concavity, convex and
Clarke normal cones, constrained nonsmooth optimality via exact distance penalization, and
differentiability of the squared distance to closed convex sets and proper cones:

1. **Hilbert-space Clarke generalized gradients**: `clarkeGradSubdiff`, closedness, convexity,
   Lipschitz bounds, nonemptiness, finite-dimensional compactness, support duality, calculus rules
   (negation, scaling, smooth/C¹ singletons, weak*-compact sum inclusion, exact smooth sum, Fermat
   rules), graph closedness, convex agreement, and Hilbert-space Lebourg mean value theorem.
2. **Clarke strong convexity and concavity**: `IsClarkeStronglyConvexOn`,
   `IsClarkeStronglyConcaveOn`, strong monotonicity, and equivalence with `StrongConvexOn`,
   `StrongConcaveOn`, and convexity of $x \mapsto f(x) - \frac{\mu}{2}\|x\|^2$ on open convex sets.
3. **Convex and Clarke normal cones**: `convexNormalCone`, `clarkeTangentCone`, `clarkeNormalCone`,
   Federer agreement, graph closedness, $L^2$ product factorization, projection characterization,
   exact-penalization constrained optimality, and convex equality `N_C(S, x) = N_S(x)`.
4. **Squared distance to closed convex sets and proper cones**: `halfInfDistSq`, normal-cone
   residual membership, convexity, Hilbert-space Fréchet gradient, and proper-cone specialization
   with `1`-Lipschitz gradient `K.polar.proj` and value $\frac{1}{2}\|P_{K^\circ}(z)\|^2$.
5. **Nontrivial witnesses**: quadratic `[Nontrivial H]` witnesses separating
   `IsClarkeStronglyConvexOn` and `IsClarkeStronglyConcaveOn`.

## Main declarations

- `VariationalAnalysis.clarkeGradSubdiff`, `VariationalAnalysis.isClosed_clarkeGradSubdiff`,
  `VariationalAnalysis.convex_clarkeGradSubdiff`,
  `VariationalAnalysis.IsLocallyLipschitzWithAt.nonempty_clarkeGradSubdiff`,
  `VariationalAnalysis.IsLocallyLipschitzWithAt.isCompact_clarkeGradSubdiff`,
  `VariationalAnalysis.IsLocallyLipschitzWithAt.clarkeDirDeriv_eq_sSup_inner`,
  `VariationalAnalysis.clarkeGradSubdiff_add_subset`,
  `VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt`,
  `VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto`,
  `VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn`,
  `VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq`.
- `VariationalAnalysis.IsClarkeStronglyConvexOn`,
  `VariationalAnalysis.IsClarkeStronglyConcaveOn`,
  `VariationalAnalysis.IsClarkeStronglyConvexOn.inner_sub_le`,
  `VariationalAnalysis.strongConvexOn_iff_isClarkeStronglyConvexOn`,
  `VariationalAnalysis.isClarkeStronglyConvexOn_iff_convexOn_sub_sq`,
  `VariationalAnalysis.strongConvexOn_iff_monotone_clarkeGradSubdiff`,
  `VariationalAnalysis.strongConcaveOn_iff_isClarkeStronglyConcaveOn`.
- `VariationalAnalysis.convexNormalCone`,
  `VariationalAnalysis.convexNormalCone_eq_federerNormalCone`,
  `VariationalAnalysis.convexNormalCone_closed_graph`,
  `VariationalAnalysis.convexNormalCone_prodLp`,
  `VariationalAnalysis.mem_convexNormalCone_iff_proj_eq`,
  `VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn`,
  `VariationalAnalysis.isMinOn_iff_exists_neg_mem_convexNormalCone`,
  `VariationalAnalysis.clarkeTangentCone`, `VariationalAnalysis.clarkeNormalCone`,
  `VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone`.
- `VariationalAnalysis.halfInfDistSq`,
  `VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj`,
  `VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex`,
  `VariationalAnalysis.convexOn_halfInfDistSq_of_isClosed_convex`,
  `VariationalAnalysis.halfInfDistSq_properCone_eq_half_norm_polar_proj_sq`,
  `VariationalAnalysis.hasGradientAt_halfInfDistSq_properCone`,
  `VariationalAnalysis.lipschitzWith_one_grad_halfInfDistSq_properCone`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by
    have h1 := DFunLike.congr_fun hxy (x - y)
    simp only [innerSL_apply_apply] at h1; rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma ereal_limsup_le_of_eventually_le' {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    have hmem : (y, z) ∈ Metric.ball (x, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

private lemma hasStrictFDerivAt_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) (x : H) :
    HasStrictFDerivAt (fun z : H ↦ (μ / 2) * ‖z‖ ^ 2) (innerSL ℝ (μ • x)) x := by
  convert (hasStrictFDerivAt_norm_sq x).const_mul (μ / 2) using 1
  ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

private lemma sub_convexCombo_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (hab : a + b = 1) (x y : E) : x - (a • x + b • y) = b • (x - y) := by
  have hx : x = (a + b) • x := by rw [hab, one_smul]
  calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [← hx]
    _ = b • (x - y) := by rw [add_smul, smul_sub]; abel

private lemma sub_convexCombo_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (hab : a + b = 1) (x y : E) : y - (a • x + b • y) = a • (y - x) := by
  rw [add_comm (a • x)]; exact sub_convexCombo_left (add_comm a b ▸ hab) y x

private lemma isLocallyLipschitzWithAt_infDist {E : Type*} [NormedAddCommGroup E] (S : Set E)
    (x : E) : IsLocallyLipschitzWithAt 1 (fun z : E ↦ Metric.infDist z S) x :=
  ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, dist_eq_norm, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩

/-! ### Hilbert-Space Clarke Generalized Gradient -/

section InnerProductClarke

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert-space Clarke generalized gradient `∂_C^H f(x) = {g | innerSL ℝ g ∈ ∂_C f(x)}`. -/
def clarkeGradSubdiff (f : H → ℝ) (x : H) : Set H := {g : H | innerSL ℝ g ∈ clarkeSubdiff f x}

/-- Definitional unfolding of `VariationalAnalysis.clarkeGradSubdiff`. -/
theorem clarkeGradSubdiff_def (f : H → ℝ) (x : H) :
    clarkeGradSubdiff f x = {g : H | innerSL ℝ g ∈ clarkeSubdiff f x} := rfl

/-- Membership characterization for `VariationalAnalysis.clarkeGradSubdiff`. -/
@[simp, grind =] theorem mem_clarkeGradSubdiff_iff {f : H → ℝ} {x g : H} :
    g ∈ clarkeGradSubdiff f x ↔ innerSL ℝ g ∈ clarkeSubdiff f x := Iff.rfl

/-- Directional inner-product characterization of `VariationalAnalysis.clarkeGradSubdiff`. -/
theorem mem_clarkeGradSubdiff_iff_forall_inner_le {f : H → ℝ} {x g : H} :
    g ∈ clarkeGradSubdiff f x ↔ ∀ v : H, (⟪g, v⟫_ℝ : EReal) ≤ clarkeDirDeriv f x v := Iff.rfl

/-- Preimage identity relating `clarkeGradSubdiff` and `clarkeSubdiff` via `innerSL ℝ`. -/
theorem clarkeGradSubdiff_eq_preimage_clarkeSubdiff (f : H → ℝ) (x : H) :
    clarkeGradSubdiff f x = (innerSL ℝ) ⁻¹' clarkeSubdiff f x := rfl

/-- At every point `x : H`, `clarkeGradSubdiff f x` is norm-closed in `H`. -/
theorem isClosed_clarkeGradSubdiff (f : H → ℝ) (x : H) : IsClosed (clarkeGradSubdiff f x) :=
  (isClosed_clarkeSubdiff f x).preimage (innerSL ℝ).continuous

/-- At every point `x : H`, `clarkeGradSubdiff f x` is convex. -/
theorem convex_clarkeGradSubdiff (f : H → ℝ) (x : H) : Convex ℝ (clarkeGradSubdiff f x) :=
  (convex_clarkeSubdiff f x).linear_preimage (innerSL ℝ).toLinearMap

/-- Norm bound: `IsLocallyLipschitzWithAt K f x` implies `‖g‖ ≤ K` for `g ∈ clarkeGradSubdiff f x`.
-/
theorem IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeGradSubdiff {K : ℝ} {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzWithAt K f x) {g : H} (hg : g ∈ clarkeGradSubdiff f x) : ‖g‖ ≤ K := by
  simpa only [innerSL_apply_norm] using hf.norm_le_of_mem_clarkeSubdiff hg

/-- In finite dimension, `clarkeGradSubdiff f x` is compact under `IsLocallyLipschitzWithAt K f x`.
-/
theorem IsLocallyLipschitzWithAt.isCompact_clarkeGradSubdiff [FiniteDimensional ℝ H]
    {K : ℝ} {f : H → ℝ} {x : H} (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (clarkeGradSubdiff f x) :=
  (isCompact_closedBall (0 : H) K).of_isClosed_subset (isClosed_clarkeGradSubdiff f x) fun _ hg ↦
    by simpa [Metric.mem_closedBall, dist_zero_right] using hf.norm_le_of_mem_clarkeGradSubdiff hg

/-- Symmetric negation rule: `clarkeGradSubdiff (-f) x = -clarkeGradSubdiff f x`. -/
theorem clarkeGradSubdiff_neg (f : H → ℝ) (x : H) :
    clarkeGradSubdiff (-f) x = -clarkeGradSubdiff f x := by
  ext g; rw [Set.mem_neg, mem_clarkeGradSubdiff_iff, mem_clarkeGradSubdiff_iff, clarkeSubdiff_neg,
    Set.mem_neg, map_neg]

/-- The Hilbert-space Clarke generalized gradient of the zero function is `{0}`. -/
@[simp] theorem clarkeGradSubdiff_zero (x : H) : clarkeGradSubdiff (0 : H → ℝ) x = {0} := by
  ext g; rw [mem_clarkeGradSubdiff_iff, clarkeSubdiff_zero, Set.mem_singleton_iff,
    Set.mem_singleton_iff, ← map_zero (innerSL ℝ)]; exact innerSL_injective.eq_iff

/-- The Hilbert-space Clarke generalized gradient of any constant function is `{0}`. -/
@[simp] theorem clarkeGradSubdiff_const (c : ℝ) (x : H) :
    clarkeGradSubdiff (fun _ : H ↦ c) x = {0} := by
  have hstrict : HasStrictFDerivAt (fun _ : H ↦ c) (innerSL ℝ (0 : H)) x := by
    rw [map_zero]; exact hasStrictFDerivAt_const c x
  ext g; rw [mem_clarkeGradSubdiff_iff, hstrict.clarkeSubdiff_eq_singleton, Set.mem_singleton_iff,
    Set.mem_singleton_iff]; exact innerSL_injective.eq_iff

/-- If `f` has strict Fréchet derivative `innerSL ℝ g` at `x`, then `clarkeGradSubdiff f x = {g}`.
-/
theorem _root_.HasStrictFDerivAt.clarkeGradSubdiff_eq_singleton {f : H → ℝ} {g x : H}
    (hf : HasStrictFDerivAt f (innerSL ℝ g) x) : clarkeGradSubdiff f x = {g} := by
  ext v; rw [mem_clarkeGradSubdiff_iff, hf.clarkeSubdiff_eq_singleton, Set.mem_singleton_iff,
    Set.mem_singleton_iff]; exact innerSL_injective.eq_iff

/-- If `f` has Fréchet derivative `innerSL ℝ (g y)` eventually near `x` and `g` is continuous at
`x`, then `clarkeGradSubdiff f x = {g x}`. -/
theorem _root_.HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt {f : H → ℝ} {g : H → H}
    {x : H} (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (g y)) y) (hg : ContinuousAt g x) :
    clarkeGradSubdiff f x = {g x} :=
  (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hf
    ((innerSL ℝ).continuous.continuousAt.comp hg)).clarkeGradSubdiff_eq_singleton

/-- Exact sum rule with a strictly differentiable perturbation: `HasStrictFDerivAt h
(innerSL ℝ g) x` implies `clarkeGradSubdiff (f + h) x = clarkeGradSubdiff f x + {g}`. -/
theorem clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt {f h : H → ℝ} {g x : H}
    (hh : HasStrictFDerivAt h (innerSL ℝ g) x) :
    clarkeGradSubdiff (f + h) x = clarkeGradSubdiff f x + {g} := by
  have hlip : IsLocallyLipschitzAt h x := isLocallyLipschitzAt_of_hasStrictFDerivAt hh
  have hdir : ∀ v : H, clarkeDirDeriv (f + h) x v = clarkeDirDeriv f x v + (⟪g, v⟫_ℝ : EReal) := by
    intro v
    have h1 : clarkeDirDeriv (f + h) x v ≤ clarkeDirDeriv f x v + (⟪g, v⟫_ℝ : EReal) := by
      simpa [hh.clarkeDirDeriv_eq v] using clarkeDirDeriv_add_le (f := f) (g := h) (.inr hlip) v
    have h2 : clarkeDirDeriv f x v ≤ clarkeDirDeriv (f + h) x v + ((-⟪g, v⟫_ℝ : ℝ) : EReal) := by
      have hsub := clarkeDirDeriv_add_le (f := f + h) (g := -h) (.inr hlip.neg) v
      rw [add_neg_cancel_right, hh.neg.clarkeDirDeriv_eq v] at hsub; simpa using hsub
    have h3 : clarkeDirDeriv f x v + (⟪g, v⟫_ℝ : EReal) ≤ clarkeDirDeriv (f + h) x v := by
      have := add_le_add h2 (le_rfl : (⟪g, v⟫_ℝ : EReal) ≤ _)
      rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at this
    exact le_antisymm h1 h3
  ext u; rw [Set.mem_add, mem_clarkeGradSubdiff_iff_forall_inner_le]
  constructor
  · intro hu; refine ⟨u - g, fun v ↦ ?_, g, rfl, sub_add_cancel u g⟩
    have hv := hu v; rw [hdir v] at hv
    have hsub : (⟪u - g, v⟫_ℝ : EReal) = (⟪u, v⟫_ℝ : EReal) + ((-⟪g, v⟫_ℝ : ℝ) : EReal) := by
      rw [inner_sub_left, ← EReal.coe_add, sub_eq_add_neg]
    rw [innerSL_apply_apply, hsub]
    calc (⟪u, v⟫_ℝ : EReal) + ((-⟪g, v⟫_ℝ : ℝ) : EReal)
        ≤ (clarkeDirDeriv f x v + (⟪g, v⟫_ℝ : EReal)) + ((-⟪g, v⟫_ℝ : ℝ) : EReal) :=
          add_le_add hv le_rfl
      _ = clarkeDirDeriv f x v := by
          rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  · rintro ⟨w, hw, _, rfl, rfl⟩ v
    rw [hdir v, inner_add_left, EReal.coe_add]; exact add_le_add (hw v) le_rfl

/-- Clarke Fermat rule at a local minimizer: `IsLocalMin f x → 0 ∈ clarkeGradSubdiff f x`. -/
theorem zero_mem_clarkeGradSubdiff_of_isLocalMin {f : H → ℝ} {x : H} (hmin : IsLocalMin f x) :
    (0 : H) ∈ clarkeGradSubdiff f x := by
  rw [mem_clarkeGradSubdiff_iff, map_zero]; exact zero_mem_clarkeSubdiff_of_isLocalMin hmin

/-- Clarke Fermat rule at a local maximizer: `IsLocalMax f x → 0 ∈ clarkeGradSubdiff f x`. -/
theorem zero_mem_clarkeGradSubdiff_of_isLocalMax {f : H → ℝ} {x : H} (hmax : IsLocalMax f x) :
    (0 : H) ∈ clarkeGradSubdiff f x := by
  rw [mem_clarkeGradSubdiff_iff, map_zero]; exact zero_mem_clarkeSubdiff_of_isLocalMax hmax

/-- Clarke Fermat rule at any local extremum: `IsLocalExtr f x → 0 ∈ clarkeGradSubdiff f x`. -/
theorem zero_mem_clarkeGradSubdiff_of_isLocalExtr {f : H → ℝ} {x : H} (hextr : IsLocalExtr f x) :
    (0 : H) ∈ clarkeGradSubdiff f x :=
  hextr.elim zero_mem_clarkeGradSubdiff_of_isLocalMin zero_mem_clarkeGradSubdiff_of_isLocalMax

/-- Closed-graph (upper semicontinuity) property of `clarkeGradSubdiff`: if `f` is locally
Lipschitz at `x`, `u k → x`, `g k → g₀`, and `g k ∈ clarkeGradSubdiff f (u k)` eventually along a
nontrivial filter `l`, then `g₀ ∈ clarkeGradSubdiff f x`. -/
theorem mem_clarkeGradSubdiff_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : H → ℝ}
    {u g : ι → H} {x g₀ : H} (hf : IsLocallyLipschitzAt f x) (hu : Tendsto u l (𝓝 x))
    (hg : Tendsto g l (𝓝 g₀)) (hmem : ∀ᶠ k in l, g k ∈ clarkeGradSubdiff f (u k)) :
    g₀ ∈ clarkeGradSubdiff f x := by
  obtain ⟨K, hK⟩ := hf; rw [mem_clarkeGradSubdiff_iff_forall_inner_le]; intro v
  rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r : ℝ := (clarkeDirDeriv f x v).toReal
  have hlt : clarkeDirDeriv f x v < ((r + ε : ℝ) : EReal) := by
    rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]; linarith
  have hev : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) < ((r + ε : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hP
  have hle_ev : ∀ᶠ k in l, ⟪g k, v⟫_ℝ ≤ r + ε := by
    filter_upwards [hu.eventually (Metric.ball_mem_nhds x (half_pos hδ)), hmem] with k huk hgk
    have hsub : Metric.ball (u k) (δ / 2) ⊆ Metric.ball x δ := fun y hy ↦ by
      rw [Metric.mem_ball]
      exact (dist_triangle y (u k) x).trans_lt ((add_lt_add hy huk).trans_eq (add_halves δ))
    have hdir_le : clarkeDirDeriv f (u k) v ≤ ((r + ε : ℝ) : EReal) := by
      rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le' ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (u k) (half_pos hδ)) hQ] with p ⟨h1, h2⟩
      exact (hPQ (hball (hsub h1)) h2).le
    exact EReal.coe_le_coe_iff.1 ((hgk v).trans hdir_le)
  exact le_of_tendsto ((continuous_id.inner continuous_const).tendsto g₀ |>.comp hg) hle_ev

/-- Convex subdifferential agreement: for convex `f : H → ℝ` continuous at `x`,
`clarkeGradSubdiff f x = {g : H | ∀ y, f x + ⟪g, y - x⟫_ℝ ≤ f y}`. -/
theorem clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn {f : H → ℝ} {x : H}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    clarkeGradSubdiff f x = {g : H | ∀ y : H, f x + ⟪g, y - x⟫_ℝ ≤ f y} := by
  ext g; rw [mem_clarkeGradSubdiff_iff, clarkeSubdiff_eq_subdifferential_of_convexOn hf hcont,
    TauCeti.mem_subdifferential_coe_iff]; rfl

private lemma isCompact_toWeakDual_clarkeSubdiff {K : ℝ} {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
  have hsub : StrongDual.toWeakDual '' clarkeSubdiff f x ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) K := by
    rintro _ ⟨ξ, hξ, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hf.norm_le_of_mem_clarkeSubdiff hξ
  have hcl : IsClosed (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
    have heq : StrongDual.toWeakDual '' clarkeSubdiff f x =
        ⋂ v : H, {ξ : WeakDual ℝ H | (ξ v : EReal) ≤ clarkeDirDeriv f x v} := by
      ext ξ; simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, mem_clarkeSubdiff_iff]
      exact ⟨fun ⟨_, hη, h⟩ v ↦ h ▸ hη v, fun h ↦ ⟨WeakDual.toStrongDual ξ, h, rfl⟩⟩
    rw [heq]; exact isClosed_iInter fun v ↦
      isClosed_le (continuous_coe_real_ereal.comp (WeakDual.eval_continuous v)) continuous_const
  exact (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := H) 0 K).of_isClosed_subset hcl hsub

end InnerProductClarke

section HilbertClarke

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Attained Hilbert-space directional support witness under `IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.exists_mem_clarkeGradSubdiff_inner_eq {K : ℝ} {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzWithAt K f x) (v : H) :
    ∃ g ∈ clarkeGradSubdiff f x, (⟪g, v⟫_ℝ : EReal) = clarkeDirDeriv f x v := by
  obtain ⟨ξ, hξ, heq⟩ := hf.exists_mem_clarkeSubdiff_apply_eq v
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ξ, by rwa [mem_clarkeGradSubdiff_iff,
    innerSL_toDual_symm], ?_⟩
  change (innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) v : EReal) = _
  rwa [innerSL_toDual_symm]

/-- Under `IsLocallyLipschitzWithAt K f x` in a Hilbert space, `clarkeGradSubdiff f x` is nonempty.
-/
theorem IsLocallyLipschitzWithAt.nonempty_clarkeGradSubdiff {K : ℝ} {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzWithAt K f x) : (clarkeGradSubdiff f x).Nonempty :=
  let ⟨g, hg, _⟩ := hf.exists_mem_clarkeGradSubdiff_inner_eq 0; ⟨g, hg⟩

/-- Under `IsLocallyLipschitzAt f x` in a Hilbert space, `clarkeGradSubdiff f x` is nonempty. -/
theorem IsLocallyLipschitzAt.nonempty_clarkeGradSubdiff {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) : (clarkeGradSubdiff f x).Nonempty :=
  let ⟨_, hK⟩ := hf; hK.nonempty_clarkeGradSubdiff

/-- Hilbert-space Clarke–Hahn–Banach support formula under `IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.clarkeDirDeriv_eq_sSup_inner {K : ℝ} {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzWithAt K f x) (v : H) :
    (clarkeDirDeriv f x v).toReal = sSup ((fun g : H ↦ ⟪g, v⟫_ℝ) '' clarkeGradSubdiff f x) := by
  symm
  refine IsGreatest.csSup_eq ⟨?_, fun _ ⟨g, hg, h⟩ ↦ h ▸
    EReal.coe_le_coe_iff.1 ((hg v).trans_eq (hf.coe_toReal_clarkeDirDeriv v).symm)⟩
  obtain ⟨g₀, hg₀, heq⟩ := hf.exists_mem_clarkeGradSubdiff_inner_eq v
  exact ⟨g₀, hg₀, by rw [← heq, EReal.toReal_coe]⟩

/-- Exact scalar multiplication rule: `clarkeGradSubdiff (c • f) x = c • clarkeGradSubdiff f x`. -/
theorem clarkeGradSubdiff_smul {f : H → ℝ} {x : H} (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    clarkeGradSubdiff (c • f) x = c • clarkeGradSubdiff f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, clarkeGradSubdiff_zero, Set.zero_smul_set hf.nonempty_clarkeGradSubdiff]; rfl
  · ext g; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc, mem_clarkeGradSubdiff_iff,
      mem_clarkeGradSubdiff_iff, clarkeSubdiff_smul hf c, Set.mem_smul_set_iff_inv_smul_mem₀ hc,
      map_smul]

/-- Hilbert-space Clarke sum inclusion for locally Lipschitz `f, h` at `x`. -/
theorem clarkeGradSubdiff_add_subset {f h : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) (hh : IsLocallyLipschitzAt h x) :
    clarkeGradSubdiff (f + h) x ⊆ clarkeGradSubdiff f x + clarkeGradSubdiff h x := by
  obtain ⟨Kf, hKf⟩ := hf; obtain ⟨Kh, hKh⟩ := hh
  have hconv : Convex ℝ (clarkeGradSubdiff f x + clarkeGradSubdiff h x) :=
    (convex_clarkeGradSubdiff f x).add (convex_clarkeGradSubdiff h x)
  have hclosed : IsClosed (clarkeGradSubdiff f x + clarkeGradSubdiff h x) := by
    set Wf : Set (WeakDual ℝ H) := StrongDual.toWeakDual '' clarkeSubdiff f x
    set Wh : Set (WeakDual ℝ H) := StrongDual.toWeakDual '' clarkeSubdiff h x
    have hcomp : IsCompact (Wf + Wh) := by
      have himg : Wf + Wh = (fun p : WeakDual ℝ H × WeakDual ℝ H ↦ p.1 + p.2) '' (Wf ×ˢ Wh) := by
        ext z; simp [Set.mem_add]
      rw [himg]; exact ((isCompact_toWeakDual_clarkeSubdiff hKf).prod
        (isCompact_toWeakDual_clarkeSubdiff hKh)).image continuous_add
    let φ : H → WeakDual ℝ H := fun g ↦ StrongDual.toWeakDual (innerSL ℝ g)
    have hpre : clarkeGradSubdiff f x + clarkeGradSubdiff h x = φ ⁻¹' (Wf + Wh) := by
      ext g; simp only [Set.mem_add, Set.mem_preimage, Wf, Wh, Set.mem_image, φ]
      refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨StrongDual.toWeakDual (innerSL ℝ a), ⟨_, ha, rfl⟩,
        StrongDual.toWeakDual (innerSL ℝ b), ⟨_, hb, rfl⟩, by rw [← h, map_add, map_add]⟩,
        fun ⟨_, ⟨ξ₁, hξ₁, rfl⟩, _, ⟨ξ₂, hξ₂, rfl⟩, hsum⟩ ↦
          ⟨(InnerProductSpace.toDual ℝ H).symm ξ₁, by rwa [mem_clarkeGradSubdiff_iff,
            innerSL_toDual_symm], (InnerProductSpace.toDual ℝ H).symm ξ₂, by
            rwa [mem_clarkeGradSubdiff_iff, innerSL_toDual_symm], innerSL_injective <| by
              rw [map_add, innerSL_toDual_symm, innerSL_toDual_symm]
              exact StrongDual.toWeakDual.injective (by simpa [map_add] using hsum)⟩⟩
    rw [hpre]
    exact hcomp.isClosed.preimage
      (NormedSpace.Dual.toWeakDual_continuous.comp (innerSL ℝ).continuous)
  intro g hg; by_contra hg_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hg_notMem
  let v : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ z : H, L z = ⟪z, v⟫_ℝ := fun z ↦ by
    rw [real_inner_comm]; exact (DFunLike.congr_fun (innerSL_toDual_symm L) z).symm
  obtain ⟨a, ha, ha_eq⟩ := hKf.exists_mem_clarkeGradSubdiff_inner_eq v
  obtain ⟨b, hb, hb_eq⟩ := hKh.exists_mem_clarkeGradSubdiff_inner_eq v
  have hab_lt : ⟪a, v⟫_ℝ + ⟪b, v⟫_ℝ < ⟪g, v⟫_ℝ := by
    have h1 := hL_lt (a + b) (Set.add_mem_add ha hb)
    rw [hL_eq, inner_add_left] at h1; rw [hL_eq] at hu_lt; linarith
  have hg_le : ⟪g, v⟫_ℝ ≤ (clarkeDirDeriv (f + h) x v).toReal :=
    EReal.coe_le_coe_iff.1 ((hg v).trans_eq ((hKf.add hKh).coe_toReal_clarkeDirDeriv v).symm)
  have hsum_le := toReal_clarkeDirDeriv_add_le_add hKf.isLocallyLipschitzAt
    hKh.isLocallyLipschitzAt v
  have ha_r : ⟪a, v⟫_ℝ = (clarkeDirDeriv f x v).toReal := by rw [← ha_eq, EReal.toReal_coe]
  have hb_r : ⟪b, v⟫_ℝ = (clarkeDirDeriv h x v).toReal := by rw [← hb_eq, EReal.toReal_coe]
  linarith

/-- **Hilbert-space Lebourg mean value theorem**: if `x ≠ y` and `f` is locally Lipschitz along
`segment ℝ x y`, then `∃ z ∈ openSegment ℝ x y, ∃ g ∈ clarkeGradSubdiff f z,
f y - f x = ⟪g, y - x⟫_ℝ`. -/
theorem exists_mem_openSegment_inner_clarkeGradSubdiff_eq {f : H → ℝ} {x y : H} (hxy : x ≠ y)
    (hf : ∀ z ∈ segment ℝ x y, IsLocallyLipschitzAt f z) :
    ∃ z ∈ openSegment ℝ x y, ∃ g ∈ clarkeGradSubdiff f z, f y - f x = ⟪g, y - x⟫_ℝ := by
  obtain ⟨z, hz, ξ, hξ, heq⟩ := exists_mem_openSegment_clarkeSubdiff_eq hxy hf
  refine ⟨z, hz, (InnerProductSpace.toDual ℝ H).symm ξ, by rwa [mem_clarkeGradSubdiff_iff,
    innerSL_toDual_symm], ?_⟩
  change f y - f x = innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) (y - x)
  rwa [innerSL_toDual_symm]

end HilbertClarke

/-! ### Clarke Strong Convexity and Concavity -/

section ClarkeStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Clarke `μ`-strong convexity of `f : H → ℝ` on `S : Set H`: every `g ∈ clarkeGradSubdiff f x`
at `x ∈ S` satisfies `f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `y ∈ S`. -/
def IsClarkeStronglyConvexOn (S : Set H) (μ : ℝ) (f : H → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ g ∈ clarkeGradSubdiff f x,
    f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y

/-- Definitional unfolding of `VariationalAnalysis.IsClarkeStronglyConvexOn`. -/
theorem isClarkeStronglyConvexOn_def (S : Set H) (μ : ℝ) (f : H → ℝ) :
    IsClarkeStronglyConvexOn S μ f ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ g ∈ clarkeGradSubdiff f x,
      f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsClarkeStronglyConvexOn`. -/
@[simp, grind =] theorem isClarkeStronglyConvexOn_iff {S : Set H} {μ : ℝ} {f : H → ℝ} :
    IsClarkeStronglyConvexOn S μ f ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ g ∈ clarkeGradSubdiff f x,
      f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := Iff.rfl

/-- Clarke `μ`-strong concavity of `f : H → ℝ` on `S : Set H`, defined as
`IsClarkeStronglyConvexOn S μ (-f)`. -/
def IsClarkeStronglyConcaveOn (S : Set H) (μ : ℝ) (f : H → ℝ) : Prop :=
  IsClarkeStronglyConvexOn S μ (-f)

/-- Definitional unfolding of `VariationalAnalysis.IsClarkeStronglyConcaveOn`. -/
theorem isClarkeStronglyConcaveOn_def (S : Set H) (μ : ℝ) (f : H → ℝ) :
    IsClarkeStronglyConcaveOn S μ f ↔ IsClarkeStronglyConvexOn S μ (-f) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsClarkeStronglyConcaveOn`. -/
@[simp, grind =] theorem isClarkeStronglyConcaveOn_iff {S : Set H} {μ : ℝ} {f : H → ℝ} :
    IsClarkeStronglyConcaveOn S μ f ↔ IsClarkeStronglyConvexOn S μ (-f) := Iff.rfl

/-- Explicit subgradient upper-majorant characterization of `IsClarkeStronglyConcaveOn`. -/
theorem isClarkeStronglyConcaveOn_iff_forall {S : Set H} {μ : ℝ} {f : H → ℝ} :
    IsClarkeStronglyConcaveOn S μ f ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ g ∈ clarkeGradSubdiff f x,
      f y ≤ f x + ⟪g, y - x⟫_ℝ - (μ / 2) * ‖y - x‖ ^ 2 := by
  rw [isClarkeStronglyConcaveOn_iff, isClarkeStronglyConvexOn_iff]
  refine ⟨fun h x hx y hy g hg ↦ ?_, fun h x hx y hy g hg ↦ ?_⟩
  · have hng : -g ∈ clarkeGradSubdiff (-f) x := by
      rw [clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]; exact hg
    have hineq := h x hx y hy (-g) hng
    change -f x + ⟪-g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ -f y at hineq
    rw [inner_neg_left] at hineq; linarith
  · rw [clarkeGradSubdiff_neg, Set.mem_neg] at hg
    have hineq := h x hx y hy (-g) hg; rw [inner_neg_left] at hineq
    change -f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ -f y; linarith

/-- Strong monotonicity of Clarke subgradients under `IsClarkeStronglyConvexOn`. -/
theorem IsClarkeStronglyConvexOn.inner_sub_le {S : Set H} {μ : ℝ} {f : H → ℝ}
    (hf : IsClarkeStronglyConvexOn S μ f) {x y gx gy : H} (hx : x ∈ S) (hy : y ∈ S)
    (hgx : gx ∈ clarkeGradSubdiff f x) (hgy : gy ∈ clarkeGradSubdiff f y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ := by
  have h1 := hf x hx y hy gx hgx; have h2 := hf y hy x hx gy hgy
  rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at h1
  rw [inner_sub_left]; linarith

/-- On any convex set `S`, local Lipschitzness on `S` and `IsClarkeStronglyConvexOn S μ f` imply
`StrongConvexOn S μ f`. -/
theorem strongConvexOn_of_isClarkeStronglyConvexOn [CompleteSpace H] {S : Set H}
    (hS : Convex ℝ S) {μ : ℝ} {f : H → ℝ} (hlip : ∀ x ∈ S, IsLocallyLipschitzAt f x)
    (hf : IsClarkeStronglyConvexOn S μ f) : StrongConvexOn S μ f := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y; have hz : z ∈ S := hS hx hy ha hb hab
  obtain ⟨g, hg⟩ := (hlip z hz).nonempty_clarkeGradSubdiff
  have h1 := hf z hz x hx g hg; have h2 := hf z hz y hy g hg
  have hyz : y - z = (-a) • (x - y) := by
    rw [sub_convexCombo_right hab, neg_smul, ← smul_neg, neg_sub]
  rw [sub_convexCombo_left hab, inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at h1
  rw [hyz, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow] at h2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlin : a * (f z + b * ⟪g, x - y⟫_ℝ + μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
      b * (f z + -a * ⟪g, x - y⟫_ℝ + μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
      (a + b) * f z + a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
  rw [hlin, hab, one_mul, mul_one] at hcomb; simp only [smul_eq_mul]; linarith

private lemma clarkeGradSubdiff_le_of_convexOn_open {S : Set H} (hS_open : IsOpen S)
    {φ : H → ℝ} (hφ : ConvexOn ℝ S φ) (hcont : ContinuousOn φ S) {x y g : H}
    (hx : x ∈ S) (hy : y ∈ S) (hg : g ∈ clarkeGradSubdiff φ x) : φ x + ⟪g, y - x⟫_ℝ ≤ φ y := by
  suffices hsub : ⟪g, y - x⟫_ℝ ≤ φ y - φ x by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hval : x + (y - x) = y := add_sub_cancel x y
  have hadd : ContinuousAt (fun z : H ↦ z + (y - x)) x :=
    (continuous_id.add continuous_const).continuousAt
  have hcont_x : ContinuousAt φ x := hcont.continuousAt (hS_open.mem_nhds hx)
  have hcont_y : ContinuousAt (fun z : H ↦ φ (z + (y - x))) x :=
    ContinuousAt.comp (g := φ) (f := fun z : H ↦ z + (y - x))
      (by rw [hval]; exact hcont.continuousAt (hS_open.mem_nhds hy)) hadd
  have hnhds : ∀ᶠ z in 𝓝 x, φ (z + (y - x)) - φ z < φ y - φ x + ε :=
    (hcont_y.sub hcont_x).tendsto.eventually
      (gt_mem_nhds (by change φ (x + (y - x)) - φ x < _; rw [hval]; linarith))
  have hzS : ∀ᶠ z in 𝓝 x, z ∈ S := hS_open.mem_nhds hx
  have hzyS : ∀ᶠ z in 𝓝 x, z + (y - x) ∈ S :=
    hadd.tendsto.eventually (hS_open.mem_nhds (by simpa [hval] using hy))
  have hdir : clarkeDirDeriv φ x (y - x) ≤ ((φ y - φ x + ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le' ?_
    filter_upwards [prod_mem_prod (hnhds.and (hzS.and hzyS)) (Ioo_mem_nhdsGT zero_lt_one)] with
      p ⟨⟨hdiff, hpS, hpyS⟩, ht₀, ht₁⟩
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht₀]
    have hcomb : p.1 + p.2 • (y - x) = (1 - p.2) • p.1 + p.2 • (p.1 + (y - x)) := by
      rw [sub_smul, one_smul, smul_add]; abel
    have hcvx := hφ.2 hpS hpyS (sub_nonneg.2 ht₁.le) ht₀.le (sub_add_cancel 1 p.2)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    linarith [mul_lt_mul_of_pos_left hdiff ht₀]
  exact EReal.coe_le_coe_iff.1 ((hg (y - x)).trans hdir)

/-- On an open convex set `S`, a locally Lipschitz function `f : H → ℝ` satisfies
`StrongConvexOn S μ f` iff `IsClarkeStronglyConvexOn S μ f`. -/
theorem strongConvexOn_iff_isClarkeStronglyConvexOn [CompleteSpace H] {S : Set H}
    (hS_open : IsOpen S) (hS : Convex ℝ S) {μ : ℝ} {f : H → ℝ}
    (hlip : ∀ x ∈ S, IsLocallyLipschitzAt f x) :
    StrongConvexOn S μ f ↔ IsClarkeStronglyConvexOn S μ f := by
  refine ⟨fun hf x hx y hy g hg ↦ ?_, strongConvexOn_of_isClarkeStronglyConvexOn hS hlip⟩
  let q : H → ℝ := fun z ↦ (μ / 2) * ‖z‖ ^ 2; let φ : H → ℝ := fun z ↦ f z - q z
  have hφ_cont : ContinuousOn φ S := fun z hz ↦
    ((hlip z hz).continuousAt.sub
      ((continuous_const.mul (continuous_norm.pow 2)).continuousAt)).continuousWithinAt
  have hadd : φ + q = f := by ext z; change f z - q z + q z = f z; ring
  have hg' : g ∈ clarkeGradSubdiff φ x + {μ • x} := by
    rw [← clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt (hasStrictFDerivAt_half_mul_norm_sq μ x),
      hadd]; exact hg
  obtain ⟨gφ, hgφ, _, rfl, rfl⟩ := Set.mem_add.1 hg'
  have htan := clarkeGradSubdiff_le_of_convexOn_open hS_open
    (strongConvexOn_iff_convex.1 hf) hφ_cont hx hy hgφ
  have hquad : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring
  rw [inner_add_left, real_inner_smul_left, hquad]; linarith

/-- Global equivalence between `StrongConvexOn Set.univ μ f` and
`IsClarkeStronglyConvexOn Set.univ μ f` for locally Lipschitz `f`. -/
theorem strongConvexOn_univ_iff_isClarkeStronglyConvexOn [CompleteSpace H] {μ : ℝ} {f : H → ℝ}
    (hlip : ∀ x : H, IsLocallyLipschitzAt f x) :
    StrongConvexOn Set.univ μ f ↔ IsClarkeStronglyConvexOn Set.univ μ f :=
  strongConvexOn_iff_isClarkeStronglyConvexOn isOpen_univ convex_univ fun x _ ↦ hlip x

/-- On an open convex set `S`, `IsClarkeStronglyConvexOn S μ f` is equivalent to convexity of
`x ↦ f x - (μ / 2) * ‖x‖ ^ 2` on `S`. -/
theorem isClarkeStronglyConvexOn_iff_convexOn_sub_sq [CompleteSpace H] {S : Set H}
    (hS_open : IsOpen S) (hS : Convex ℝ S) {μ : ℝ} {f : H → ℝ}
    (hlip : ∀ x ∈ S, IsLocallyLipschitzAt f x) :
    IsClarkeStronglyConvexOn S μ f ↔ ConvexOn ℝ S (fun x ↦ f x - (μ / 2) * ‖x‖ ^ 2) := by
  rw [← strongConvexOn_iff_isClarkeStronglyConvexOn hS_open hS hlip, strongConvexOn_iff_convex]

/-- Equivalence between `StrongConvexOn S μ f` and `μ`-strong monotonicity of `clarkeGradSubdiff f`
on an open convex set `S`. -/
theorem strongConvexOn_iff_monotone_clarkeGradSubdiff [CompleteSpace H] {S : Set H}
    (hS_open : IsOpen S) (hS : Convex ℝ S) {μ : ℝ} {f : H → ℝ}
    (hlip : ∀ x ∈ S, IsLocallyLipschitzAt f x) :
    StrongConvexOn S μ f ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ gx ∈ clarkeGradSubdiff f x, ∀ gy ∈ clarkeGradSubdiff f y,
        μ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ := by
  refine ⟨fun hf x hx y hy gx hgx gy hgy ↦
    ((strongConvexOn_iff_isClarkeStronglyConvexOn hS_open hS hlip).1 hf).inner_sub_le
      hx hy hgx hgy, fun hmono ↦ ?_⟩
  rw [strongConvexOn_iff_convex]
  let q : H → ℝ := fun z ↦ (μ / 2) * ‖z‖ ^ 2; let φ : H → ℝ := fun z ↦ f z - q z
  have hφ_lip : ∀ z ∈ S, IsLocallyLipschitzAt φ z := fun z hz ↦ by
    have heq : φ = f + -q := by ext w; change f w - q w = f w + -q w; ring
    rw [heq]; exact (hlip z hz).add
      (isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_half_mul_norm_sq μ z)).neg
  have hφ_sub : ∀ z ∈ S, ∀ gφ ∈ clarkeGradSubdiff φ z, gφ + μ • z ∈ clarkeGradSubdiff f z := by
    intro z _ gφ hgφ
    have hadd : φ + q = f := by ext w; change f w - q w + q w = f w; ring
    rw [← hadd, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (hasStrictFDerivAt_half_mul_norm_sq μ z)]
    exact Set.add_mem_add hgφ rfl
  have hφ_mono : ∀ u ∈ S, ∀ v ∈ S, ∀ gu ∈ clarkeGradSubdiff φ u, ∀ gv ∈ clarkeGradSubdiff φ v,
      0 ≤ ⟪gv - gu, v - u⟫_ℝ := fun u hu v hv gu hgu gv hgv ↦ by
    have h1 := hmono v hv u hu (gv + μ • v) (hφ_sub v hv gv hgv) (gu + μ • u) (hφ_sub u hu gu hgu)
    have hvec : (gv + μ • v) - (gu + μ • u) = (gv - gu) + μ • (v - u) := by rw [smul_sub]; abel
    rw [hvec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1; linarith
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hab, one_smul]; simp only [smul_eq_mul]
    exact le_of_eq (by rw [← add_mul, hab, one_mul])
  set z : H := a • x + b • y; have hz : z ∈ S := hS hx hy ha hb hab
  have hxz : z - x = b • (y - x) := by
    rw [← neg_sub x z, sub_convexCombo_left hab, ← smul_neg, neg_sub]
  have hzy : y - z = a • (y - x) := sub_convexCombo_right hab x y
  have hx_ne_z : x ≠ z := fun h ↦ hxy (sub_eq_zero.1 ((smul_eq_zero.1
    (by rw [← hxz, ← h, sub_self])).resolve_left hb_pos.ne')).symm
  have hz_ne_y : z ≠ y := fun h ↦ hxy (sub_eq_zero.1 ((smul_eq_zero.1
    (by rw [← hzy, h, sub_self])).resolve_left ha_pos.ne')).symm
  obtain ⟨u, hu_seg, gu, hgu, heq₁⟩ := exists_mem_openSegment_inner_clarkeGradSubdiff_eq hx_ne_z
    fun w hw ↦ hφ_lip w (hS.segment_subset hx hz hw)
  obtain ⟨v, hv_seg, gv, hgv, heq₂⟩ := exists_mem_openSegment_inner_clarkeGradSubdiff_eq hz_ne_y
    fun w hw ↦ hφ_lip w (hS.segment_subset hz hy hw)
  have huS := hS.openSegment_subset hx hz hu_seg; have hvS := hS.openSegment_subset hz hy hv_seg
  rw [openSegment_eq_image'] at hu_seg hv_seg
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hu_seg; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hv_seg
  have hvu : (z + t • (y - z)) - (x + s • (z - x)) = ((1 - s) * b + t * a) • (y - x) := by
    rw [hxz, hzy, smul_smul, smul_smul]
    calc z + (t * a) • (y - x) - (x + (s * b) • (y - x))
        = (z - x) + (t * a) • (y - x) - (s * b) • (y - x) := by abel
      _ = b • (y - x) + (t * a) • (y - x) - (s * b) • (y - x) := by rw [hxz]
      _ = ((1 - s) * b + t * a) • (y - x) := by rw [sub_mul, one_mul, add_smul, sub_smul]; abel
  have hmono_uv := hφ_mono _ huS _ hvS gu hgu gv hgv; rw [hvu, inner_smul_right] at hmono_uv
  have hinner_le : ⟪gu, y - x⟫_ℝ ≤ ⟪gv, y - x⟫_ℝ := by
    have hnn : 0 ≤ ⟪gv - gu, y - x⟫_ℝ := nonneg_of_mul_nonneg_right hmono_uv (by nlinarith)
    rw [inner_sub_left] at hnn; linarith
  rw [hxz, inner_smul_right] at heq₁; rw [hzy, inner_smul_right] at heq₂
  have h1 : a * (φ z - φ x) = a * b * ⟪gu, y - x⟫_ℝ := by rw [heq₁]; ring
  have h2 : b * (φ y - φ z) = a * b * ⟪gv, y - x⟫_ℝ := by rw [heq₂]; ring
  have hab_le := mul_le_mul_of_nonneg_left hinner_le (mul_nonneg ha hb)
  have hsum : (a + b) * φ z ≤ a * φ x + b * φ y := by linarith
  rw [hab, one_mul] at hsum; simpa only [smul_eq_mul] using hsum

/-- On an open convex set `S`, a locally Lipschitz `f : H → ℝ` satisfies `StrongConcaveOn S μ f`
iff `IsClarkeStronglyConcaveOn S μ f`. -/
theorem strongConcaveOn_iff_isClarkeStronglyConcaveOn [CompleteSpace H] {S : Set H}
    (hS_open : IsOpen S) (hS : Convex ℝ S) {μ : ℝ} {f : H → ℝ}
    (hlip : ∀ x ∈ S, IsLocallyLipschitzAt f x) :
    StrongConcaveOn S μ f ↔ IsClarkeStronglyConcaveOn S μ f := by
  have hneg : StrongConcaveOn S μ f ↔ StrongConvexOn S μ (-f) :=
    ⟨fun hf ↦ hf.neg, fun hf ↦ by have h : -(-f) = f := neg_neg f; exact h ▸ hf.neg⟩
  rw [hneg, isClarkeStronglyConcaveOn_iff]
  exact strongConvexOn_iff_isClarkeStronglyConvexOn hS_open hS fun x hx ↦ (hlip x hx).neg

end ClarkeStrongConvexity

/-! ### Convex Normal Cone and Clarke Normal Cone -/

section NormalCones

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The convex normal cone `N_S(x) = {v | x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0}`. -/
def convexNormalCone (S : Set H) (x : H) : Set H :=
  {v : H | x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0}

/-- Definitional unfolding of `VariationalAnalysis.convexNormalCone`. -/
theorem convexNormalCone_def (S : Set H) (x : H) :
    convexNormalCone S x = {v : H | x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0} := rfl

/-- Membership characterization for `VariationalAnalysis.convexNormalCone`. -/
@[simp, grind =] theorem mem_convexNormalCone_iff {S : Set H} {x v : H} :
    v ∈ convexNormalCone S x ↔ x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Explicit set-builder formula for `convexNormalCone S x` when `x ∈ S`. -/
theorem convexNormalCone_of_mem {S : Set H} {x : H} (hx : x ∈ S) :
    convexNormalCone S x = {v : H | ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0} := by ext v; simp [hx]

/-- Outside `S`, `convexNormalCone S x` is empty. -/
theorem convexNormalCone_of_notMem {S : Set H} {x : H} (hx : x ∉ S) :
    convexNormalCone S x = ∅ := Set.eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- The zero vector belongs to `convexNormalCone S x` if and only if `x ∈ S`. -/
@[grind =] theorem zero_mem_convexNormalCone_iff {S : Set H} {x : H} :
    (0 : H) ∈ convexNormalCone S x ↔ x ∈ S := by simp

/-- At any `x ∈ S`, `0 ∈ convexNormalCone S x`. -/
theorem zero_mem_convexNormalCone {S : Set H} {x : H} (hx : x ∈ S) :
    (0 : H) ∈ convexNormalCone S x := zero_mem_convexNormalCone_iff.2 hx

/-- At every point `x : H`, `convexNormalCone S x` is closed in `H`. -/
theorem isClosed_convexNormalCone (S : Set H) (x : H) : IsClosed (convexNormalCone S x) := by
  by_cases hx : x ∈ S
  · rw [convexNormalCone_of_mem hx,
      show {v : H | ∀ y ∈ S, ⟪v, y - x⟫_ℝ ≤ 0} = ⋂ y ∈ S, {v : H | ⟪v, y - x⟫_ℝ ≤ 0} by
        ext v; simp]
    exact isClosed_biInter fun _ _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · rw [convexNormalCone_of_notMem hx]; exact isClosed_empty

/-- `convexNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_convexNormalCone {S : Set H} {x v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ convexNormalCone S x) : c • v ∈ convexNormalCone S x :=
  ⟨hv.1, fun y hy ↦ by
    rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc (hv.2 y hy)⟩

/-- `convexNormalCone S x` is closed under addition. -/
theorem add_mem_convexNormalCone {S : Set H} {x u v : H}
    (hu : u ∈ convexNormalCone S x) (hv : v ∈ convexNormalCone S x) :
    u + v ∈ convexNormalCone S x :=
  ⟨hu.1, fun y hy ↦ by rw [inner_add_left]; exact add_nonpos (hu.2 y hy) (hv.2 y hy)⟩

/-- At every point `x : H`, `convexNormalCone S x` is convex. -/
theorem convex_convexNormalCone (S : Set H) (x : H) : Convex ℝ (convexNormalCone S x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_convexNormalCone (smul_mem_convexNormalCone ha hu) (smul_mem_convexNormalCone hb hv)

/-- For convex `S` and `x ∈ S`, `convexNormalCone S x = Metric.federerNormalCone S x`. -/
theorem convexNormalCone_eq_federerNormalCone {S : Set H} (hS : Convex ℝ S) {x : H} (hx : x ∈ S) :
    convexNormalCone S x = Metric.federerNormalCone S x := by
  ext v; rw [mem_convexNormalCone_iff, Metric.mem_federerNormalCone_iff]
  refine ⟨fun ⟨_, hv⟩ w hw ↦ apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
      ((mem_frechetNormalCone_iff_of_convex (ξ := innerSL ℝ v) hS hx).2 hv) hw,
    fun hv ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  rcases eq_or_ne y x with rfl | _
  · simp
  · exact hv (y - x) (sub_mem_posTangentConeAt_of_openSegment_subset (hS.openSegment_subset hx hy))

/-- Closed-graph property of `convexNormalCone` for a closed set `S`. -/
theorem convexNormalCone_closed_graph {ι : Type*} {l : Filter ι} [l.NeBot] {S : Set H}
    (hS : IsClosed S) {u v : ι → H} {x v₀ : H} (hu : Tendsto u l (𝓝 x))
    (hv : Tendsto v l (𝓝 v₀)) (hmem : ∀ᶠ k in l, v k ∈ convexNormalCone S (u k)) :
    v₀ ∈ convexNormalCone S x :=
  ⟨hS.mem_of_tendsto hu (hmem.mono fun _ hk ↦ hk.1), fun y hy ↦
    le_of_tendsto (hv.inner (tendsto_const_nhds.sub hu)) (hmem.mono fun _ hk ↦ hk.2 y hy)⟩

/-- The convex normal cone of `Set.univ` at any point is `{0}`. -/
@[simp] theorem convexNormalCone_univ (x : H) : convexNormalCone (Set.univ : Set H) x = {0} := by
  ext v; simp only [mem_convexNormalCone_iff, mem_univ, true_and, mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun h y ↦ by simp [h]⟩
  have h1 := hv (x + v) trivial; rw [add_sub_cancel_left] at h1; exact real_inner_self_nonpos.1 h1

/-- Factorization of `convexNormalCone` on $L^2$ direct products `WithLp 2 (E × F)`. -/
theorem convexNormalCone_prodLp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S₁ : Set E) (S₂ : Set F)
    (p v : WithLp 2 (E × F)) :
    v ∈ convexNormalCone {z : WithLp 2 (E × F) | z.fst ∈ S₁ ∧ z.snd ∈ S₂} p ↔
      v.fst ∈ convexNormalCone S₁ p.fst ∧ v.snd ∈ convexNormalCone S₂ p.snd := by
  simp only [mem_convexNormalCone_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hp₁, hp₂⟩, h⟩ ↦ ⟨⟨hp₁, fun y₁ hy₁ ↦ ?_⟩, ⟨hp₂, fun y₂ hy₂ ↦ ?_⟩⟩,
    fun ⟨⟨hp₁, h₁⟩, ⟨hp₂, h₂⟩⟩ ↦ ⟨⟨hp₁, hp₂⟩, fun y ⟨hy₁, hy₂⟩ ↦ by
      rw [WithLp.prod_inner_apply]; exact add_nonpos (h₁ y.fst hy₁) (h₂ y.snd hy₂)⟩⟩
  · have h1 := h (WithLp.toLp 2 (y₁, p.snd)) ⟨hy₁, hp₂⟩
    rw [WithLp.prod_inner_apply] at h1; simpa using h1
  · have h2 := h (WithLp.toLp 2 (p.fst, y₂)) ⟨hp₁, hy₂⟩
    rw [WithLp.prod_inner_apply] at h2; simpa using h2

/-- Projection characterization of `convexNormalCone` on a nonempty closed convex set `S`: for
`x ∈ S`, `v ∈ convexNormalCone S x ↔ Metric.nearestPointProj S (x + v) = x`. -/
theorem mem_convexNormalCone_iff_proj_eq [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x v : H} (hx : x ∈ S) :
    v ∈ convexNormalCone S x ↔ Metric.nearestPointProj S (x + v) = x := by
  have hunp : x + v ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  refine ⟨fun hv ↦ (Metric.eq_nearestPointProj_of_mem_unpSet hunp <|
      (Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).2 ⟨hx, fun y hy ↦ by
        rw [add_sub_cancel_left]; exact hv.2 y hy⟩).symm,
    fun heq ↦ ?_⟩
  have hmem := Metric.nearestPointProj_mem_metricProjSet
    (Metric.metricProjSet_nonempty_of_mem_unpSet hunp)
  rw [heq] at hmem
  exact ⟨hx, fun y hy ↦ by
    simpa [add_sub_cancel_left] using
      ((Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).1 hmem).2 y hy⟩

private lemma convexOn_infDist_of_convex {S : Set H} (hS_ne : S.Nonempty) (hS : Convex ℝ S) :
    ConvexOn ℝ Set.univ (fun z : H ↦ Metric.infDist z S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨sx, hsx, hdx⟩ := (Metric.infDist_lt_iff hS_ne).1 (by linarith :
    Metric.infDist x S < Metric.infDist x S + ε / 2)
  obtain ⟨sy, hsy, hdy⟩ := (Metric.infDist_lt_iff hS_ne).1 (by linarith :
    Metric.infDist y S < Metric.infDist y S + ε / 2)
  have hle : Metric.infDist (a • x + b • y) S ≤ dist (a • x + b • y) (a • sx + b • sy) :=
    Metric.infDist_le_dist_of_mem (hS hsx hsy ha hb hab)
  rw [dist_eq_norm, show a • x + b • y - (a • sx + b • sy) =
    a • (x - sx) + b • (y - sy) by rw [smul_sub, smul_sub]; abel] at hle
  have htri : ‖a • (x - sx) + b • (y - sy)‖ ≤ a * ‖x - sx‖ + b * ‖y - sy‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [dist_eq_norm] at hdx hdy; nlinarith

/-- Constrained nonsmooth Fermat optimality via exact distance penalization: if `S` is convex,
`f : H → ℝ` is locally Lipschitz at `x ∈ S`, and `IsLocalMinOn f S x`, then
`0 ∈ clarkeGradSubdiff f x + convexNormalCone S x`. -/
theorem zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn [CompleteSpace H]
    {S : Set H} (hS : Convex ℝ S) {f : H → ℝ} {x : H} (hx : x ∈ S)
    (hf : IsLocallyLipschitzAt f x) (hmin : IsLocalMinOn f S x) :
    (0 : H) ∈ clarkeGradSubdiff f x + convexNormalCone S x := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hf
  have hmin_nhds : ∀ᶠ y in 𝓝 x, y ∈ S → f x ≤ f y := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin; exact hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hmin_nhds)
  let ψ : H → ℝ := f + K • (fun y : H ↦ Metric.infDist y S)
  have hψ_min : IsLocalMin ψ x := by
    rw [IsLocalMin, IsMinFilter]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (div_pos hr (by norm_num : (0 : ℝ) < 3)))
      fun y hy ↦ ?_
    have hy_norm : dist y x < r / 3 := Metric.mem_ball.1 hy
    change f x + K * Metric.infDist x S ≤ f y + K * Metric.infDist y S
    rw [Metric.infDist_zero_of_mem hx, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (r / 3) (ε / (K + 1))
    obtain ⟨s, hs, hds⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
      (lt_add_of_pos_right (Metric.infDist y S) (lt_min (by positivity) (by positivity) : 0 < δ))
    have hdy_le : Metric.infDist y S ≤ dist y x := Metric.infDist_le_dist_of_mem hx
    have hs_ball : s ∈ Metric.ball x r := by
      rw [Metric.mem_ball]; have h1 := dist_triangle s y x; rw [dist_comm s y] at h1
      have hδ1 : δ ≤ r / 3 := min_le_left _ _; linarith
    have hy_ball : y ∈ Metric.ball x r := Metric.ball_subset_ball (by linarith : r / 3 ≤ r) hy
    have hfx_le_fs : f x ≤ f s := (hball hs_ball).2 hs
    have hfy_diff : f s - f y ≤ K * dist y s := by
      rw [dist_comm, dist_eq_norm]
      exact (le_abs_self _).trans (hlip s (hball hs_ball).1 y (hball hy_ball).1)
    have hKδ : K * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans
        (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
    nlinarith
  have hdist_lip : IsLocallyLipschitzAt (fun y : H ↦ Metric.infDist y S) x :=
    ⟨1, isLocallyLipschitzWithAt_infDist S x⟩
  have hKdist_lip : IsLocallyLipschitzAt (K • (fun y : H ↦ Metric.infDist y S)) x :=
    ⟨K, hK0, Set.univ, univ_mem, fun y _ z _ ↦ by
      change |K * Metric.infDist y S - K * Metric.infDist z S| ≤ K * ‖y - z‖
      rw [← mul_sub, abs_mul, abs_of_nonneg hK0]
      exact mul_le_mul_of_nonneg_left (by simpa [one_mul, dist_eq_norm, Real.dist_eq] using
        (Metric.lipschitz_infDist_pt S).dist_le_mul y z) hK0⟩
  have hsub := clarkeGradSubdiff_add_subset ⟨K, hK0, U, hU, hlip⟩ hKdist_lip
    (zero_mem_clarkeGradSubdiff_of_isLocalMin hψ_min)
  rw [clarkeGradSubdiff_smul hdist_lip K] at hsub
  obtain ⟨g, hg, v, ⟨w, hw, rfl⟩, hsum⟩ := Set.mem_add.1 hsub
  refine Set.mem_add.2 ⟨g, hg, K • w, ?_, hsum⟩
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn (convexOn_infDist_of_convex ⟨x, hx⟩ hS)
    hdist_lip.continuousAt] at hw
  refine smul_mem_convexNormalCone hK0 ⟨hx, fun y hy ↦ ?_⟩
  have hwy := hw y
  rwa [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hy, zero_add] at hwy

/-- Exact optimality characterization for minimizing a convex continuous function over a convex
set `S`: for `x ∈ S`, `IsMinOn f S x ↔ ∃ g ∈ clarkeGradSubdiff f x, -g ∈ convexNormalCone S x`. -/
theorem isMinOn_iff_exists_neg_mem_convexNormalCone [CompleteSpace H] {S : Set H}
    (hS : Convex ℝ S) {f : H → ℝ} {x : H} (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x)
    (hx : x ∈ S) : IsMinOn f S x ↔ ∃ g ∈ clarkeGradSubdiff f x, -g ∈ convexNormalCone S x := by
  refine ⟨fun hmin ↦ ?_, fun ⟨g, hg, hng⟩ y hy ↦ ?_⟩
  · have h0 := zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn hS hx
      (isLocallyLipschitzAt_of_convexOn_of_continuousAt hf hcont) hmin.isLocalMinOn
    obtain ⟨g, hg, v, hv, hgv⟩ := Set.mem_add.1 h0
    exact ⟨g, hg, (eq_neg_of_add_eq_zero_right hgv) ▸ hv⟩
  · rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hcont] at hg
    have h1 := hg y; have h2 := hng.2 y hy; rw [inner_neg_left] at h2
    change f x ≤ f y; linarith

/-- The Clarke tangent cone `T_C(S, x) ⊆ H` to `S : Set H` at `x : H`. -/
def clarkeTangentCone (S : Set H) (x : H) : Set H :=
  {v : H | x ∈ S ∧ ∀ ε > (0 : ℝ), ∀ᶠ p : H × ℝ in 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ),
    ∃ w : H, ‖w - v‖ < ε ∧ p.1 + p.2 • w ∈ S}

/-- Definitional unfolding of `VariationalAnalysis.clarkeTangentCone`. -/
theorem clarkeTangentCone_def (S : Set H) (x : H) :
    clarkeTangentCone S x = {v : H | x ∈ S ∧ ∀ ε > (0 : ℝ),
      ∀ᶠ p : H × ℝ in 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ),
        ∃ w : H, ‖w - v‖ < ε ∧ p.1 + p.2 • w ∈ S} := rfl

/-- Membership characterization for `VariationalAnalysis.clarkeTangentCone`. -/
@[simp, grind =] theorem mem_clarkeTangentCone_iff {S : Set H} {x v : H} :
    v ∈ clarkeTangentCone S x ↔ x ∈ S ∧ ∀ ε > (0 : ℝ),
      ∀ᶠ p : H × ℝ in 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ),
        ∃ w : H, ‖w - v‖ < ε ∧ p.1 + p.2 • w ∈ S := Iff.rfl

/-- The zero vector belongs to `clarkeTangentCone S x` if and only if `x ∈ S`. -/
@[grind =] theorem zero_mem_clarkeTangentCone_iff {S : Set H} {x : H} :
    (0 : H) ∈ clarkeTangentCone S x ↔ x ∈ S := by
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun ε hε ↦ ?_⟩⟩
  filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p ⟨hpS, _⟩
  exact ⟨0, by simpa using hε, by simpa using hpS⟩

/-- At every point `x : H`, `clarkeTangentCone S x` is closed in `H`. -/
theorem isClosed_clarkeTangentCone (S : Set H) (x : H) : IsClosed (clarkeTangentCone S x) := by
  rw [← isSeqClosed_iff_isClosed]; intro u v hu hlim
  refine ⟨(hu 0).1, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hdist : ‖u N - v‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  filter_upwards [(hu N).2 (ε / 2) (half_pos hε)] with p ⟨w, hw, hpS⟩
  refine ⟨w, ?_, hpS⟩
  calc ‖w - v‖ = ‖(w - u N) + (u N - v)‖ := by abel_nf
    _ ≤ ‖w - u N‖ + ‖u N - v‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw hdist
    _ = ε := add_halves ε

/-- For convex `S` and `x, y ∈ S`, `y - x ∈ clarkeTangentCone S x`. -/
theorem sub_mem_clarkeTangentCone_of_convex {S : Set H} (hS : Convex ℝ S) {x y : H}
    (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ clarkeTangentCone S x := by
  refine ⟨hx, fun ε hε ↦ ?_⟩
  filter_upwards [prod_mem_prod
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε)))
    (Ioo_mem_nhdsGT zero_lt_one)] with p ⟨⟨hpS, hp_ball⟩, ht0, ht1⟩
  refine ⟨y - p.1, ?_, ?_⟩
  · rw [show (y - p.1) - (y - x) = x - p.1 by abel, norm_sub_rev]
    simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
  · rw [show p.1 + p.2 • (y - p.1) = (1 - p.2) • p.1 + p.2 • y by
      rw [sub_smul, one_smul, smul_sub]; abel]
    exact hS hpS hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 p.2)

/-- The Clarke normal cone `N_C(S, x) = {v | x ∈ S ∧ v ∈ Metric.polarCone (clarkeTangentCone S x)}`.
-/
def clarkeNormalCone (S : Set H) (x : H) : Set H :=
  {v : H | x ∈ S ∧ v ∈ Metric.polarCone (clarkeTangentCone S x)}

/-- Definitional unfolding of `VariationalAnalysis.clarkeNormalCone`. -/
theorem clarkeNormalCone_def (S : Set H) (x : H) :
    clarkeNormalCone S x = {v : H | x ∈ S ∧ v ∈ Metric.polarCone (clarkeTangentCone S x)} := rfl

/-- Membership characterization for `VariationalAnalysis.clarkeNormalCone`. -/
@[simp, grind =] theorem mem_clarkeNormalCone_iff {S : Set H} {x v : H} :
    v ∈ clarkeNormalCone S x ↔ x ∈ S ∧ v ∈ Metric.polarCone (clarkeTangentCone S x) := Iff.rfl

/-- At any `x ∈ S`, `clarkeNormalCone S x = Metric.polarCone (clarkeTangentCone S x)`. -/
theorem clarkeNormalCone_of_mem {S : Set H} {x : H} (hx : x ∈ S) :
    clarkeNormalCone S x = Metric.polarCone (clarkeTangentCone S x) := by ext v; simp [hx]

/-- Outside `S`, `clarkeNormalCone S x` is empty. -/
theorem clarkeNormalCone_of_notMem {S : Set H} {x : H} (hx : x ∉ S) :
    clarkeNormalCone S x = ∅ := Set.eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- At every point `x : H`, `clarkeNormalCone S x` is closed in `H`. -/
theorem isClosed_clarkeNormalCone (S : Set H) (x : H) : IsClosed (clarkeNormalCone S x) := by
  by_cases hx : x ∈ S
  · rw [clarkeNormalCone_of_mem hx]; exact Metric.isClosed_polarCone _
  · rw [clarkeNormalCone_of_notMem hx]; exact isClosed_empty

/-- At every point `x : H`, `clarkeNormalCone S x` is convex. -/
theorem convex_clarkeNormalCone (S : Set H) (x : H) : Convex ℝ (clarkeNormalCone S x) := by
  by_cases hx : x ∈ S
  · rw [clarkeNormalCone_of_mem hx]; exact Metric.convex_polarCone _
  · rw [clarkeNormalCone_of_notMem hx]; exact convex_empty

/-- For any convex set `S` and `x ∈ S`, `clarkeNormalCone S x = convexNormalCone S x`. -/
theorem clarkeNormalCone_eq_convexNormalCone {S : Set H} (hS : Convex ℝ S) {x : H} (hx : x ∈ S) :
    clarkeNormalCone S x = convexNormalCone S x := by
  ext u; rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff, mem_convexNormalCone_iff]
  refine ⟨fun ⟨hx', hu⟩ ↦ ⟨hx', fun y hy ↦
      hu (y - x) (sub_mem_clarkeTangentCone_of_convex hS hx hy)⟩,
    fun ⟨hx', hu⟩ ↦ ⟨hx', fun v hv ↦ ?_⟩⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (‖u‖ + 1)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hv.2 ε (div_pos hδ (by positivity)))
  have hIoi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, htQ⟩ := (hIoi.and hQ).exists
  obtain ⟨w, hw_norm, hxwS⟩ := hPQ (mem_of_mem_nhdsWithin hx hP) htQ
  have huw : ⟪u, w⟫_ℝ ≤ 0 := by
    have h1 := hu (x + t • w) hxwS; rw [add_sub_cancel_left, inner_smul_right] at h1
    exact nonpos_of_mul_nonpos_right h1 ht_pos
  have hcs : ⟪u, v - w⟫_ℝ ≤ ‖u‖ * ε := by
    have h1 := real_inner_le_norm u (v - w); rw [norm_sub_rev] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hw_norm.le (norm_nonneg u))
  have hbd : ‖u‖ * ε ≤ δ := by
    dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
  have hsplit : ⟪u, v⟫_ℝ = ⟪u, w⟫_ℝ + ⟪u, v - w⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
  linarith

end NormalCones

/-! ### Squared Distance to Closed Convex Sets and Proper Cones -/

section HalfInfDistSqMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Half the squared distance to `S : Set X`: `(1 / 2) * Metric.infDist z S ^ 2`. -/
noncomputable def halfInfDistSq (S : Set X) (z : X) : ℝ := (1 / 2 : ℝ) * Metric.infDist z S ^ 2

/-- Definitional unfolding of `VariationalAnalysis.halfInfDistSq`. -/
theorem halfInfDistSq_def (S : Set X) (z : X) :
    halfInfDistSq S z = (1 / 2 : ℝ) * Metric.infDist z S ^ 2 := rfl

/-- `halfInfDistSq S z` is always nonnegative. -/
theorem halfInfDistSq_nonneg (S : Set X) (z : X) : 0 ≤ halfInfDistSq S z := by
  rw [halfInfDistSq_def]; positivity

/-- On points of `S`, `halfInfDistSq S` vanishes. -/
theorem halfInfDistSq_of_mem {S : Set X} {z : X} (hz : z ∈ S) : halfInfDistSq S z = 0 := by
  rw [halfInfDistSq_def, Metric.infDist_zero_of_mem hz]; norm_num

/-- For a nonempty closed set `S`, `halfInfDistSq S z = 0 ↔ z ∈ S`. -/
theorem halfInfDistSq_eq_zero_iff {S : Set X} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    {z : X} : halfInfDistSq S z = 0 ↔ z ∈ S := by
  rw [halfInfDistSq_def, mul_eq_zero, sq_eq_zero_iff, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    hS_closed.mem_iff_infDist_zero hS_ne]

end HalfInfDistSqMetric

section HalfInfDistSqHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For nonempty closed convex `S`, `z - Metric.nearestPointProj S z ∈
convexNormalCone S (Metric.nearestPointProj S z)`. -/
theorem sub_mem_convexNormalCone_of_nearestPointProj {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (z : H) :
    z - Metric.nearestPointProj S z ∈ convexNormalCone S (Metric.nearestPointProj S z) := by
  have hunp : z ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  exact (Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).1
    (Metric.nearestPointProj_mem_metricProjSet (Metric.metricProjSet_nonempty_of_mem_unpSet hunp))

private lemma halfInfDistSq_sub_inner_bounds {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (z h : H) :
    0 ≤ halfInfDistSq S (z + h) - halfInfDistSq S z - ⟪z - Metric.nearestPointProj S z, h⟫_ℝ ∧
      halfInfDistSq S (z + h) - halfInfDistSq S z - ⟪z - Metric.nearestPointProj S z, h⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
  have hunp : ∀ w : H, w ∈ Metric.unpSet S := fun w ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  set p : H := Metric.nearestPointProj S z; set q : H := Metric.nearestPointProj S (z + h)
  have hzp : Metric.infDist z S = ‖z - p‖ := by
    rw [← dist_eq_norm]; exact (Metric.dist_nearestPointProj_of_mem_unpSet (hunp z)).symm
  have hzhq : Metric.infDist (z + h) S = ‖z + h - q‖ := by
    rw [← dist_eq_norm]; exact (Metric.dist_nearestPointProj_of_mem_unpSet (hunp (z + h))).symm
  have hnormal : ⟪z - p, q - p⟫_ℝ ≤ 0 :=
    (sub_mem_convexNormalCone_of_nearestPointProj hS_ne hS_closed hS_conv z).2 q
      (Metric.nearestPointProj_mem_of_mem_unpSet (hunp (z + h)))
  refine ⟨?_, ?_⟩
  · rw [halfInfDistSq_def, halfInfDistSq_def, hzp, hzhq]
    have hsq : ‖z + h - q‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪z - p, h + (p - q)⟫_ℝ + ‖h + (p - q)‖ ^ 2 := by
      rw [show z + h - q = (z - p) + (h + (p - q)) by abel, norm_add_sq_real]
    rw [hsq, inner_add_right, show p - q = -(q - p) by abel, inner_neg_right]
    nlinarith [sq_nonneg ‖h + -(q - p)‖]
  · rw [halfInfDistSq_def, halfInfDistSq_def, hzp]
    have hle : Metric.infDist (z + h) S ≤ ‖z + h - p‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (Metric.nearestPointProj_mem_of_mem_unpSet (hunp z))
    have hsq1 : Metric.infDist (z + h) S ^ 2 ≤ ‖z + h - p‖ ^ 2 := by
      have := Metric.infDist_nonneg (x := z + h) (s := S); gcongr
    have hsq2 : ‖z + h - p‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪z - p, h⟫_ℝ + ‖h‖ ^ 2 := by
      rw [show z + h - p = (z - p) + h by abel, norm_add_sq_real]
    linarith

/-- Hilbert-space Fréchet gradient of `halfInfDistSq S` for nonempty closed convex `S`. -/
theorem hasGradientAt_halfInfDistSq_of_isClosed_convex {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (z : H) :
    HasGradientAt (halfInfDistSq S) (z - Metric.nearestPointProj S z) z := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) (by positivity : (0 : ℝ) < 2 * c)] with h hh
  have hnorm : ‖h‖ < 2 * c := by simpa [Metric.mem_ball, dist_zero_right] using hh
  obtain ⟨hlo, hhi⟩ := halfInfDistSq_sub_inner_bounds hS_ne hS_closed hS_conv z h
  rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlo]; nlinarith [norm_nonneg h]

/-- For nonempty closed convex `S` in a Hilbert space `H`, `halfInfDistSq S` is convex. -/
theorem convexOn_halfInfDistSq_of_isClosed_convex {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) : ConvexOn ℝ Set.univ (halfInfDistSq S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y
  have h1 := (halfInfDistSq_sub_inner_bounds hS_ne hS_closed hS_conv z (x - z)).1
  have h2 := (halfInfDistSq_sub_inner_bounds hS_ne hS_closed hS_conv z (y - z)).1
  rw [add_sub_cancel] at h1 h2
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [sub_convexCombo_left hab, sub_convexCombo_right hab, smul_smul, smul_smul,
      ← neg_sub x y, smul_neg, mul_comm b a, add_neg_cancel]
  have hlin : a * ⟪z - Metric.nearestPointProj S z, x - z⟫_ℝ +
      b * ⟪z - Metric.nearestPointProj S z, y - z⟫_ℝ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  have hsum : (a + b) * halfInfDistSq S z = halfInfDistSq S z := by rw [hab, one_mul]
  have h1' := mul_le_mul_of_nonneg_left h1 ha; have h2' := mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]; linarith

/-- For `K : ProperCone ℝ H`, `Metric.nearestPointProj (K : Set H) z = K.proj z`. -/
theorem nearestPointProj_properCone_eq_proj (K : ProperCone ℝ H) (z : H) :
    Metric.nearestPointProj (K : Set H) z = K.proj z := by
  have hunp : z ∈ Metric.unpSet (K : Set H) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex K.nonempty K.isClosed K.convex]; trivial
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp <|
    (Metric.mem_metricProjSet_iff_inner_le_zero K.convex).2
      ⟨K.proj_mem z, fun _ hy ↦ K.inner_sub_proj_le_zero hy⟩).symm

/-- For `K : ProperCone ℝ H`, `halfInfDistSq (K : Set H) z = (1 / 2) * ‖K.polar.proj z‖ ^ 2`. -/
theorem halfInfDistSq_properCone_eq_half_norm_polar_proj_sq (K : ProperCone ℝ H) (z : H) :
    halfInfDistSq (K : Set H) z = (1 / 2 : ℝ) * ‖K.polar.proj z‖ ^ 2 := by
  have hunp : z ∈ Metric.unpSet (K : Set H) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex K.nonempty K.isClosed K.convex]; trivial
  rw [halfInfDistSq_def, ← Metric.dist_nearestPointProj_of_mem_unpSet hunp, dist_eq_norm,
    nearestPointProj_properCone_eq_proj K z, eq_sub_of_add_eq' (K.add_polar_proj_eq_self z)]

/-- For `K : ProperCone ℝ H`, `HasGradientAt (halfInfDistSq (K : Set H)) (K.polar.proj z) z`. -/
theorem hasGradientAt_halfInfDistSq_properCone (K : ProperCone ℝ H) (z : H) :
    HasGradientAt (halfInfDistSq (K : Set H)) (K.polar.proj z) z := by
  have h := hasGradientAt_halfInfDistSq_of_isClosed_convex K.nonempty K.isClosed K.convex z
  rwa [nearestPointProj_properCone_eq_proj K z, ← eq_sub_of_add_eq' (K.add_polar_proj_eq_self z)]
    at h

/-- Pointwise gradient identity `gradient (halfInfDistSq (K : Set H)) = K.polar.proj`. -/
theorem gradient_halfInfDistSq_properCone (K : ProperCone ℝ H) :
    gradient (halfInfDistSq (K : Set H)) = K.polar.proj := by
  ext z; exact (hasGradientAt_halfInfDistSq_properCone K z).gradient

/-- The gradient of `halfInfDistSq (K : Set H)` for a proper cone `K` is `1`-Lipschitz. -/
theorem lipschitzWith_one_grad_halfInfDistSq_properCone (K : ProperCone ℝ H) :
    LipschitzWith 1 (gradient (halfInfDistSq (K : Set H))) := by
  rw [gradient_halfInfDistSq_properCone]; exact K.polar.lipschitzWith_one_proj

end HalfInfDistSqHilbert

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- The Hilbert-space Clarke generalized gradient of `x ↦ ‖x‖ ^ 2` at `x` is `{2 • x}`. -/
theorem clarkeGradSubdiff_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) : clarkeGradSubdiff (fun z : H ↦ ‖z‖ ^ 2) x = {(2 : ℝ) • x} := by
  have h : HasStrictFDerivAt (fun z : H ↦ ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
    convert hasStrictFDerivAt_norm_sq x using 1; ext v; simp
  exact h.clarkeGradSubdiff_eq_singleton

/-- The squared norm `x ↦ ‖x‖ ^ 2` is Clarke `2`-strongly convex on `Set.univ`. -/
theorem isClarkeStronglyConvexOn_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsClarkeStronglyConvexOn (Set.univ : Set H) 2 (fun z : H ↦ ‖z‖ ^ 2) := by
  intro x _ y _ g hg; rw [clarkeGradSubdiff_norm_sq, Set.mem_singleton_iff] at hg; subst hg
  have hsq : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hsq]; ring_nf; exact le_rfl

/-- On any nontrivial real inner product space, `x ↦ ‖x‖ ^ 2` is not Clarke `3`-strongly convex. -/
theorem not_isClarkeStronglyConvexOn_norm_sq_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ¬ IsClarkeStronglyConvexOn (Set.univ : Set H) 3 (fun z : H ↦ ‖z‖ ^ 2) := by
  intro h; obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have h0 : (0 : H) ∈ clarkeGradSubdiff (fun z : H ↦ ‖z‖ ^ 2) 0 := by
    rw [clarkeGradSubdiff_norm_sq, smul_zero]; rfl
  have hineq := h 0 trivial u trivial 0 h0; dsimp only at hineq
  rw [norm_zero, zero_pow two_ne_zero, inner_zero_left, sub_zero, zero_add, zero_add] at hineq
  linarith [sq_pos_of_pos (norm_pos_iff.2 hu)]

/-- Nontrivial positive witness for `IsClarkeStronglyConvexOn`. -/
theorem exists_nontrivial_isClarkeStronglyConvexOn (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (μ : ℝ) (f : H → ℝ) (x y : H),
      0 < μ ∧ f x ≠ f y ∧ IsClarkeStronglyConvexOn Set.univ μ f := by
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  refine ⟨2, fun z ↦ ‖z‖ ^ 2, 0, y, by norm_num, ?_, isClarkeStronglyConvexOn_norm_sq⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact (sq_pos_of_pos (norm_pos_iff.2 hy)).ne

/-- Nontrivial negative witness for `IsClarkeStronglyConvexOn`. -/
theorem exists_nontrivial_not_isClarkeStronglyConvexOn (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (μ : ℝ) (f : H → ℝ), 0 < μ ∧ Continuous f ∧ ¬ IsClarkeStronglyConvexOn Set.univ μ f :=
  ⟨3, fun z ↦ ‖z‖ ^ 2, by norm_num, continuous_norm.pow 2,
    not_isClarkeStronglyConvexOn_norm_sq_three⟩

/-- The negative squared norm `x ↦ -‖x‖ ^ 2` is Clarke `2`-strongly concave on `Set.univ`. -/
theorem isClarkeStronglyConcaveOn_neg_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsClarkeStronglyConcaveOn (Set.univ : Set H) 2 (fun z : H ↦ -‖z‖ ^ 2) := by
  rw [isClarkeStronglyConcaveOn_iff,
    show -(fun z : H ↦ -‖z‖ ^ 2) = fun z : H ↦ ‖z‖ ^ 2 by ext z; simp]
  exact isClarkeStronglyConvexOn_norm_sq

/-- On any nontrivial real inner product space, `x ↦ -‖x‖ ^ 2` is not Clarke `3`-strongly concave.
-/
theorem not_isClarkeStronglyConcaveOn_neg_norm_sq_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ¬ IsClarkeStronglyConcaveOn (Set.univ : Set H) 3 (fun z : H ↦ -‖z‖ ^ 2) := by
  rw [isClarkeStronglyConcaveOn_iff,
    show -(fun z : H ↦ -‖z‖ ^ 2) = fun z : H ↦ ‖z‖ ^ 2 by ext z; simp]
  exact not_isClarkeStronglyConvexOn_norm_sq_three

/-- Nontrivial positive witness for `IsClarkeStronglyConcaveOn`. -/
theorem exists_nontrivial_isClarkeStronglyConcaveOn (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (μ : ℝ) (f : H → ℝ) (x y : H),
      0 < μ ∧ f x ≠ f y ∧ IsClarkeStronglyConcaveOn Set.univ μ f := by
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  refine ⟨2, fun z ↦ -‖z‖ ^ 2, 0, y, by norm_num, ?_, isClarkeStronglyConcaveOn_neg_norm_sq⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero]
  exact (neg_lt_zero.2 (sq_pos_of_pos (norm_pos_iff.2 hy))).ne'

/-- Nontrivial negative witness for `IsClarkeStronglyConcaveOn`. -/
theorem exists_nontrivial_not_isClarkeStronglyConcaveOn (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (μ : ℝ) (f : H → ℝ), 0 < μ ∧ Continuous f ∧ ¬ IsClarkeStronglyConcaveOn Set.univ μ f :=
  ⟨3, fun z ↦ -‖z‖ ^ 2, by norm_num, (continuous_norm.pow 2).neg,
    not_isClarkeStronglyConcaveOn_neg_norm_sq_three⟩

end Witnesses

end VariationalAnalysis
