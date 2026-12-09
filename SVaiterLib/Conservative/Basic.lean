import Mathlib

/-!
# Conservative set valued fields: definitions

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, Math. Program. 188 (2021), arXiv:1909.10300v4 (§2, §3.3).

The paper works on `ℝ^p`; here `E` is any finite-dimensional real inner product space, and matrices
`ℝ^{m × p}` are continuous linear maps `E →L[ℝ] F`.

## Main definitions

* `SVaiterLib.Conservative.HasClosedGraph D`: `graph D` is closed in `E × F`.
* `SVaiterLib.Conservative.supportMax K u`, `supportMin K u`: `max_{v ∈ K} ⟪u, v⟫`, `min_{v ∈ K} ⟪u, v⟫`.
* `SVaiterLib.Conservative.ChainRuleAlong D f γ`: for almost all `t ∈ [0, 1]`, `f ∘ γ` is differentiable at `t`
  and `(f ∘ γ)'(t) = ⟪v, γ'(t)⟫` for every `v ∈ D (γ t)` (equation (eq:chainRuleAC) of the paper).
* `SVaiterLib.Conservative.IsConservativeFieldFor D f` (**primary definition**): `D` has closed graph and nonempty
  compact values, `f` is locally Lipschitz, and the chain rule holds along every absolutely continuous curve
  `[0, 1] → E`. This is the characterization of Lemma 2 (lem:chainRuleAC) of the paper, taken as definition.
* `SVaiterLib.Conservative.IsConservativeField D`: Definition 1 (def:conservative), vanishing circulation
  `∫₀¹ max_{v ∈ D(γ t)} ⟪γ'(t), v⟫ dt = 0` along absolutely continuous loops.
* `SVaiterLib.Conservative.IsPotential D f`: Definition 2 (def:conservativeMapForF), `f` is obtained by
  integrating `D` along absolutely continuous paths from `0`.
* `SVaiterLib.Conservative.IsPathDifferentiable f`: Definition 4, `f` admits a conservative field.
* `SVaiterLib.Conservative.IsConservativeMappingFor J F`: Definition 5 (def:DIjacobian), conservative mappings
  `J : E → Set (E →L[ℝ] F)` for a locally Lipschitz `F : E → F` (here `E` may be any real normed space).
* `SVaiterLib.Conservative.IsCritical D x`: `0 ∈ D x` (`D`-critical point).

The equivalence of the primary definition with Definitions 1–2 is
`SVaiterLib.Conservative.isConservativeFieldFor_iff_isPotential` (in `Conservative/Circulation`).

## Conventions

* Curves are maps `γ : ℝ → E` that are absolutely continuous on `[0, 1]` (Mathlib's
  `AbsolutelyContinuousOnInterval γ 0 1`); only their values on `[0, 1]` matter. `γ'(t)` is `deriv γ t`.
* "For almost all `t ∈ [0, 1]`" is `∀ᵐ t, t ∈ Set.Icc 0 1 → _` for Lebesgue measure.
* In the chain rule, differentiability of `f ∘ γ` at `t` is part of the statement, so that it is not vacuous when
  `D (γ t)` is empty (the paper writes `d/dt f(x(t))`, implicitly asserting that it exists).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The graph of a set valued map `D : E ⇉ F` is closed in `E × F` ("closed graph", "graph closed"). -/
def HasClosedGraph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (D : X → Set Y) : Prop :=
  IsClosed {p : X × Y | p.2 ∈ D p.1}

/-- A set valued map `D : X ⇉ Y` is locally bounded: every point has a neighbourhood whose image is bounded. -/
def LocallyBounded {X Y : Type*} [TopologicalSpace X] [Bornology Y] (D : X → Set Y) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, D y)

/-- `max_{v ∈ K} ⟪u, v⟫` (the support function of `K` at `u`); for `K` nonempty compact the supremum is
attained. -/
noncomputable def supportMax (K : Set E) (u : E) : ℝ := sSup ((fun v ↦ ⟪u, v⟫) '' K)

/-- `min_{v ∈ K} ⟪u, v⟫`; for `K` nonempty compact the infimum is attained. -/
noncomputable def supportMin (K : Set E) (u : E) : ℝ := sInf ((fun v ↦ ⟪u, v⟫) '' K)

/-- Chain rule of `D` for `f` along the curve `γ` on `[0, 1]`: for almost all `t ∈ [0, 1]`, `f ∘ γ` is
differentiable at `t` and `(f ∘ γ)'(t) = ⟪v, γ'(t)⟫` for all `v ∈ D (γ t)`.
Equation (eq:chainRuleAC) of arXiv:1909.10300v4. -/
def ChainRuleAlong (D : E → Set E) (f : E → ℝ) (γ : ℝ → E) : Prop :=
  ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 →
    DifferentiableAt ℝ (f ∘ γ) t ∧ ∀ v ∈ D (γ t), deriv (f ∘ γ) t = ⟪v, deriv γ t⟫

/-- **Conservative field for `f`** (primary definition). `D : E ⇉ E` is locally bounded, has closed graph and
nonempty compact values, `f` is locally Lipschitz, and along every absolutely continuous curve `γ : [0, 1] → E`, for almost all
`t`, `(f ∘ γ)'(t) = ⟪v, γ'(t)⟫` for all `v ∈ D (γ t)`.

This is the chain-rule characterization of arXiv:1909.10300v4, Lemma 2 (lem:chainRuleAC), with the standing
assumptions of §2 (closed graph, nonempty compact values) and of Lemma 2 (`D` locally bounded, `f` locally
Lipschitz). Local boundedness is not implied by the others (Remark 3(d) of the paper claims it is; see
`notes/conservative/`). The paper's own
definition (Definitions 1–2, by integration) is `IsPotential`; the two are equivalent
(`isConservativeFieldFor_iff_isPotential`). -/
structure IsConservativeFieldFor (D : E → Set E) (f : E → ℝ) : Prop where
  locallyBounded : LocallyBounded D
  hasClosedGraph : HasClosedGraph D
  nonempty : ∀ x, (D x).Nonempty
  isCompact : ∀ x, IsCompact (D x)
  locallyLipschitz : LocallyLipschitz f
  chainRule : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 → ChainRuleAlong D f γ

/-- **Conservative field**, arXiv:1909.10300v4, Definition 1 (def:conservative): `D` is locally bounded, has
closed graph, nonempty compact values, and zero circulation `∫₀¹ max_{v ∈ D(γ t)} ⟪γ'(t), v⟫ dt = 0` along every absolutely continuous
loop `γ : [0, 1] → E`, `γ 0 = γ 1`. The integrand is integrable (`intervalIntegrable_supportMax`, from Lemma 1 and local boundedness).
Local boundedness is added to the paper's definition: without it the Lebesgue integral need not exist, and a
potential need not be locally Lipschitz (see `notes/conservative/`). -/
structure IsConservativeField (D : E → Set E) : Prop where
  locallyBounded : LocallyBounded D
  hasClosedGraph : HasClosedGraph D
  nonempty : ∀ x, (D x).Nonempty
  isCompact : ∀ x, IsCompact (D x)
  circulation : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 → γ 0 = γ 1 →
    ∫ t in (0 : ℝ)..1, supportMax (D (γ t)) (deriv γ t) = 0

/-- **Potential of a conservative field**, arXiv:1909.10300v4, Definition 2 (def:conservativeMapForF), form
(pot1): `D` is a conservative field and `f x = f 0 + ∫₀¹ max_{v ∈ D(γ t)} ⟪γ'(t), v⟫ dt` for every absolutely
continuous `γ : [0, 1] → E` with `γ 0 = 0` and `γ 1 = x`. -/
structure IsPotential (D : E → Set E) (f : E → ℝ) : Prop where
  isConservativeField : IsConservativeField D
  eq_integral : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 → γ 0 = 0 →
    f (γ 1) = f 0 + ∫ t in (0 : ℝ)..1, supportMax (D (γ t)) (deriv γ t)

/-- **Path differentiable function**, arXiv:1909.10300v4, Definition 4: `f` is the potential of some conservative
field. -/
def IsPathDifferentiable (f : E → ℝ) : Prop := ∃ D : E → Set E, IsConservativeFieldFor D f

/-- `x` is `D`-critical: `0 ∈ D x` (arXiv:1909.10300v4, §3.1, after Proposition 2). -/
def IsCritical (D : E → Set E) (x : E) : Prop := (0 : E) ∈ D x

section Mapping

-- Conservative mappings need no inner product on the domain: `E` is any real normed space here.
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Conservative mapping**, arXiv:1909.10300v4, Definition 5 (def:DIjacobian): `F : E → F` is locally Lipschitz
and, along every absolutely continuous curve `γ : [0, 1] → E`, for almost all `t`, `F ∘ γ` is differentiable at
`t` with `(F ∘ γ)'(t) = V (γ'(t))` for all `V ∈ J (γ t)`. The domain `E` is any real normed space (the
definition uses no inner product). -/
structure IsConservativeMappingFor (J : E → Set (E →L[ℝ] F)) (G : E → F) : Prop where
  locallyLipschitz : LocallyLipschitz G
  chainRule : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (G ∘ γ) t ∧ ∀ V ∈ J (γ t), deriv (G ∘ γ) t = V (deriv γ t)

end Mapping

end SVaiterLib.Conservative
