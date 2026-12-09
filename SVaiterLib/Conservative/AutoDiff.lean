import SVaiterLib.Conservative.Calculus
import SVaiterLib.Conservative.AEGradient

/-!
# Automatic differentiation: forward and reverse modes are conservative

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4, §5.

## Main definitions

* `SVaiterLib.Conservative.Program p q`: Algorithm 1 (alg:algof), a definition program with `p`
  inputs and `q` nodes (0-indexed); `Program.trace`, `Program.eval` (`f(x) = x_q`).
* `Program.forward`: Algorithm 2 (alg:autodiff0, forward mode); `Program.reverse`: Algorithm 3
  (alg:autodiff, reverse mode, with the loops of the paper: `reverseSweep`, `reverseUpdate`).
* `Program.forwardField`, `Program.backwardField`: the forward and backward automatic
  differentiation fields, outputs for all choices `d_k ∈ D_k (x_{parents k})`.

## Main results

* `Program.isConservativeFieldFor_forwardField`, `Program.isConservativeFieldFor_backwardField`,
  `Program.backwardField_eq_forwardField` (with `Program.reverse_eq_forward`): Theorem 9
  (l:autodiff).
* `outerChainField_absMax_zero`, `not_convex_remarkSet`, `isConservativeFieldFor_absMax`: the
  remark after Theorem 9 (AD fields need not be convex).
* `Program.ae_eq_gradient_forwardField`, `Program.eval_sub_eq_integral`,
  `IsConservativeFieldFor.sub_eq_integral_segment`: Corollary 6 without its definability part.
* `closedGraph_abs_mem`, `not_hasClosedGraph_absZero`: the choices `D_6(0) = {0}` or `[0, 1]`
  for `|·|` suggested in §5.2 do not have closed graph.

## Implementation notes

Theorem 9 is proved by induction on the nodes rather than through the maps `G_k` of the paper:
each `x ↦ x_k` is locally Lipschitz and satisfies the chain rule along absolutely continuous curves
with the forward-mode partials, for all admissible choices at once (`Program.chain_aux`). Closed
graph and local boundedness come from the continuity of the trace and of Algorithm 2 in the choice,
through `hasClosedGraph_image_aux`. Algorithm 3 is shown to return, for each choice, the same vector
as Algorithm 2 (`Program.reverse_eq_forward`), by the loop invariant
`∂x_q/∂x = ∑_{j < q - m} v[j] ∂x_j/∂x`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

/-- A **definition program** (Algorithm 1, alg:algof, of arXiv:1909.10300v4, items a)–c) of §5.1),
with
0-indexed nodes `Fin q`: nodes `k < p` are the inputs `x_0, …, x_{p-1}`; a node `k ≥ p` has the
tuple of
parents `parent k : Fin (arity k) → Fin q` (an injective map, i.e. a tuple without repetition, of
nodes `< k`) and the elementary function `g k : ℝ^{|parents k|} → ℝ`. The paper's 1-indexed node `k`
is node `k - 1` here, and `p < q` is the paper's `q > p`. For input nodes `parent`, `g` are not used
(their parents are unconstrained). -/
structure Program (p q : ℕ) where
  lt : p < q
  arity : Fin q → ℕ
  parent : (k : Fin q) → Fin (arity k) → Fin q
  parent_injective : ∀ k, Function.Injective (parent k)
  parent_lt : ∀ k : Fin q, p ≤ (k : ℕ) → ∀ i, parent k i < k
  g : (k : Fin q) → EuclideanSpace ℝ (Fin (arity k)) → ℝ

namespace Program

variable {p q : ℕ} (P : Program p q)

/-- The output node `q - 1` (the paper's `x_q`). -/
def last : Fin q := ⟨q - 1, by have := P.lt; omega⟩

/-- The evaluation trace of Algorithm 1: `x_k` for `k < p` is the input coordinate, and
`x_k = g_k (x_{parents k})` for `k ≥ p`. -/
noncomputable def trace (x : EuclideanSpace ℝ (Fin p)) (k : Fin q) : ℝ :=
  if h : (k : ℕ) < p then x ⟨k, h⟩
  else P.g k (WithLp.toLp 2 fun i ↦ trace x (P.parent k i))
termination_by (k : ℕ)
decreasing_by exact P.parent_lt k (not_lt.1 h) i

/-- A choice of "derivatives" `d_k ∈ ℝ^{|parents k|}` for every node (the input of Algorithms 2 and
3;
only the nodes `k ≥ p` are used). -/
abbrev Choice := (k : Fin q) → EuclideanSpace ℝ (Fin (P.arity k))

/-- **Algorithm 2** (alg:autodiff0, forward mode): `∂x_k/∂x = e_k` for `k < p` and
`∂x_k/∂x = ∑_{j} d_{kj} ∂x_{parents k j}/∂x` for `k ≥ p`. The trace enters only through the
constraint
`d_k ∈ D_k (x_{parents k})` (see `Admissible`). -/
noncomputable def forward (d : P.Choice) (k : Fin q) : EuclideanSpace ℝ (Fin p) :=
  if h : (k : ℕ) < p then EuclideanSpace.single ⟨k, h⟩ 1
  else ∑ i, d k i • forward d (P.parent k i)
termination_by (k : ℕ)
decreasing_by exact P.parent_lt k (not_lt.1 h) i

/-- Unfolding the trace at an input node. -/
theorem trace_of_lt (x : EuclideanSpace ℝ (Fin p)) {k : Fin q} (h : (k : ℕ) < p) :
    P.trace x k = x ⟨k, h⟩ := by
  rw [trace]; simp [h]

/-- The vector `x_{parents k} = (x_i)_{i ∈ parents k}` of the values of the parents of node `k`. -/
noncomputable def parentVals (x : EuclideanSpace ℝ (Fin p)) (k : Fin q) :
    EuclideanSpace ℝ (Fin (P.arity k)) :=
  WithLp.toLp 2 fun i ↦ P.trace x (P.parent k i)

/-- Unfolding the trace at a computed node: `x_k = g_k (x_{parents k})`. -/
theorem trace_of_not_lt (x : EuclideanSpace ℝ (Fin p)) {k : Fin q} (h : ¬ (k : ℕ) < p) :
    P.trace x k = P.g k (P.parentVals x k) := by
  rw [trace]; simp only [h, dite_false]; rfl

/-- The function `f(x) = x_q` defined by Algorithm 1. -/
noncomputable def eval (x : EuclideanSpace ℝ (Fin p)) : ℝ := P.trace x P.last

/-- Unfolding Algorithm 2 at an input node. -/
theorem forward_of_lt (d : P.Choice) {k : Fin q} (h : (k : ℕ) < p) :
    P.forward d k = EuclideanSpace.single ⟨k, h⟩ 1 := by
  rw [forward]; simp only [h, dite_true]

/-- Unfolding Algorithm 2 at a computed node. -/
theorem forward_of_not_lt (d : P.Choice) {k : Fin q} (h : ¬ (k : ℕ) < p) :
    P.forward d k = ∑ i, d k i • P.forward d (P.parent k i) := by
  rw [forward]; simp only [h, dite_false]

/-- Set valued maps `D_k : ℝ^{|parents k|} ⇉ ℝ^{|parents k|}` (item d) of §5.2). -/
abbrev Fields := (k : Fin q) → EuclideanSpace ℝ (Fin (P.arity k)) →
  Set (EuclideanSpace ℝ (Fin (P.arity k)))

/-- `d` is an admissible input of Algorithms 2 and 3 at `x`: `d_k ∈ D_k (x_{parents k})` for `k ≥
p`. -/
def Admissible (D : P.Fields) (x : EuclideanSpace ℝ (Fin p)) (d : P.Choice) : Prop :=
  ∀ k : Fin q, p ≤ (k : ℕ) → d k ∈ D k (P.parentVals x k)

/-- The **forward automatic differentiation field** of Algorithm 1: the outputs of Algorithm 2 for
all
admissible choices `d_k ∈ D_k (x_{parents k})`. -/
noncomputable def forwardField (D : P.Fields) (x : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  (fun d ↦ P.forward d P.last) '' {d | P.Admissible D x d}

end Program

/-- A curve in `EuclideanSpace ℝ ι` absolutely continuous on `[0, 1]` is differentiable at almost
every `t ∈ [0, 1]`. -/
theorem ae_differentiableAt_euclidean_aux {ι : Type*} [Fintype ι] {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
  have h : ∀ i, ∀ᵐ t, t ∈ uIcc (0 : ℝ) 1 → DifferentiableAt ℝ (fun s ↦ γ s i) t := fun i ↦
    (LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux
      (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.locallyLipschitz hγ).ae_differentiableAt
  filter_upwards [ae_all_iff.2 h] with t ht htI
  rw [uIcc_of_le zero_le_one] at ht
  exact differentiableAt_euclidean.2 fun i ↦ ht i htI

/-- Coordinates of the derivative of a curve in `EuclideanSpace ℝ ι`. -/
theorem deriv_euclidean_apply_aux {ι : Type*} [Fintype ι] {c : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (i : ι) : deriv c t i = deriv (fun s ↦ c s i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv.symm

/-- A curve in a finite-dimensional inner product space absolutely continuous on `[0, 1]` is
differentiable at almost every `t ∈ [0, 1]`. -/
theorem ae_differentiableAt_of_absolutelyContinuousOnInterval_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
  set e := (stdOrthonormalBasis ℝ E).repr
  have h := ae_differentiableAt_euclidean_aux
    (LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux e.lipschitzWith.locallyLipschitz hγ)
  filter_upwards [h] with t ht htI
  have := e.symm.differentiableAt.comp t (ht htI)
  simpa [Function.comp_def] using this

namespace Program

variable {p q : ℕ} (P : Program p q)

/-- `x ↦ x_{parents k}` is locally Lipschitz when every parent value is. -/
theorem locallyLipschitz_parentVals_of {k : Fin q}
    (h : ∀ i, LocallyLipschitz fun x ↦ P.trace x (P.parent k i)) :
    LocallyLipschitz fun x ↦ P.parentVals x k :=
  (EuclideanSpace.equiv (Fin (P.arity k)) ℝ).symm.toContinuousLinearMap.lipschitzWith
    |>.locallyLipschitz.comp
    (locallyLipschitz_pi_aux h)

/-- The chain rule along the evaluation program, by induction on the nodes: every `x ↦ x_k` is
locally
Lipschitz and, along every absolutely continuous curve `γ`, for almost all `t`, `t ↦ x_k(γ t)` is
differentiable with derivative `⟪∂x_k/∂x, γ'(t)⟫` for every admissible choice `d` at `γ t` (the null
set
does not depend on `d`). -/
theorem chain_aux {D : P.Fields}
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsConservativeFieldFor (D k) (P.g k)) (k : Fin q) :
    LocallyLipschitz (fun x ↦ P.trace x k) ∧
    ∀ γ : ℝ → EuclideanSpace ℝ (Fin p), AbsolutelyContinuousOnInterval γ 0 1 →
      ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ (fun s ↦ P.trace (γ s) k) t ∧
        ∀ d, P.Admissible D (γ t) d →
          deriv (fun s ↦ P.trace (γ s) k) t = ⟪P.forward d k, deriv γ t⟫ := by
  induction hn : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  subst hn
  by_cases hk : (k : ℕ) < p
  · have htr : (fun x ↦ P.trace x k) = fun x ↦ x ⟨k, hk⟩ := funext fun x ↦ P.trace_of_lt x hk
    refine ⟨?_, fun γ hγ ↦ ?_⟩
    · rw [htr]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k, hk⟩ : Fin p)).lipschitzWith.locallyLipschitz
    · filter_upwards [ae_differentiableAt_euclidean_aux hγ] with t ht htI
      have hd := ht htI
      have hc : (fun s ↦ P.trace (γ s) k) = fun s ↦ γ s ⟨k, hk⟩ :=
        funext fun s ↦ P.trace_of_lt _ hk
      refine ⟨?_, fun d _ ↦ ?_⟩
      · rw [hc]; exact (differentiableAt_euclidean.1 hd) _
      · rw [hc, ← deriv_euclidean_apply_aux hd, P.forward_of_lt d hk,
          EuclideanSpace.inner_single_left]
        simp
  · have hpk : p ≤ (k : ℕ) := not_lt.1 hk
    have IH := fun i ↦ ih _ (P.parent_lt k hpk i) (P.parent k i) rfl
    have hpv := P.locallyLipschitz_parentVals_of fun i ↦ (IH i).1
    have htr : (fun x ↦ P.trace x k) = fun x ↦ P.g k (P.parentVals x k) :=
      funext fun x ↦ P.trace_of_not_lt x hk
    refine ⟨htr ▸ (hD k hpk).locallyLipschitz.comp hpv, fun γ hγ ↦ ?_⟩
    have hcγ := LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux hpv hγ
    filter_upwards [(hD k hpk).chainRule _ hcγ, ae_all_iff.2 fun i ↦ (IH i).2 γ hγ]
      with t hg hpar htI
    have hc : (fun s ↦ P.trace (γ s) k) = P.g k ∘ ((fun x ↦ P.parentVals x k) ∘ γ) :=
      funext fun s ↦ P.trace_of_not_lt _ hk
    have hcd : DifferentiableAt ℝ ((fun x ↦ P.parentVals x k) ∘ γ) t :=
      differentiableAt_euclidean.2 fun i ↦ (hpar i htI).1
    refine ⟨hc ▸ (hg htI).1, fun d hd ↦ ?_⟩
    rw [hc, (hg htI).2 (d k) (hd k hpk), P.forward_of_not_lt d hk, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_euclidean_apply_aux hcd, real_inner_smul_left, ← (hpar i htI).2 d hd,
      Real.inner_apply]
    rfl

/-- The output of Algorithm 2 is continuous in the choice `d`. -/
theorem continuous_forward (k : Fin q) : Continuous fun d : P.Choice ↦ P.forward d k := by
  induction hn : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  subst hn
  by_cases hk : (k : ℕ) < p
  · have : (fun d : P.Choice ↦ P.forward d k) = fun _ ↦ EuclideanSpace.single ⟨k, hk⟩ 1 :=
      funext fun d ↦ P.forward_of_lt d hk
    rw [this]; exact continuous_const
  · have : (fun d : P.Choice ↦ P.forward d k) =
        fun d ↦ ∑ i, d k i • P.forward d (P.parent k i) :=
      funext fun d ↦ P.forward_of_not_lt d hk
    rw [this]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_apply k)).smul
      (ih _ (P.parent_lt k (not_lt.1 hk) i) _ rfl)

/-- Algorithm 2 only depends on the choices at computed nodes. -/
theorem forward_congr {d d' : P.Choice} (h : ∀ k : Fin q, p ≤ (k : ℕ) → d k = d' k) (k : Fin q) :
    P.forward d k = P.forward d' k := by
  induction hn : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  subst hn
  by_cases hk : (k : ℕ) < p
  · rw [P.forward_of_lt d hk, P.forward_of_lt d' hk]
  · rw [P.forward_of_not_lt d hk, P.forward_of_not_lt d' hk, h k (not_lt.1 hk)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ih _ (P.parent_lt k (not_lt.1 hk) i) _ rfl]

/-- Admissible choices at node `k`: `D_k (x_{parents k})` for `k ≥ p`, `{0}` (normalized) for
inputs. -/
noncomputable def choiceSet (D : P.Fields) (x : EuclideanSpace ℝ (Fin p)) (k : Fin q) :
    Set (EuclideanSpace ℝ (Fin (P.arity k))) :=
  if p ≤ (k : ℕ) then D k (P.parentVals x k) else {0}

/-- The forward field is the image of the product of the `choiceSet`s by Algorithm 2. -/
theorem forwardField_eq_image_pi (D : P.Fields) (x : EuclideanSpace ℝ (Fin p)) :
    P.forwardField D x = (fun d ↦ P.forward d P.last) '' univ.pi (P.choiceSet D x) := by
  ext u
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun k ↦ if p ≤ (k : ℕ) then d k else 0, fun k _ ↦ ?_, ?_⟩
    · by_cases hk : p ≤ (k : ℕ)
      · simp only [choiceSet, hk, ite_true]; exact hd k hk
      · simp [choiceSet, hk]
    · exact P.forward_congr (fun k hk ↦ by simp [hk]) _
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, fun k hk ↦ ?_, rfl⟩
    have := hd k (mem_univ k)
    simpa only [choiceSet, hk, ite_true] using this

end Program

section DepPi

variable {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] {Y : ι → Type*}
  [∀ i, MetricSpace (Y i)]

omit [Fintype ι] in
/-- A finite dependent product of set valued maps with closed graph has closed graph. -/
theorem HasClosedGraph.pi_dep_aux {A : (i : ι) → X → Set (Y i)}
    (hA : ∀ i, HasClosedGraph (A i)) : HasClosedGraph (fun x ↦ univ.pi fun i ↦ A i x) := by
  unfold HasClosedGraph
  have : {p : X × ((i : ι) → Y i) | p.2 ∈ univ.pi fun i ↦ A i p.1} =
      ⋂ i, (fun p : X × ((i : ι) → Y i) ↦ (p.1, p.2 i)) ⁻¹' {q | q.2 ∈ A i q.1} := by
    ext p; simp
  rw [this]
  exact isClosed_iInter fun i ↦
    IsClosed.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)) (hA i)

/-- A finite dependent product of locally bounded set valued maps is locally bounded. -/
theorem LocallyBounded.pi_dep_aux {A : (i : ι) → X → Set (Y i)}
    (hA : ∀ i, LocallyBounded (A i)) : LocallyBounded (fun x ↦ univ.pi fun i ↦ A i x) := by
  intro x
  choose U hU hUb using fun i ↦ hA i x
  refine ⟨⋂ i, U i, iInter_mem.2 hU, (Bornology.IsBounded.pi hUb).subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy
  exact pi_mono fun i _ ↦ subset_biUnion_of_mem (u := A i) (mem_iInter.1 hy i)

end DepPi

namespace Program

variable {p q : ℕ} (P : Program p q)

/-- **Theorem 9** (l:autodiff) of arXiv:1909.10300v4, forward mode: if each `D_k` (`k ≥ p`) is a
conservative field for `g_k`, the forward automatic differentiation field is a conservative field
for the
function `f` of Algorithm 1 (locally bounded, closed graph, nonempty compact values, chain rule). -/
theorem isConservativeFieldFor_forwardField {D : P.Fields}
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsConservativeFieldFor (D k) (P.g k)) :
    IsConservativeFieldFor (P.forwardField D) P.eval := by
  have hchain := P.chain_aux hD
  have hcont : ∀ k, Continuous fun x ↦ P.parentVals x k := fun k ↦
    (P.locallyLipschitz_parentVals_of fun i ↦ (hchain _).1).continuous
  set A : EuclideanSpace ℝ (Fin p) → Set P.Choice := fun x ↦ univ.pi (P.choiceSet D x)
  have hAk : ∀ k, HasClosedGraph (fun x ↦ P.choiceSet D x k) ∧
      LocallyBounded (fun x ↦ P.choiceSet D x k) := by
    intro k
    by_cases hk : p ≤ (k : ℕ)
    · simp only [choiceSet, hk, ite_true]
      exact ⟨(hD k hk).hasClosedGraph.comp_aux (hcont k),
        (hD k hk).locallyBounded.comp_aux (hcont k)⟩
    · simp only [choiceSet, hk, ite_false]
      exact ⟨hasClosedGraph_const_aux isClosed_singleton,
        locallyBounded_const_aux Bornology.isBounded_singleton⟩
  have hAcg : HasClosedGraph A := HasClosedGraph.pi_dep_aux fun k ↦ (hAk k).1
  have hAlb : LocallyBounded A := LocallyBounded.pi_dep_aux fun k ↦ (hAk k).2
  have hφ : Continuous fun z : EuclideanSpace ℝ (Fin p) × P.Choice ↦ P.forward z.2 P.last :=
    (P.continuous_forward _).comp continuous_snd
  have hrepr : P.forwardField D = fun x ↦
      (fun a ↦ (fun z : EuclideanSpace ℝ (Fin p) × P.Choice ↦ P.forward z.2 P.last) (x, a)) ''
        A x :=
    funext fun x ↦ P.forwardField_eq_image_pi D x
  refine ⟨?_, ?_, fun x ↦ ?_, fun x ↦ ?_, (hchain P.last).1, fun γ hγ ↦ ?_⟩
  · rw [hrepr]; exact locallyBounded_image_aux hAlb hφ
  · rw [hrepr]; exact hasClosedGraph_image_aux hAlb hAcg hφ
  · refine ⟨_, fun k ↦ if hk : p ≤ (k : ℕ) then ((hD k hk).nonempty (P.parentVals x k)).some
      else 0, fun k hk ↦ ?_, rfl⟩
    simp only [hk, ↓reduceDIte]
    exact Nonempty.some_mem _
  · rw [hrepr]; exact (isCompact_apply_aux hAlb hAcg x).image (hφ.comp (Continuous.prodMk_right x))
  · filter_upwards [(hchain P.last).2 γ hγ] with t ht htI
    refine ⟨(ht htI).1, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (ht htI).2 d hd

/-- The inner loop of Algorithm 3 at node `t`: for `j ∈ parents t` (in the order of the tuple),
`v[j] := v[j] + v[t] d_{tj}`. -/
noncomputable def reverseUpdate (d : P.Choice) (t : Fin q) (v : Fin q → ℝ) : Fin q → ℝ :=
  (List.finRange (P.arity t)).foldl
    (fun w i ↦ Function.update w (P.parent t i) (w (P.parent t i) + w t * d t i)) v

/-- The vector `v` of Algorithm 3 after `m` steps of the outer loop (nodes `q - 1, …, q - m`),
starting from `v = e_{q-1}`. -/
noncomputable def reverseSweep (d : P.Choice) : ℕ → Fin q → ℝ
  | 0 => Pi.single P.last 1
  | m + 1 => P.reverseUpdate d ⟨q - 1 - m, by have := P.lt; omega⟩ (reverseSweep d m)

/-- **Algorithm 3** (alg:autodiff, reverse mode): the first `p` coordinates of `v` after the outer
loop
over `t = q - 1, …, p`. -/
noncomputable def reverse (d : P.Choice) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ P.reverseSweep d (q - p) ⟨i, by have := P.lt; omega⟩

/-- Closed form of the inner loop of Algorithm 3 (parents of `t` differ from `t`). -/
theorem reverseUpdate_eq (d : P.Choice) {t : Fin q} (ht : p ≤ (t : ℕ)) (v : Fin q → ℝ) :
    P.reverseUpdate d t v = fun j ↦ v j + v t * ∑ i, if P.parent t i = j then d t i else 0 := by
  have key : ∀ (l : List (Fin (P.arity t))) (w : Fin q → ℝ),
      l.foldl (fun w i ↦ Function.update w (P.parent t i) (w (P.parent t i) + w t * d t i)) w =
        fun j ↦ w j + w t * (l.map fun i ↦ if P.parent t i = j then d t i else 0).sum := by
    intro l
    induction l with
    | nil => intro w; funext j; simp
    | cons i l ih =>
      intro w
      rw [List.foldl_cons, ih]
      funext j
      have hne : t ≠ P.parent t i := (P.parent_lt t ht i).ne'
      simp only [Function.update_apply, hne, ite_false, List.map_cons, List.sum_cons]
      by_cases h : P.parent t i = j
      · subst h; simp; ring
      · simp [Ne.symm h, h]
  rw [reverseUpdate, key]
  funext j
  rw [Fin.sum_univ_def]

/-- Loop invariant of Algorithm 3: after `m` steps, `∂x_q/∂x = ∑_{j < q - m} v[j] ∂x_j/∂x`. -/
theorem forward_last_eq_sum (d : P.Choice) (m : ℕ) (hm : m ≤ q - p) :
    P.forward d P.last =
      ∑ j : Fin q, if (j : ℕ) < q - m then P.reverseSweep d m j • P.forward d j else 0 := by
  induction m with
  | zero =>
    simp only [Nat.sub_zero, Fin.is_lt, ite_true, reverseSweep, Pi.single_apply, ite_smul,
      one_smul, zero_smul]
    simp
  | succ m ih =>
    have hq := P.lt
    set t : Fin q := ⟨q - 1 - m, by omega⟩ with ht_def
    have ht : p ≤ (t : ℕ) := by simp only [t]; omega
    have hsweep : P.reverseSweep d (m + 1) = P.reverseUpdate d t (P.reverseSweep d m) := rfl
    rw [hsweep, P.reverseUpdate_eq d ht, ih (by omega)]
    set v := P.reverseSweep d m
    set F := P.forward d
    have hpar : ∀ i, ((P.parent t i : Fin q) : ℕ) < q - (m + 1) := fun i ↦ by
      have h1 : ((P.parent t i : Fin q) : ℕ) < (t : ℕ) := P.parent_lt t ht i
      have h2 : (t : ℕ) = q - 1 - m := rfl
      omega
    have h1 : ∀ j : Fin q, (if (j : ℕ) < q - m then v j • F j else 0) =
        (if (j : ℕ) < q - (m + 1) then v j • F j else 0) + if j = t then v j • F j else 0 := by
      intro j
      have hjt : j = t ↔ (j : ℕ) = q - 1 - m := by simp [t, Fin.ext_iff]
      by_cases h1 : (j : ℕ) < q - (m + 1)
      · have : j ≠ t := fun h ↦ by rw [hjt] at h; omega
        simp [this, h1, show (j : ℕ) < q - m by omega]
      · by_cases h2 : j = t
        · subst h2
          have h3 : ((t : Fin q) : ℕ) < q - m := by show q - 1 - m < q - m; omega
          simp only [h1, h3, ↓reduceIte, zero_add]
        · have : ¬ (j : ℕ) < q - m := fun h ↦ h2 (hjt.2 (by omega))
          simp [h1, h2, this]
    have h2 : ∀ i, (∑ j : Fin q, if (j : ℕ) < q - (m + 1) then
        (if P.parent t i = j then d t i else 0) • F j else 0) = d t i • F (P.parent t i) := by
      intro i
      rw [Finset.sum_eq_single (P.parent t i)]
      · simp [hpar i]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [show F t = ∑ i, d t i • F (P.parent t i) from P.forward_of_not_lt d (not_lt.2 ht)]
    have h3 : ∀ j : Fin q, (if (j : ℕ) < q - (m + 1) then
        (v j + v t * ∑ i, if P.parent t i = j then d t i else 0) • F j else 0) =
        (if (j : ℕ) < q - (m + 1) then v j • F j else 0) + v t • ∑ i,
          (if (j : ℕ) < q - (m + 1) then (if P.parent t i = j then d t i else 0) • F j else 0) := by
      intro j
      split_ifs
      · rw [add_smul, mul_smul, Finset.sum_smul]
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ h3 j, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.smul_sum]

/-- Algorithms 2 and 3 return the same vector for every choice `d` (proof of Theorem 9, reverse
mode). -/
theorem reverse_eq_forward (d : P.Choice) : P.reverse d = P.forward d P.last := by
  have hq := P.lt
  have h := P.forward_last_eq_sum d (q - p) le_rfl
  rw [show q - (q - p) = p by omega] at h
  rw [h]
  ext i
  simp only [reverse, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin q)]
  · simp [P.forward_of_lt d (show ((⟨i, by omega⟩ : Fin q) : ℕ) < p from i.2)]
  · intro j _ hj
    by_cases hjp : (j : ℕ) < p
    · simp only [hjp, ite_true, P.forward_of_lt d hjp]
      have : (⟨j, hjp⟩ : Fin p) ≠ i := fun h ↦ hj (Fin.ext (by simp [← h]))
      simp [Ne.symm this]
    · simp [hjp]
  · simp

/-- The **backward automatic differentiation field** of Algorithm 1: the outputs of Algorithm 3 for
all
admissible choices. -/
noncomputable def backwardField (D : P.Fields) (x : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  (fun d ↦ P.reverse d) '' {d | P.Admissible D x d}

/-- The backward and forward automatic differentiation fields are equal (proof of Theorem 9,
l:autodiff). -/
theorem backwardField_eq_forwardField (D : P.Fields) : P.backwardField D = P.forwardField D := by
  funext x
  simp only [backwardField, forwardField, reverse_eq_forward]

/-- **Theorem 9** (l:autodiff) of arXiv:1909.10300v4, reverse mode: the backward automatic
differentiation field is a conservative field for `f`. -/
theorem isConservativeFieldFor_backwardField {D : P.Fields}
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsConservativeFieldFor (D k) (P.g k)) :
    IsConservativeFieldFor (P.backwardField D) P.eval :=
  P.backwardField_eq_forwardField D ▸ P.isConservativeFieldFor_forwardField hD

end Program


/-! ### Corollary 6 (without definability): integration along segments -/

section Segment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasDerivAt_segment (v w : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • v + s • w) (w - v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • v) ((-1 : ℝ) • v) t :=
    ((hasDerivAt_id t).const_sub 1).smul_const v
  have := h1.add ((hasDerivAt_id t).smul_const w)
  convert this using 1
  · rfl
  · rw [neg_one_smul, one_smul, neg_add_eq_sub]

private lemma absolutelyContinuousOnInterval_segment (v w : E) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (1 - s) • v + s • w) 0 1 := by
  have : LipschitzWith ‖w - v‖₊ (fun s : ℝ ↦ (1 - s) • v + s • w) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm,
        show (1 - a) • v + a • w - ((1 - b) • v + b • w) = (a - b) • (w - v) by
          simp only [sub_smul, smul_sub, one_smul]; abel,
        norm_smul, mul_comm, coe_nnNorm, Real.norm_eq_abs]
  exact this.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Chain rule along a segment: for almost all `t ∈ [0, 1]`, `t ↦ f((1 - t) v + t w)` is
differentiable with derivative `⟪u, w - v⟫` for every `u ∈ D((1 - t) v + t w)`. -/
theorem IsConservativeFieldFor.chainRule_segment {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) (v w : E) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ (fun s ↦ f ((1 - s) • v + s • w)) t ∧
      ∀ u ∈ D ((1 - t) • v + t • w), deriv (fun s ↦ f ((1 - s) • v + s • w)) t = ⟪u, w - v⟫ := by
  filter_upwards [hD.chainRule _ (absolutelyContinuousOnInterval_segment v w)] with t ht htI
  refine ⟨(ht htI).1, fun u hu ↦ ?_⟩
  rw [← (hasDerivAt_segment v w t).deriv]
  exact (ht htI).2 u hu

/-- Integration along segments (equation (intDfSegment)): for every `v, w` and every selection
`u t ∈ D((1 - t) v + t w)` (measurable or not), `f(w) - f(v) = ∫₀¹ ⟪u t, w - v⟫ dt`. The integrand
is
almost everywhere equal to `(f ∘ γ)'`. -/
theorem IsConservativeFieldFor.sub_eq_integral_segment {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) (v w : E) (u : ℝ → E)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ D ((1 - t) • v + t • w)) :
    f w - f v = ∫ t in (0 : ℝ)..1, ⟪u t, w - v⟫ := by
  have hac := LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux hD.locallyLipschitz
    (absolutelyContinuousOnInterval_segment v w)
  have h := hac.integral_deriv_eq_sub
  simp only [Function.comp_def, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hD.chainRule_segment v w] with t ht htI
  rw [uIoc_of_le zero_le_one] at htI
  have htI' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self htI
  exact (ht htI').2 (u t) (hu t htI')

/-- Integration along segments, `supportMax` form: `f(w) - f(v) = ∫₀¹ max_{u ∈ D((1-t)v+tw)} ⟪w - v,
u⟫ dt`. -/
theorem IsConservativeFieldFor.sub_eq_integral_supportMax_segment {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) (v w : E) :
    f w - f v = ∫ t in (0 : ℝ)..1, supportMax (D ((1 - t) • v + t • w)) (w - v) := by
  choose u hu hue using fun t : ℝ ↦
    exists_eq_supportMax (hD.isCompact ((1 - t) • v + t • w)) (hD.nonempty _) (w - v)
  rw [hD.sub_eq_integral_segment v w u fun t _ ↦ hu t]
  simp only [← hue, real_inner_comm]

end Segment

namespace Program

variable {p q : ℕ} (P : Program p q)

/-- **Corollary 6** of arXiv:1909.10300v4, without definability: the automatic differentiation field
is `{∇f}` Lebesgue almost everywhere (the backward field is the same set,
`backwardField_eq_forwardField`).
The finer statement (outside finitely many manifolds of dimension `≤ p - 1`) needs o-minimality. -/
theorem ae_eq_gradient_forwardField {D : P.Fields}
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsConservativeFieldFor (D k) (P.g k)) :
    ∀ᵐ x, DifferentiableAt ℝ P.eval x ∧ P.forwardField D x = {gradient P.eval x} :=
  (P.isConservativeFieldFor_forwardField hD).ae_eq_gradient

/-- **Corollary 6** of arXiv:1909.10300v4, equation (intDfSegment), without definability:
`f(w) - f(v) = ∫₀¹ ⟪D_f((1 - t) v + t w), w - v⟫ dt` for every `v, w` and every selection of `D_f`.
-/
theorem eval_sub_eq_integral {D : P.Fields}
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsConservativeFieldFor (D k) (P.g k))
    (v w : EuclideanSpace ℝ (Fin p)) (u : ℝ → EuclideanSpace ℝ (Fin p))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ P.forwardField D ((1 - t) • v + t • w)) :
    P.eval w - P.eval v = ∫ t in (0 : ℝ)..1, ⟪u t, w - v⟫ :=
  (P.isConservativeFieldFor_forwardField hD).sub_eq_integral_segment v w u hu

end Program

/-! ### Remark after Theorem 9: AD fields need not be convex -/

/-- The unit simplex `Δ = {v ∈ ℝ² | v₀, v₁ ≥ 0, v₀ + v₁ = 1}`. -/
def simplex2 : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 = 1}

/-- `max (x₀, x₁)` on `ℝ²`. -/
noncomputable def max2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max (x 0) (x 1)

/-- The convex subdifferential of `max2`. -/
noncomputable def maxSubdiff (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if x 1 < x 0 then {EuclideanSpace.single 0 1}
  else if x 0 < x 1 then {EuclideanSpace.single 1 1} else simplex2

/-- The convex subdifferential of `|·|`, `conv (absField s)`. -/
noncomputable def absSubdiff (s : ℝ) : Set ℝ := convexHull ℝ (absField s)

/-- `∂|·|(0) = [-1, 1]`. -/
theorem absSubdiff_zero : absSubdiff 0 = Icc (-1) 1 := by
  rw [absSubdiff, absField]
  simp only [lt_irrefl, ite_false]
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]

/-- The convex subdifferential of `|·|` is a conservative field. -/
theorem isConservativeFieldFor_absSubdiff : IsConservativeFieldFor absSubdiff fun x ↦ |x| :=
  isConservativeFieldFor_absField.convexHull

/-- `⟪v, ·⟫ᵀ w = w v`. -/
theorem adjoint_innerSL_apply_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) (w : ℝ) : ContinuousLinearMap.adjoint (innerSL ℝ v) w = w • v := by
  rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]

/-- The set `{t v | t ∈ [-1, 1], v ∈ Δ}` of the remark after Theorem 9. -/
def remarkSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ∃ t ∈ Icc (-1 : ℝ) 1, ∃ v ∈ simplex2, u = t • v}

/-- Remark after Theorem 9 of arXiv:1909.10300v4: the chain-rule field (Lemma 6) of `|max(x, y)|`
built from the convex subgradients of `|·|` and `max` is `{t v | t ∈ [-1, 1], v ∈ Δ}` at `0`. -/
theorem outerChainField_absMax_zero :
    outerChainField (fun x ↦ innerSL ℝ '' maxSubdiff x) absSubdiff max2 0 = remarkSet := by
  have hm : maxSubdiff 0 = simplex2 := by simp [maxSubdiff]
  have ha : absSubdiff (max2 0) = Icc (-1) 1 := by simp [max2, absSubdiff_zero]
  ext u
  simp only [outerChainField, hm, ha, mem_image, remarkSet, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, t, ht, rfl⟩
    exact ⟨t, ht, v, hv, adjoint_innerSL_apply_aux v t⟩
  · rintro ⟨t, ht, v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, t, ht, (adjoint_innerSL_apply_aux v t).symm⟩

/-- Remark after Theorem 9 of arXiv:1909.10300v4: `{t v | t ∈ [-1, 1], v ∈ Δ}` is not convex
(`e₀` and `-e₁` belong to it, their midpoint does not). -/
theorem not_convex_remarkSet : ¬ Convex ℝ remarkSet := by
  intro h
  have ha : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ remarkSet :=
    ⟨1, by norm_num, EuclideanSpace.single 0 1, by simp [simplex2], by simp⟩
  have hb : (-1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ remarkSet :=
    ⟨-1, by norm_num, EuclideanSpace.single 1 1, by simp [simplex2], rfl⟩
  obtain ⟨t, -, v, ⟨-, -, hv⟩, he⟩ := h ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) he
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) he
  simp at h0 h1
  have : t * (v 0 + v 1) = 0 := by linarith
  rw [hv, mul_one] at this
  subst this
  norm_num at h0

/-- The basis vectors belong to the simplex. -/
theorem single_mem_simplex2 (i : Fin 2) : EuclideanSpace.single i (1 : ℝ) ∈ simplex2 := by
  fin_cases i <;> simp [simplex2]

/-- The simplex lies in the unit ball. -/
theorem simplex2_subset_closedBall : simplex2 ⊆ Metric.closedBall 0 1 := by
  rintro v ⟨h0, h1, hs⟩
  rw [mem_closedBall_zero_iff]
  have hsq : ‖v‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg v) zero_le_one two_ne_zero).1 hsq

/-- Values of `maxSubdiff` lie in the simplex. -/
theorem maxSubdiff_subset_simplex2 (x : EuclideanSpace ℝ (Fin 2)) : maxSubdiff x ⊆ simplex2 := by
  unfold maxSubdiff
  split_ifs
  · exact singleton_subset_iff.2 (single_mem_simplex2 0)
  · exact singleton_subset_iff.2 (single_mem_simplex2 1)
  · exact subset_rfl

/-- `maxSubdiff` has closed graph. -/
theorem hasClosedGraph_maxSubdiff : HasClosedGraph maxSubdiff := by
  have hc : ∀ i : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      z.1 i := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have hc' : ∀ i : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      z.2 i := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have : {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.2 ∈ maxSubdiff z.1} =
      {z | z.1 1 ≤ z.1 0 ∧ z.2 = EuclideanSpace.single 0 1} ∪
      {z | z.1 0 ≤ z.1 1 ∧ z.2 = EuclideanSpace.single 1 1} ∪
      {z | z.1 0 = z.1 1 ∧ 0 ≤ z.2 0 ∧ 0 ≤ z.2 1 ∧ z.2 0 + z.2 1 = 1} := by
    ext ⟨x, v⟩
    simp only [maxSubdiff, simplex2, mem_ofPred_eq, mem_union]
    rcases lt_trichotomy (x 1) (x 0) with h | h | h
    · simp only [h, ↓reduceIte, mem_singleton_iff, h.le, true_and, not_le.2 h, false_and,
        or_false, h.ne', false_and]
    · have h0 := single_mem_simplex2 0
      have h1 := single_mem_simplex2 1
      simp only [simplex2, mem_ofPred_eq] at h0 h1
      simp only [h, lt_irrefl, ↓reduceIte, mem_ofPred_eq, le_refl, true_and]
      constructor
      · intro hv; exact Or.inr hv
      · rintro ((rfl | rfl) | hv)
        · exact h0
        · exact h1
        · exact hv
    · simp only [not_lt.2 h.le, h, ↓reduceIte, mem_singleton_iff, h.le, true_and, not_le.2 h,
        false_and, false_or, h.ne, or_false]
  rw [HasClosedGraph, this]
  refine (((isClosed_le (hc 1) (hc 0)).inter (isClosed_eq continuous_snd continuous_const)).union
    ((isClosed_le (hc 0) (hc 1)).inter (isClosed_eq continuous_snd continuous_const))).union
    ((isClosed_eq (hc 0) (hc 1)).inter ((isClosed_le continuous_const (hc' 0)).inter
      ((isClosed_le continuous_const (hc' 1)).inter
        (isClosed_eq ((hc' 0).add (hc' 1)) continuous_const))))

private lemma hasDerivAt_max_zero_of_eq {h : ℝ → ℝ} {t : ℝ} (hh : HasDerivAt h 0 t) (h0 : h t = 0) :
    HasDerivAt (fun s ↦ max (h s) 0) 0 t := by
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsBigO.trans_isLittleO
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ ?_))
    (hasDerivAt_iff_isLittleO.1 hh))
  simp only [h0, smul_zero, sub_zero, Real.norm_eq_abs, one_mul, max_self]
  rcases le_total (h s) 0 with hs | hs
  · rw [max_eq_right hs]; simp
  · rw [max_eq_left hs]

/-- The convex subdifferential of `max` is a conservative field for `max2`. -/
theorem isConservativeFieldFor_maxSubdiff : IsConservativeFieldFor maxSubdiff max2 := by
  have hcl := hasClosedGraph_maxSubdiff
  have hb : Bornology.IsBounded simplex2 :=
    Metric.isBounded_closedBall.subset simplex2_subset_closedBall
  refine ⟨fun x ↦ ⟨univ, univ_mem,
      hb.subset (iUnion₂_subset fun y _ ↦ maxSubdiff_subset_simplex2 y)⟩,
    hcl, fun x ↦ ?_, fun x ↦ Metric.isCompact_of_isClosed_isBounded (hcl.isClosed_apply x)
      (hb.subset (maxSubdiff_subset_simplex2 x)), ?_, fun γ hγ ↦ ?_⟩
  · unfold maxSubdiff
    split_ifs
    · exact singleton_nonempty _
    · exact singleton_nonempty _
    · exact ⟨_, single_mem_simplex2 0⟩
  · refine (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).locallyLipschitz (K := 1)
    simp only [max2, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← Real.dist_eq]; exact PiLp.dist_apply_le a b 0
    · rw [← Real.dist_eq]; exact PiLp.dist_apply_le a b 1
  · filter_upwards [ae_differentiableAt_euclidean_aux hγ,
      ae_deriv_eq_zero_of_eq (fun s ↦ γ s 1 - γ s 0) 0] with t hd hz htI
    have hd := hd htI
    have hdi := differentiableAt_euclidean.1 hd
    have hγi : ∀ i, HasDerivAt (fun s ↦ γ s i) (deriv γ t i) t := fun i ↦ by
      rw [deriv_euclidean_apply_aux hd]; exact (hdi i).hasDerivAt
    have hfun : max2 ∘ γ = fun s ↦ max (γ s 0) (γ s 1) := rfl
    rcases lt_trichotomy (γ t 1) (γ t 0) with h | h | h
    · have hev : (fun s ↦ max (γ s 0) (γ s 1)) =ᶠ[𝓝 t] fun s ↦ γ s 0 := by
        have hc : ContinuousAt (fun s ↦ γ s 0 - γ s 1) t := ((hdi 0).sub (hdi 1)).continuousAt
        filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.2 h))] with s hs
        exact max_eq_left (sub_pos.1 hs).le
      have hder : HasDerivAt (max2 ∘ γ) (deriv γ t 0) t := (hγi 0).congr_of_eventuallyEq hev
      refine ⟨hder.differentiableAt, fun v hv ↦ ?_⟩
      simp only [maxSubdiff, h, ↓reduceIte, mem_singleton_iff] at hv
      rw [hder.deriv, hv, EuclideanSpace.inner_single_left]; simp
    · have hz' := hz (by simp [h])
      have hsub : HasDerivAt (fun s ↦ γ s 1 - γ s 0) (deriv γ t 1 - deriv γ t 0) t :=
        (hγi 1).sub (hγi 0)
      have h10' : deriv γ t 1 - deriv γ t 0 = 0 := by rw [← hsub.deriv]; exact hz'
      have h10 : deriv γ t 1 = deriv γ t 0 := by linarith
      have hh : HasDerivAt (fun s ↦ γ s 1 - γ s 0) 0 t := h10' ▸ hsub
      have hm := hasDerivAt_max_zero_of_eq hh (by simp [h])
      have hder : HasDerivAt (max2 ∘ γ) (deriv γ t 0 + 0) t := by
        refine ((hγi 0).add hm).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
        show max (γ s 0) (γ s 1) = γ s 0 + max (γ s 1 - γ s 0) 0
        rcases le_total (γ s 1) (γ s 0) with hs | hs
        · rw [max_eq_left hs, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hs, max_eq_left (by linarith)]; ring
      refine ⟨hder.differentiableAt, fun v hv ↦ ?_⟩
      simp only [maxSubdiff, h, lt_irrefl, ↓reduceIte] at hv
      obtain ⟨-, -, hs⟩ := hv
      rw [hder.deriv, PiLp.inner_apply, Fin.sum_univ_two, h10]
      simp only [Real.inner_apply, add_zero]
      rw [← add_mul, hs, one_mul]
    · have hev : (fun s ↦ max (γ s 0) (γ s 1)) =ᶠ[𝓝 t] fun s ↦ γ s 1 := by
        have hc : ContinuousAt (fun s ↦ γ s 1 - γ s 0) t := ((hdi 1).sub (hdi 0)).continuousAt
        filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.2 h))] with s hs
        exact max_eq_right (sub_pos.1 hs).le
      have hder : HasDerivAt (max2 ∘ γ) (deriv γ t 1) t := (hγi 1).congr_of_eventuallyEq hev
      refine ⟨hder.differentiableAt, fun v hv ↦ ?_⟩
      simp only [maxSubdiff, not_lt.2 h.le, h, ↓reduceIte, mem_singleton_iff] at hv
      rw [hder.deriv, hv, EuclideanSpace.inner_single_left]; simp

/-- Remark after Theorem 9 of arXiv:1909.10300v4: the chain-rule field of `|max(x, y)|` (Lemma 6,
from
the convex subgradients of `max` and `|·|`) is a conservative field for `|max(x, y)|`. -/
theorem isConservativeFieldFor_absMax :
    IsConservativeFieldFor (outerChainField (fun x ↦ innerSL ℝ '' maxSubdiff x) absSubdiff max2)
      fun x ↦ |max2 x| := by
  have h := isConservativeFieldFor_maxSubdiff
  have hφ : Continuous fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      innerSL ℝ z.2 := (innerSL ℝ).continuous.comp continuous_snd
  exact isConservativeFieldFor_outerChainField h.isConservativeMappingFor
    (locallyBounded_image_aux h.locallyBounded hφ)
    (hasClosedGraph_image_aux h.locallyBounded h.hasClosedGraph hφ)
    (fun x ↦ (h.nonempty x).image _) isConservativeFieldFor_absSubdiff

/-! ### Example 4 and §5.2: the choices of `D_6(0)` for `|·|` -/

/-- A set valued map with closed graph equal to `{sign x}` away from `0` must contain `-1` and `1`
at
`0`. -/
theorem closedGraph_abs_mem {D : ℝ → Set ℝ} (hD : HasClosedGraph D) (hpos : ∀ x, 0 < x → 1 ∈ D x)
    (hneg : ∀ x, x < 0 → -1 ∈ D x) : (-1 : ℝ) ∈ D 0 ∧ (1 : ℝ) ∈ D 0 := by
  have hx : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, ?_⟩
  · refine hD.mem_of_tendsto (by simpa using hx.neg) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ hneg _ ?_)
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    simp only [one_div] at *
    linarith
  · exact hD.mem_of_tendsto hx tendsto_const_nhds
      (Eventually.of_forall fun n ↦ hpos _ (by positivity))

/-- §5.2 of arXiv:1909.10300v4 suggests `D_6(0) = {0}` or `D_6(0) = [0, 1]` for `g_6 = |·|`: with
`D_6(x) = {sign x}` elsewhere, neither has closed graph, so neither is a conservative field in the
sense of
the paper's standing assumptions (`D_6(0)` must contain `{-1, 1}`). -/
theorem not_hasClosedGraph_absZero (K : Set ℝ) (hK : K = {0} ∨ K = Icc 0 1) :
    ¬ HasClosedGraph fun x : ℝ ↦ if 0 < x then {1} else if x < 0 then {-1} else K := by
  intro h
  have := (closedGraph_abs_mem h (fun x hx ↦ by simp [hx])
    (fun x hx ↦ by simp [hx, not_lt.2 hx.le])).1
  simp only [lt_irrefl, ↓reduceIte] at this
  rcases hK with rfl | rfl <;> norm_num at this

end SVaiterLib.Conservative
