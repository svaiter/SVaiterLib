import SVaiterLib.Conservative.AutoDiff

/-!
# Nonsmooth backpropagation is conservative

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4, §6.2.

## Main definitions

* `SVaiterLib.Conservative.FFNet`: feedforward architectures with coordinatewise activations;
  `FFNet.predictor` is `g(w, x)` of (eq:predictorDeepLearning), weights concatenated in `w`.
* `FFNet.program`: the program of Lemma 7 (Algorithm 1) computing `f_i(w) = l(g(w, x_i), y_i)`.
* `FFNet.bpField`: the backpropagation field `BP_{f_i}`, reverse mode (Algorithm 3) on that
  program; `FFNet.bpEmpLoss`: `BP_J = (1/n) ∑ᵢ BP_{f_i}`.

## Main results

* `FFNet.program_eval`: Lemma 7.
* `FFNet.isConservativeFieldFor_bpField`, `FFNet.isConservativeFieldFor_bpEmpLoss`,
  `FFNet.ae_eq_gradient_bpField`, `FFNet.ae_eq_gradient_bpEmpLoss`,
  `FFNet.empLoss_sub_eq_integral`: Corollary 7 (l:BP) without its definability part.
* `isConservativeFieldFor_reluField`, `isConservativeFieldFor_sqLoss`,
  `isConservativeFieldFor_bpEmpLoss_reluNet_sqLoss`: ReLU and the square loss;
  `not_isConservativeFieldFor_reluZeroField`: `D(0) = {0}` has no closed graph.

## Implementation notes

Corollary 7 is derived from Theorem 9 through the program of Lemma 7. Its nodes are the weights
(inputs), the data `x_i` (constant nodes with no parent), one node per neuron with elementary
function `σ_j (⟪row, a_{j-1}⟫ + bias)` of the row, bias and previous activations, and the loss
node. The field of a neuron node is the outer chain rule (Lemma 6) `{s ∇A(u) | s ∈ D_σ(A u)}`, `A`
the affine part (`outerChainField_affine_eq`, with the explicit gradient `gradAffine`); this is
what backpropagation computes through the pair "affine, activation".

General (vector-valued) activations are in `SVaiterLib.Conservative.BackpropGeneral`;
definability in `SVaiterLib.Conservative.DefinableAD`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace SVaiterLib.Conservative

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The graph of a continuous map, as a set valued map, is closed. -/
theorem hasClosedGraph_singleton_aux {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {φ : X → Y} (hφ : Continuous φ) : HasClosedGraph fun x ↦ ({φ x} : Set Y) :=
  isClosed_eq continuous_snd (hφ.comp continuous_fst)

/-- A continuous map, as a set valued map, is locally bounded. -/
theorem locallyBounded_singleton_aux {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] {φ : X → Y} (hφ : Continuous φ) : LocallyBounded fun x ↦ ({φ x} : Set Y) := by
  have h := locallyBounded_image_aux (X := X) (Y := ℝ)
    (locallyBounded_const_aux (Bornology.isBounded_singleton (x := (0 : ℝ))))
    (φ := fun z : X × ℝ ↦ φ z.1) (hφ.comp continuous_fst)
  simpa only [image_singleton] using h

/-- The derivative of a `C¹` map is a conservative mapping for it. -/
theorem isConservativeMappingFor_fderiv {G : E → F'} (hG : ContDiff ℝ 1 G) :
    IsConservativeMappingFor (fun x ↦ {fderiv ℝ G x}) G where
  locallyLipschitz := hG.locallyLipschitz
  chainRule γ hγ := by
    filter_upwards [ae_differentiableAt_of_absolutelyContinuousOnInterval_aux hγ] with t ht htI
    have h := ((hG.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (ht htI).hasDerivAt
    refine ⟨h.differentiableAt, ?_⟩
    rintro _ rfl
    exact h.deriv

/-- The gradient `{G x}` of a function with continuous gradient is a conservative field for it. -/
theorem isConservativeFieldFor_of_hasFDerivAt {f : E → ℝ} {G : E → E}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x) (hG : Continuous G) :
    IsConservativeFieldFor (fun x ↦ {G x}) f := by
  have hd : fderiv ℝ f = fun x ↦ innerSL ℝ (G x) := funext fun x ↦ (hf x).fderiv
  have hC : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.2
    ⟨fun x ↦ (hf x).differentiableAt, hd ▸ (innerSL ℝ).continuous.comp hG⟩
  refine ⟨locallyBounded_singleton_aux hG, hasClosedGraph_singleton_aux hG,
    fun x ↦ singleton_nonempty _, fun x ↦ isCompact_singleton, hC.locallyLipschitz,
    fun γ hγ ↦ ?_⟩
  filter_upwards [(isConservativeMappingFor_fderiv hC).chainRule γ hγ] with t ht htI
  refine ⟨(ht htI).1, ?_⟩
  rintro _ rfl
  rw [(ht htI).2 _ rfl, hd, innerSL_apply_apply]

end Smooth

/-! ### Instances: ReLU and the square loss -/

/-- ReLU, `t ↦ max t 0`. -/
noncomputable def relu (x : ℝ) : ℝ := max x 0

/-- `{relu'}` away from `0`, `{0, 1}` at `0` (all limits of gradients). -/
noncomputable def reluBool (x : ℝ) : Set ℝ := if 0 < x then {1} else if x < 0 then {0} else {0, 1}

/-- The ReLU field with `D(0) = [0, 1]` (the Clarke subdifferential of ReLU). -/
noncomputable def reluField (x : ℝ) : Set ℝ := if 0 < x then {1} else if x < 0 then {0} else Icc 0 1

/-- The ReLU "field" with `D(0) = {0}`, the usual implementation choice; it has no closed graph. -/
noncomputable def reluZeroField (x : ℝ) : Set ℝ := if 0 < x then {1} else {0}

/-- `reluBool` takes values in `[0, 1]`. -/
theorem reluBool_subset (x : ℝ) : reluBool x ⊆ Icc 0 1 := by
  unfold reluBool; split_ifs <;> intro v hv <;> simp at hv <;> rcases hv with rfl | rfl <;>
    norm_num

/-- `reluBool` has closed graph. -/
theorem hasClosedGraph_reluBool : HasClosedGraph reluBool := by
  have : {p : ℝ × ℝ | p.2 ∈ reluBool p.1} = Ici 0 ×ˢ {1} ∪ Iic 0 ×ˢ {0} := by
    ext ⟨x, v⟩
    simp only [mem_ofPred_eq, reluBool, mem_union, mem_prod, mem_Ici, mem_Iic, mem_singleton_iff]
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [h, not_lt.2 h.le, h.le, not_le.2 h]
    · simp; tauto
    · simp [h, h.le, not_le.2 h]
  rw [HasClosedGraph, this]
  exact (isClosed_Ici.prod isClosed_singleton).union (isClosed_Iic.prod isClosed_singleton)

private lemma abs_relu_le (y : ℝ) : |relu y| ≤ |y| := by
  unfold relu
  rcases le_total y 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]

/-- `reluBool` is a conservative field for ReLU. -/
theorem isConservativeFieldFor_reluBool : IsConservativeFieldFor reluBool relu where
  locallyBounded x := ⟨univ, univ_mem, (Metric.isBounded_Icc (0 : ℝ) 1).subset
    (iUnion₂_subset fun y _ ↦ reluBool_subset y)⟩
  hasClosedGraph := hasClosedGraph_reluBool
  nonempty x := by unfold reluBool; split_ifs <;> simp
  isCompact x := by unfold reluBool; split_ifs <;> exact (toFinite _).isCompact
  locallyLipschitz := by
    refine (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).locallyLipschitz (K := 1)
    simp only [relu, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_max_sub_max_le_abs a b 0
  chainRule γ hγ := by
    filter_upwards [hγ.ae_differentiableAt, ae_deriv_eq_zero_of_eq γ 0] with t hd hz ht
    have hd := hd (by rwa [uIcc_of_le zero_le_one])
    have hfun : relu ∘ γ = fun s ↦ relu (γ s) := rfl
    rcases lt_trichotomy (γ t) 0 with h | h | h
    · have hev : (fun s ↦ relu (γ s)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with s hs
        simp [relu, hs.le]
      have hder : HasDerivAt (relu ∘ γ) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      refine ⟨hder.differentiableAt, fun v hv ↦ ?_⟩
      simp only [reluBool, not_lt.2 h.le, h, ite_false, ite_true, mem_singleton_iff] at hv
      rw [hder.deriv, hv, inner_zero_left]
    · have hγ0 := hz h ▸ hd.hasDerivAt
      have hder : HasDerivAt (relu ∘ γ) 0 t := by
        refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsBigO.trans_isLittleO
          (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ ?_))
          (hasDerivAt_iff_isLittleO.1 hγ0))
        simp only [Function.comp_apply, h, smul_zero, sub_zero, Real.norm_eq_abs, one_mul]
        simpa [relu] using abs_relu_le (γ s)
      refine ⟨hder.differentiableAt, fun v _ ↦ ?_⟩
      rw [hder.deriv, hz h, inner_zero_right]
    · have hev : (fun s ↦ relu (γ s)) =ᶠ[𝓝 t] γ := by
        filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with s hs
        simp [relu, hs.le]
      have hder : HasDerivAt (relu ∘ γ) (deriv γ t) t := hd.hasDerivAt.congr_of_eventuallyEq hev
      refine ⟨hder.differentiableAt, fun v hv ↦ ?_⟩
      simp only [reluBool, h, ite_true, mem_singleton_iff] at hv
      rw [hder.deriv, hv, Real.inner_apply, one_mul]

/-- The ReLU field with `D(0) = [0, 1]` is a conservative field for ReLU (instance for Corollary 7).
-/
theorem isConservativeFieldFor_reluField : IsConservativeFieldFor reluField relu := by
  have h := isConservativeFieldFor_reluBool.convexHull
  have he : (fun x ↦ convexHull ℝ (reluBool x)) = reluField := by
    funext x
    unfold reluBool reluField
    split_ifs
    · exact convexHull_singleton 1
    · exact convexHull_singleton 0
    · rw [convexHull_pair, segment_eq_Icc zero_le_one]
  rwa [he] at h

/-- `D(0) = {0}`, `D(x) = {relu'(x)}` otherwise, is not a conservative field for ReLU: its graph is
not closed. Backpropagation with `relu'(0) = 0` still returns elements of the field built from
`reluField` (the choice `0 ∈ [0, 1]`). -/
theorem not_isConservativeFieldFor_reluZeroField : ¬ IsConservativeFieldFor reluZeroField relu := by
  intro h
  have hx : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := h.hasClosedGraph.mem_of_tendsto hx (tendsto_const_nhds (x := (1 : ℝ)))
    (Eventually.of_forall fun n ↦ by
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [reluZeroField, hp, ↓reduceIte, mem_singleton_iff])
  simp [reluZeroField] at this

/-- The square loss `l(a, y) = ‖a - y‖² / 2`. -/
noncomputable def sqLoss {m : ℕ} (y a : EuclideanSpace ℝ (Fin m)) : ℝ := ‖a - y‖ ^ 2 / 2

/-- `{a - y}` is a conservative field for the square loss. -/
theorem isConservativeFieldFor_sqLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    IsConservativeFieldFor (fun a ↦ {a - y}) (sqLoss y) := by
  refine isConservativeFieldFor_of_hasFDerivAt (fun a ↦ ?_) (continuous_id.sub continuous_const)
  have h := HasFDerivAt.const_smul (((hasFDerivAt_id a).sub_const y).norm_sq) (1 / 2 : ℝ)
  have hf : sqLoss y = fun x ↦ (1 / 2 : ℝ) • ‖id x - y‖ ^ 2 := by
    funext x; simp [sqLoss]; ring
  rw [hf]
  convert h using 1
  ext v
  simp

/-! ### Feedforward networks -/

/-- A feedforward network architecture (§6.2, (eq:predictorDeepLearning)): `L` layers, widths
`n 0` (input) and `n (j + 1)` (output of layer `j < L`), and the activation `σ j : ℝ → ℝ` of layer
`j`,
applied coordinatewise. -/
structure FFNet where
  L : ℕ
  n : ℕ → ℕ
  σ : ℕ → ℝ → ℝ

namespace FFNet

variable (N : FFNet)

/-- Number of weights: layer `j` has an `n (j+1) × n j` matrix and a bias in `ℝ^{n (j+1)}`. -/
abbrev numParams : ℕ := ∑ j : Fin N.L, N.n (j.val + 1) * (N.n j.val + 1)

/-- Number of activation values, layers `0, …, L` (layer `0` is the input). -/
abbrev numNeurons : ℕ := ∑ j : Fin (N.L + 1), N.n j.val

/-- Position in the concatenated weight vector `w` of the entry `(r, c)` of layer `j` (`c = n j` is
the bias). -/
def paramIdx (j : Fin N.L) (r : Fin (N.n (j.val + 1))) (c : Fin (N.n j.val + 1)) :
    Fin N.numParams :=
  finSigmaFinEquiv ⟨j, finProdFinEquiv (r, c)⟩

/-- Distinct entries of a row have distinct positions. -/
theorem paramIdx_injective (j : Fin N.L) (r : Fin (N.n (j.val + 1))) :
    Function.Injective (N.paramIdx j r) := by
  intro c c' h
  have := finSigmaFinEquiv.injective h
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact (Prod.mk.inj (finProdFinEquiv.injective this)).2

/-- The activations of layer `j`: `a_0 = x`, `a_{j+1} = σ_j (W_j a_j + b_j)` coordinatewise. -/
noncomputable def layer (w : EuclideanSpace ℝ (Fin N.numParams))
    (x : EuclideanSpace ℝ (Fin (N.n 0))) : (j : ℕ) → Fin (N.n j) → ℝ
  | 0 => fun c ↦ x c
  | j + 1 => fun r ↦ if h : j < N.L then
      N.σ j (∑ c : Fin (N.n j), w (N.paramIdx ⟨j, h⟩ r c.castSucc) * layer w x j c +
        w (N.paramIdx ⟨j, h⟩ r (Fin.last _)))
    else 0

/-- The predictor `g(w, x) = σ_L(A_L(… σ_1(A_1 x)))` of (eq:predictorDeepLearning), with weights
concatenated in `w`. -/
noncomputable def predictor (w : EuclideanSpace ℝ (Fin N.numParams))
    (x : EuclideanSpace ℝ (Fin (N.n 0))) : EuclideanSpace ℝ (Fin (N.n N.L)) :=
  WithLp.toLp 2 (N.layer w x N.L)

/-! #### The program of Lemma 7 -/

/-- Nodes of the program of Lemma 7: weights (inputs), activations of layers `0..L`, loss. -/
abbrev Node := Fin N.numParams ⊕ ((Σ j : Fin (N.L + 1), Fin (N.n j.val)) ⊕ Unit)

/-- Number of nodes of the program of Lemma 7. -/
abbrev numNodes : ℕ := N.numParams + (N.numNeurons + 1)

/-- Numbering of the nodes: weights, then activations layer by layer, then the loss. -/
def nodeEquiv : N.Node ≃ Fin N.numNodes :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finSigmaFinEquiv finOneEquiv.symm).trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- The node of a weight. -/
def paramNode (i : Fin N.numParams) : Fin N.numNodes := N.nodeEquiv (Sum.inl i)

/-- The node of the activation `c` of layer `j`. -/
def actNode (j : Fin (N.L + 1)) (c : Fin (N.n j.val)) : Fin N.numNodes :=
  N.nodeEquiv (Sum.inr (Sum.inl ⟨j, c⟩))

/-- Index of a weight node. -/
theorem paramNode_val (i : Fin N.numParams) : (N.paramNode i : ℕ) = i := by
  simp [paramNode, nodeEquiv]

/-- Index of an activation node. -/
theorem actNode_val (j : Fin (N.L + 1)) (c : Fin (N.n j.val)) :
    (N.actNode j c : ℕ) = N.numParams + (finSigmaFinEquiv (⟨j, c⟩ : Σ j : Fin (N.L + 1),
      Fin (N.n j.val)) : ℕ) := by
  simp [actNode, nodeEquiv]

/-- Index of the loss node (the last one). -/
theorem lossNode_val : (N.nodeEquiv (Sum.inr (Sum.inr ())) : ℕ) = N.numParams + N.numNeurons := by
  simp [nodeEquiv]

/-- Number of parents: none for weights and inputs, row, bias and previous layer for a neuron, last
layer for the loss. -/
def nodeArity : N.Node → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => 0
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, _⟩) => (N.n j + 1) + N.n j
  | Sum.inr (Sum.inr _) => N.n N.L

/-- Parents of a node. -/
def nodeParent : (v : N.Node) → Fin (N.nodeArity v) → Fin N.numNodes
  | Sum.inl _ => Fin.elim0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => Fin.elim0
  | Sum.inr (Sum.inl ⟨⟨j + 1, h⟩, r⟩) => Fin.addCases
      (fun c : Fin (N.n j + 1) ↦ N.paramNode (N.paramIdx ⟨j, by omega⟩ r c))
      (fun c : Fin (N.n j) ↦ N.actNode ⟨j, by omega⟩ c)
  | Sum.inr (Sum.inr _) => fun c ↦ N.actNode (Fin.last N.L) c

/-- The affine part of a neuron of layer `j + 1`, as a function of the values of its parents
(row of weights and bias, then the activations of layer `j`). -/
noncomputable def affine (j : ℕ) (u : EuclideanSpace ℝ (Fin ((N.n j + 1) + N.n j))) : ℝ :=
  ∑ c : Fin (N.n j), u (Fin.castAdd (N.n j) c.castSucc) * u (Fin.natAdd (N.n j + 1) c) +
    u (Fin.castAdd (N.n j) (Fin.last _))

/-- Elementary functions: the input data `x_c` (constants) on layer `0`, `σ_j ∘ affine` for a
neuron of layer `j + 1`, the loss `ℓ` on the last node. -/
noncomputable def nodeG (x : EuclideanSpace ℝ (Fin (N.n 0)))
    (ℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ) :
    (v : N.Node) → EuclideanSpace ℝ (Fin (N.nodeArity v)) → ℝ
  | Sum.inl _ => fun _ ↦ 0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, c⟩) => fun _ ↦ x c
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, _⟩) => fun u ↦ N.σ j (N.affine j u)
  | Sum.inr (Sum.inr _) => ℓ

/-- Weight nodes are distinct. -/
theorem paramNode_injective : Function.Injective N.paramNode := fun _ _ h ↦
  Sum.inl_injective (N.nodeEquiv.injective h)

/-- Activation nodes of a layer are distinct. -/
theorem actNode_injective (j : Fin (N.L + 1)) : Function.Injective (N.actNode j) := by
  intro c c' h
  have := N.nodeEquiv.injective h
  simpa using this

/-- Activation nodes of layer `j` come before those of layer `j + 1`. -/
theorem finSigma_lt (j : ℕ) (hj : j + 1 < N.L + 1) (c : Fin (N.n j)) (r : Fin (N.n (j + 1))) :
    (finSigmaFinEquiv (⟨⟨j, by omega⟩, c⟩ : Σ j : Fin (N.L + 1), Fin (N.n j.val)) : ℕ) <
      finSigmaFinEquiv (⟨⟨j + 1, hj⟩, r⟩ : Σ j : Fin (N.L + 1), Fin (N.n j.val)) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  simp only [Fin.sum_univ_castSucc (n := j), Fin.val_castLE, Fin.val_castSucc, Fin.val_last]
  have := c.2
  omega

/-- Parents form tuples without repetition. -/
theorem nodeParent_injective (v : N.Node) : Function.Injective (N.nodeParent v) := by
  match v with
  | Sum.inl _ => exact fun a ↦ a.elim0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => exact fun a ↦ a.elim0
  | Sum.inr (Sum.inl ⟨⟨j + 1, h⟩, r⟩) =>
    intro a b hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [nodeParent, Fin.addCases_left] at hab
        rw [N.paramIdx_injective _ _ (N.paramNode_injective hab)]
      | right b =>
        simp only [nodeParent, Fin.addCases_left, Fin.addCases_right] at hab
        have := congrArg Fin.val hab
        rw [paramNode_val, actNode_val] at this
        have := (N.paramIdx ⟨j, by omega⟩ r a).2
        omega
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [nodeParent, Fin.addCases_left, Fin.addCases_right] at hab
        have := congrArg Fin.val hab
        rw [paramNode_val, actNode_val] at this
        have := (N.paramIdx ⟨j, by omega⟩ r b).2
        omega
      | right b =>
        simp only [nodeParent, Fin.addCases_right] at hab
        rw [N.actNode_injective _ hab]
  | Sum.inr (Sum.inr _) => exact fun _ _ hab ↦ N.actNode_injective _ hab

/-- Parents come before their child. -/
theorem nodeParent_lt (v : N.Node) (hv : N.numParams ≤ (N.nodeEquiv v : ℕ))
    (i : Fin (N.nodeArity v)) : N.nodeParent v i < N.nodeEquiv v := by
  match v with
  | Sum.inl a =>
    have : (N.nodeEquiv (Sum.inl a) : ℕ) = a := N.paramNode_val a
    have := a.2
    omega
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => exact i.elim0
  | Sum.inr (Sum.inl ⟨⟨j + 1, h⟩, r⟩) =>
    rw [Fin.lt_def]
    have hv : (N.nodeEquiv (Sum.inr (Sum.inl ⟨⟨j + 1, h⟩, r⟩)) : ℕ) = _ := N.actNode_val _ r
    rw [hv]
    induction i using Fin.addCases with
    | left c =>
      simp only [nodeParent, Fin.addCases_left, paramNode_val]
      have := (N.paramIdx ⟨j, by omega⟩ r c).2
      omega
    | right c =>
      simp only [nodeParent, Fin.addCases_right, actNode_val]
      have := N.finSigma_lt j h c r
      omega
  | Sum.inr (Sum.inr _) =>
    have key : ∀ c : Fin (N.n N.L),
        (N.actNode (Fin.last N.L) c : ℕ) < N.numParams + N.numNeurons := fun c ↦ by
      rw [actNode_val]
      have : (finSigmaFinEquiv (⟨Fin.last N.L, c⟩ : Σ j : Fin (N.L + 1), Fin (N.n j.val)) : ℕ) <
        N.numNeurons := (finSigmaFinEquiv _).2
      omega
    rw [Fin.lt_def, N.lossNode_val]
    exact key i

/-- **Lemma 7**, the program. -/
noncomputable def program (x : EuclideanSpace ℝ (Fin (N.n 0)))
    (ℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ) : Program N.numParams N.numNodes where
  lt := by show N.numParams < N.numParams + (N.numNeurons + 1); omega
  arity k := N.nodeArity (N.nodeEquiv.symm k)
  parent k := N.nodeParent (N.nodeEquiv.symm k)
  parent_injective k := N.nodeParent_injective _
  parent_lt k hk i := by
    have h := N.nodeParent_lt (N.nodeEquiv.symm k) (by rwa [Equiv.apply_symm_apply]) i
    rwa [Equiv.apply_symm_apply] at h
  g k := N.nodeG x ℓ (N.nodeEquiv.symm k)

variable (x : EuclideanSpace ℝ (Fin (N.n 0))) (ℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ)

/-- Unfolding the trace at a computed node. -/
theorem program_trace_nodeEquiv (w : EuclideanSpace ℝ (Fin N.numParams)) (v : N.Node)
    (hv : ¬ (N.nodeEquiv v : ℕ) < N.numParams) :
    (N.program x ℓ).trace w (N.nodeEquiv v) =
      N.nodeG x ℓ v (WithLp.toLp 2 fun i ↦ (N.program x ℓ).trace w (N.nodeParent v i)) := by
  have h : (N.program x ℓ).trace w (N.nodeEquiv v) = (fun u : N.Node ↦
      N.nodeG x ℓ u (WithLp.toLp 2 fun i ↦ (N.program x ℓ).trace w (N.nodeParent u i)))
        (N.nodeEquiv.symm (N.nodeEquiv v)) :=
    (N.program x ℓ).trace_of_not_lt w hv
  rw [h, Equiv.symm_apply_apply]

/-- The trace at a weight node is the weight. -/
theorem program_trace_paramNode (w : EuclideanSpace ℝ (Fin N.numParams)) (i : Fin N.numParams) :
    (N.program x ℓ).trace w (N.paramNode i) = w i := by
  rw [(N.program x ℓ).trace_of_lt w (by rw [paramNode_val]; exact i.2)]
  show (WithLp.ofLp w) _ = (WithLp.ofLp w) i
  exact congrArg _ (Fin.ext (N.paramNode_val i))

/-- The trace at activation nodes is the layer value. -/
theorem program_trace_actNode (w : EuclideanSpace ℝ (Fin N.numParams)) (j : ℕ)
    (hj : j < N.L + 1) (c : Fin (N.n j)) :
    (N.program x ℓ).trace w (N.actNode ⟨j, hj⟩ c) = N.layer w x j c := by
  induction j with
  | zero =>
    rw [actNode, N.program_trace_nodeEquiv x ℓ w _ (by rw [← actNode, actNode_val]; omega)]
    rfl
  | succ j ih =>
    rw [actNode, N.program_trace_nodeEquiv x ℓ w _ (by rw [← actNode, actNode_val]; omega)]
    have hjL : j < N.L := by omega
    simp only [nodeG, layer, hjL, ↓reduceDIte, affine, nodeParent,
      Fin.addCases_left, Fin.addCases_right, program_trace_paramNode, ih (by omega)]

/-- **Lemma 7** (Deep Learning loss in algorithmic form). -/
theorem program_eval : (N.program x ℓ).eval = fun w ↦ ℓ (N.predictor w x) := by
  funext w
  have hlast : (N.program x ℓ).last = N.nodeEquiv (Sum.inr (Sum.inr ())) :=
    Fin.ext (by
      rw [lossNode_val]
      show N.numParams + (N.numNeurons + 1) - 1 = N.numParams + N.numNeurons
      omega)
  rw [Program.eval, hlast, N.program_trace_nodeEquiv x ℓ w _ (by rw [lossNode_val]; omega)]
  simp only [nodeG, nodeParent, predictor]
  congr 2
  funext c
  exact N.program_trace_actNode x ℓ w N.L (by omega) c

/-- The affine part of a neuron is `C¹` (polynomial). -/
theorem contDiff_affine (j : ℕ) : ContDiff ℝ 1 (N.affine j) := by
  unfold affine
  refine ContDiff.add (ContDiff.sum fun c _ ↦ ContDiff.mul ?_ ?_) ?_ <;>
    exact contDiff_piLp_apply 2

/-- The gradient of the affine part of a neuron: the previous activations for the weights of the
row, `1` for the bias, the weights of the row for the previous activations. -/
noncomputable def gradAffine (j : ℕ) (u : EuclideanSpace ℝ (Fin ((N.n j + 1) + N.n j))) :
    EuclideanSpace ℝ (Fin ((N.n j + 1) + N.n j)) :=
  WithLp.toLp 2 (Fin.addCases
    (fun c : Fin (N.n j + 1) ↦ Fin.lastCases (motive := fun _ ↦ ℝ) 1
      (fun c' : Fin (N.n j) ↦ u (Fin.natAdd (N.n j + 1) c')) c)
    (fun c : Fin (N.n j) ↦ u (Fin.castAdd (N.n j) c.castSucc)))

/-- The pre-activation of a neuron has gradient `gradAffine`. -/
theorem hasFDerivAt_affine (j : ℕ) (u : EuclideanSpace ℝ (Fin ((N.n j + 1) + N.n j))) :
    HasFDerivAt (N.affine j) (innerSL ℝ (N.gradAffine j u)) u := by
  have hp : ∀ i, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin ((N.n j + 1) + N.n j)) ↦ u i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ _ →L[ℝ] ℝ) u :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h := (HasFDerivAt.sum (u := Finset.univ) fun c _ ↦
    (hp (Fin.castAdd (N.n j) c.castSucc)).mul (hp (Fin.natAdd (N.n j + 1) c))).add
      (hp (Fin.castAdd (N.n j) (Fin.last _)))
  convert h using 1
  · ext v; simp [affine, Finset.sum_apply]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [gradAffine, PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_castSucc,
      Finset.sum_add_distrib]
    simp only [mul_comm (WithLp.ofLp v _)]
    ring

/-- The node field of a neuron, explicitly: `{s ∇A(u) | s ∈ D_σ(A u)}`. -/
theorem outerChainField_affine_eq (Dσ : ℝ → Set ℝ) (j : ℕ)
    (u : EuclideanSpace ℝ (Fin ((N.n j + 1) + N.n j))) :
    outerChainField (fun u ↦ {fderiv ℝ (N.affine j) u}) Dσ (N.affine j) u =
      {v | ∃ s ∈ Dσ (N.affine j u), v = s • N.gradAffine j u} := by
  ext v
  simp only [outerChainField, mem_singleton_iff, exists_eq_left, mem_ofPred_eq,
    (N.hasFDerivAt_affine j u).fderiv, adjoint_innerSL_apply_aux]

/-- The conservative fields of the nodes. -/
noncomputable def nodeD (Dσ : ℕ → ℝ → Set ℝ)
    (Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))) :
    (v : N.Node) → EuclideanSpace ℝ (Fin (N.nodeArity v)) →
      Set (EuclideanSpace ℝ (Fin (N.nodeArity v)))
  | Sum.inl _ => fun _ ↦ {0}
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => fun _ ↦ {0}
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, _⟩) =>
    outerChainField (fun u ↦ {fderiv ℝ (N.affine j) u}) (Dσ j) (N.affine j)
  | Sum.inr (Sum.inr _) => Dℓ

variable {N x ℓ} in
/-- Every node field is conservative for its elementary function (hypothesis d) of §5.2). -/
theorem isConservativeFieldFor_nodeD {Dσ : ℕ → ℝ → Set ℝ}
    {Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}
    (hσ : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j)) (hℓ : IsConservativeFieldFor Dℓ ℓ)
    (v : N.Node) : IsConservativeFieldFor (N.nodeD Dσ Dℓ v) (N.nodeG x ℓ v) := by
  match v with
  | Sum.inl _ => exact isConservativeFieldFor_zero
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, c⟩) =>
    show IsConservativeFieldFor (fun _ : EuclideanSpace ℝ (Fin 0) ↦ ({0} : Set _)) fun _ ↦ x c
    simpa using (isConservativeFieldFor_zero (E := EuclideanSpace ℝ (Fin 0))).add_const (x c)
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, _⟩) =>
    have hc := (N.contDiff_affine j).continuous_fderiv one_ne_zero
    exact isConservativeFieldFor_outerChainField (isConservativeMappingFor_fderiv
      (N.contDiff_affine j)) (locallyBounded_singleton_aux hc) (hasClosedGraph_singleton_aux hc)
      (fun _ ↦ singleton_nonempty _) (hσ j)
  | Sum.inr (Sum.inr _) => exact hℓ

/-- The backpropagation field `BP_{f_i}`: reverse mode of automatic differentiation
(Algorithm 3) on the program of Lemma 7. -/
noncomputable def bpField (Dσ : ℕ → ℝ → Set ℝ)
    (Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))) :
    EuclideanSpace ℝ (Fin N.numParams) → Set (EuclideanSpace ℝ (Fin N.numParams)) :=
  (N.program x ℓ).backwardField fun k ↦ N.nodeD Dσ Dℓ (N.nodeEquiv.symm k)

variable {N x ℓ} in
/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4, first claim, without definability: the
backpropagation field `BP_{f_i}` is a conservative field for `f_i(w) = l(g(w, x_i), y_i)`
(Theorem 9 on the program of Lemma 7). -/
theorem isConservativeFieldFor_bpField {Dσ : ℕ → ℝ → Set ℝ}
    {Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}
    (hσ : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j)) (hℓ : IsConservativeFieldFor Dℓ ℓ) :
    IsConservativeFieldFor (N.bpField x ℓ Dσ Dℓ) fun w ↦ ℓ (N.predictor w x) := by
  rw [← N.program_eval x ℓ]
  exact (N.program x ℓ).isConservativeFieldFor_backwardField fun k _ ↦
    isConservativeFieldFor_nodeD hσ hℓ _

end FFNet





/-! ### Corollary 7 -/

namespace FFNet

variable (N : FFNet) {m : ℕ} {Y : Type*} (X : Fin m → EuclideanSpace ℝ (Fin (N.n 0)))
  (lab : Fin m → Y) (l : Y → EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ) (Dσ : ℕ → ℝ → Set ℝ)
  (Dl : Y → EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L))))

/-- The empirical loss `J(w) = (1/n) ∑ᵢ l(g(w, xᵢ), yᵢ)`. -/
noncomputable def empLoss (w : EuclideanSpace ℝ (Fin N.numParams)) : ℝ :=
  (1 / m : ℝ) * ∑ i, l (lab i) (N.predictor w (X i))

/-- `BP_J = (1/n) ∑ᵢ BP_{f_i}`. -/
noncomputable def bpEmpLoss (w : EuclideanSpace ℝ (Fin N.numParams)) :
    Set (EuclideanSpace ℝ (Fin N.numParams)) :=
  (1 / m : ℝ) • ∑ i, N.bpField (X i) (l (lab i)) Dσ (Dl (lab i)) w

variable {N X lab l Dσ Dl}

/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4: `BP_J = (1/n) ∑ᵢ BP_{f_i}` is a conservative field
for `J` (Corollary 5). -/
theorem isConservativeFieldFor_bpEmpLoss (hσ : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j))
    (hl : ∀ y, IsConservativeFieldFor (Dl y) (l y)) :
    IsConservativeFieldFor (N.bpEmpLoss X lab l Dσ Dl) (N.empLoss X lab l) :=
  (isConservativeFieldFor_sum Finset.univ fun i _ ↦
    isConservativeFieldFor_bpField hσ (hl (lab i))).smul (1 / m)

/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4: `BP_{f_i} = ∇f_i` almost everywhere (the paper's
"outside finitely many manifolds" needs definability). -/
theorem ae_eq_gradient_bpField {x : EuclideanSpace ℝ (Fin (N.n 0))}
    {ℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ}
    {Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}
    (hσ : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j)) (hℓ : IsConservativeFieldFor Dℓ ℓ) :
    ∀ᵐ w, DifferentiableAt ℝ (fun w ↦ ℓ (N.predictor w x)) w ∧
      N.bpField x ℓ Dσ Dℓ w = {gradient (fun w ↦ ℓ (N.predictor w x)) w} :=
  (isConservativeFieldFor_bpField hσ hℓ).ae_eq_gradient

/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4: `BP_J = ∇J` almost everywhere. -/
theorem ae_eq_gradient_bpEmpLoss (hσ : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j))
    (hl : ∀ y, IsConservativeFieldFor (Dl y) (l y)) :
    ∀ᵐ w, DifferentiableAt ℝ (N.empLoss X lab l) w ∧
      N.bpEmpLoss X lab l Dσ Dl w = {gradient (N.empLoss X lab l) w} :=
  (isConservativeFieldFor_bpEmpLoss hσ hl).ae_eq_gradient

/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4: `J(w) - J(v) = ∫₀¹ ⟪BP_J((1-t)v + tw), w - v⟫ dt`
for every `v, w` and every selection of `BP_J`. -/
theorem empLoss_sub_eq_integral (hσ : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j))
    (hl : ∀ y, IsConservativeFieldFor (Dl y) (l y)) (v w : EuclideanSpace ℝ (Fin N.numParams))
    (u : ℝ → EuclideanSpace ℝ (Fin N.numParams))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ N.bpEmpLoss X lab l Dσ Dl ((1 - t) • v + t • w)) :
    N.empLoss X lab l w - N.empLoss X lab l v = ∫ t in (0 : ℝ)..1, ⟪u t, w - v⟫ :=
  (isConservativeFieldFor_bpEmpLoss hσ hl).sub_eq_integral_segment v w u hu

end FFNet

/-- A ReLU network: every layer uses `relu` coordinatewise. -/
noncomputable abbrev reluNet (L : ℕ) (n : ℕ → ℕ) : FFNet := ⟨L, n, fun _ ↦ relu⟩

/-- Instance of Corollary 7: ReLU networks (with `D(0) = [0, 1]`) and the square loss. -/
theorem isConservativeFieldFor_bpEmpLoss_reluNet_sqLoss (L : ℕ) (n : ℕ → ℕ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin (n 0))) (lab : Fin m → EuclideanSpace ℝ (Fin (n L))) :
    IsConservativeFieldFor
      ((reluNet L n).bpEmpLoss X lab sqLoss (fun _ ↦ reluField) fun y a ↦ {a - y})
      ((reluNet L n).empLoss X lab sqLoss) :=
  FFNet.isConservativeFieldFor_bpEmpLoss (fun _ ↦ isConservativeFieldFor_reluField)
    isConservativeFieldFor_sqLoss

end SVaiterLib.Conservative
