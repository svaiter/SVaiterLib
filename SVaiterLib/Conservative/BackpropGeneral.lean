import SVaiterLib.Conservative.Backprop

/-!
# Backpropagation with general activations

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4, §6.2, with general activations
`σ_j : ℝ^{p_j} → ℝ^{p_j}` and conservative mappings (Definition 5) as in the paper.

## Main definitions

* `GFFNet`: feedforward architectures with activations `σ_j : ℝ^{n (j+1)} → ℝ^{n (j+1)}`;
  `GFFNet.predictor`.
* `GFFNet.program`: the program of Lemma 7. A neuron `r` of layer `j + 1` depends on all the
  weights of layer `j` and on the activations of layer `j`; its elementary function is the `r`-th
  coordinate of `σ_j ∘ A_j`.
* `GFFNet.nodeD`, `GFFNet.bpField`: the node fields (Lemma 6 applied twice: inner `Jσ_j` with the
  coordinate `e_r`, outer the Jacobian of `A_j`) and the backpropagation field.

## Main results

* `GFFNet.program_eval`: Lemma 7.
* `GFFNet.isConservativeFieldFor_bpField`: Corollary 7 (without definability), under
  `IsActivationMapping (Jσ j) (σ j)`: Definition 5 together with local boundedness, closed graph and
  nonempty values of `Jσ j` (needed by Lemma 6).
* `GFFNet.isActivationMapping_diagField`, `FFNet.toGFFNet`, `GFFNet.predictor_toGFFNet`,
  `GFFNet.isConservativeFieldFor_bpField_toGFFNet`: coordinatewise activations are an instance
  (diagonal mappings `diag s`, `s_r ∈ D(z_r)`).

## Implementation notes

`GFFNet.base` is the skeleton as an `FFNet` (unused activations), which supplies the weight and
node indexing of `Backprop.lean`. The field of `N.toGFFNet` is computed by a different program than
`FFNet.bpField N` (each neuron reads all the weights of its layer); both are conservative for the
same `f_i`, and we do not prove them equal.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace SVaiterLib.Conservative

/-- A feedforward architecture with general activations `σ_j : ℝ^{n (j+1)} → ℝ^{n (j+1)}`
(eq:predictorDeepLearning). -/
structure GFFNet where
  L : ℕ
  n : ℕ → ℕ
  σ : (j : ℕ) → EuclideanSpace ℝ (Fin (n (j + 1))) → EuclideanSpace ℝ (Fin (n (j + 1)))

namespace GFFNet

variable (G : GFFNet)

/-- The skeleton (layers and widths) of `G`, as an `FFNet` whose activations are not used; it
provides the weight indexing and the numbering of the nodes. -/
abbrev base : FFNet := ⟨G.L, G.n, fun _ _ ↦ 0⟩

/-- The pre-activation `W_j a + b_j` of layer `j + 1`, as a function of the weights of layer `j`
(flattened, row by row, bias last) and of the activations `a` of layer `j`. -/
noncomputable def vecAffine (j : ℕ)
    (u : EuclideanSpace ℝ (Fin (G.base.n (j + 1) * (G.base.n j + 1) + G.base.n j))) :
    EuclideanSpace ℝ (Fin (G.base.n (j + 1))) :=
  WithLp.toLp 2 fun r ↦ ∑ c : Fin (G.base.n j),
    u (Fin.castAdd (G.base.n j) (finProdFinEquiv (r, c.castSucc))) * u (Fin.natAdd _ c) +
      u (Fin.castAdd (G.base.n j) (finProdFinEquiv (r, Fin.last _)))

/-- The layers: `a_0 = x`, `a_{j+1} = σ_j (W_j a_j + b_j)`. -/
noncomputable def layer (w : EuclideanSpace ℝ (Fin G.base.numParams))
    (x : EuclideanSpace ℝ (Fin (G.base.n 0))) : (j : ℕ) → EuclideanSpace ℝ (Fin (G.base.n j))
  | 0 => x
  | j + 1 => if h : j < G.base.L then
      G.σ j (WithLp.toLp 2 fun r ↦ ∑ c : Fin (G.base.n j),
        w (G.base.paramIdx ⟨j, h⟩ r c.castSucc) * layer w x j c +
          w (G.base.paramIdx ⟨j, h⟩ r (Fin.last _)))
    else 0

/-- The predictor `g(w, x) = σ_L(A_L(… σ_1(A_1 x)))`. -/
noncomputable def predictor (w : EuclideanSpace ℝ (Fin G.base.numParams))
    (x : EuclideanSpace ℝ (Fin (G.base.n 0))) : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) :=
  G.layer w x G.base.L

/-! #### The program of Lemma 7 -/

/-- Number of parents of a node: a neuron of layer `j + 1` depends on all the weights of layer `j`
and on the activations of layer `j`. -/
def nodeArity : G.base.Node → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => 0
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, _⟩) => G.base.n (j + 1) * (G.base.n j + 1) + G.base.n j
  | Sum.inr (Sum.inr _) => G.base.n G.base.L

/-- Parents of a node. -/
def nodeParent : (v : G.base.Node) → Fin (G.nodeArity v) → Fin G.base.numNodes
  | Sum.inl _ => Fin.elim0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => Fin.elim0
  | Sum.inr (Sum.inl ⟨⟨j + 1, h⟩, _⟩) => Fin.addCases
      (fun i : Fin (G.base.n (j + 1) * (G.base.n j + 1)) ↦
        G.base.paramNode (finSigmaFinEquiv ⟨⟨j, by omega⟩, i⟩))
      (fun c : Fin (G.base.n j) ↦ G.base.actNode ⟨j, by omega⟩ c)
  | Sum.inr (Sum.inr _) => fun c ↦ G.base.actNode (Fin.last G.base.L) c

/-- Elementary functions: data, coordinate `r` of `σ_j ∘ vecAffine`, loss. -/
noncomputable def nodeG (x : EuclideanSpace ℝ (Fin (G.base.n 0)))
    (ℓ : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) → ℝ) :
    (v : G.base.Node) → EuclideanSpace ℝ (Fin (G.nodeArity v)) → ℝ
  | Sum.inl _ => fun _ ↦ 0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, c⟩) => fun _ ↦ x c
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, r⟩) => fun u ↦ G.σ j (G.vecAffine j u) r
  | Sum.inr (Sum.inr _) => ℓ

/-- The parents of a node are distinct. -/
theorem nodeParent_injective (v : G.base.Node) : Function.Injective (G.nodeParent v) := by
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
        have := finSigmaFinEquiv.injective (G.base.paramNode_injective hab)
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
        rw [this]
      | right b =>
        simp only [nodeParent, Fin.addCases_left, Fin.addCases_right] at hab
        have := congrArg Fin.val hab
        rw [FFNet.paramNode_val, FFNet.actNode_val] at this
        have := (finSigmaFinEquiv (⟨⟨j, by omega⟩, a⟩ :
          Σ i : Fin G.base.L, Fin (G.base.n (i.val + 1) * (G.base.n i.val + 1)))).2
        omega
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [nodeParent, Fin.addCases_left, Fin.addCases_right] at hab
        have := congrArg Fin.val hab
        rw [FFNet.paramNode_val, FFNet.actNode_val] at this
        have := (finSigmaFinEquiv (⟨⟨j, by omega⟩, b⟩ :
          Σ i : Fin G.base.L, Fin (G.base.n (i.val + 1) * (G.base.n i.val + 1)))).2
        omega
      | right b =>
        simp only [nodeParent, Fin.addCases_right] at hab
        rw [G.base.actNode_injective _ hab]
  | Sum.inr (Sum.inr _) => exact fun _ _ hab ↦ G.base.actNode_injective _ hab

/-- Parents come before their node. -/
theorem nodeParent_lt (v : G.base.Node) (hv : G.base.numParams ≤ (G.base.nodeEquiv v : ℕ))
    (i : Fin (G.nodeArity v)) : G.nodeParent v i < G.base.nodeEquiv v := by
  match v with
  | Sum.inl a =>
    have : (G.base.nodeEquiv (Sum.inl a) : ℕ) = a := G.base.paramNode_val a
    have := a.2
    omega
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => exact i.elim0
  | Sum.inr (Sum.inl ⟨⟨j + 1, h⟩, r⟩) =>
    rw [Fin.lt_def]
    have hv : (G.base.nodeEquiv (Sum.inr (Sum.inl ⟨⟨j + 1, h⟩, r⟩)) : ℕ) = _ :=
      G.base.actNode_val _ r
    rw [hv]
    induction i using Fin.addCases with
    | left c =>
      simp only [nodeParent, Fin.addCases_left, FFNet.paramNode_val]
      have : (finSigmaFinEquiv (⟨⟨j, by omega⟩, c⟩ :
          Σ i : Fin G.base.L, Fin (G.base.n (i.val + 1) * (G.base.n i.val + 1))) : ℕ) <
            G.base.numParams := (finSigmaFinEquiv _).2
      omega
    | right c =>
      simp only [nodeParent, Fin.addCases_right, FFNet.actNode_val]
      have := G.base.finSigma_lt j h c r
      omega
  | Sum.inr (Sum.inr _) =>
    have key : ∀ c : Fin (G.base.n G.base.L),
        (G.base.actNode (Fin.last G.base.L) c : ℕ) < G.base.numParams + G.base.numNeurons :=
      fun c ↦ by
        rw [FFNet.actNode_val]
        have : (finSigmaFinEquiv (⟨Fin.last G.base.L, c⟩ :
          Σ j : Fin (G.base.L + 1), Fin (G.base.n j.val)) : ℕ) < G.base.numNeurons :=
          (finSigmaFinEquiv _).2
        omega
    rw [Fin.lt_def, G.base.lossNode_val]
    exact key i

/-- **Lemma 7** (general activations): the program computing `l(g(w, x), y)`. -/
noncomputable def program (x : EuclideanSpace ℝ (Fin (G.base.n 0)))
    (ℓ : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) → ℝ) :
    Program G.base.numParams G.base.numNodes where
  lt := by show G.base.numParams < G.base.numParams + (G.base.numNeurons + 1); omega
  arity k := G.nodeArity (G.base.nodeEquiv.symm k)
  parent k := G.nodeParent (G.base.nodeEquiv.symm k)
  parent_injective k := G.nodeParent_injective _
  parent_lt k hk i := by
    have h := G.nodeParent_lt (G.base.nodeEquiv.symm k) (by rwa [Equiv.apply_symm_apply]) i
    rwa [Equiv.apply_symm_apply] at h
  g k := G.nodeG x ℓ (G.base.nodeEquiv.symm k)

variable (x : EuclideanSpace ℝ (Fin (G.base.n 0)))
  (ℓ : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) → ℝ)

/-- Unfolding the trace at a non-input node. -/
theorem program_trace_nodeEquiv (w : EuclideanSpace ℝ (Fin G.base.numParams)) (v : G.base.Node)
    (hv : ¬ (G.base.nodeEquiv v : ℕ) < G.base.numParams) :
    (G.program x ℓ).trace w (G.base.nodeEquiv v) =
      G.nodeG x ℓ v (WithLp.toLp 2 fun i ↦ (G.program x ℓ).trace w (G.nodeParent v i)) := by
  have h : (G.program x ℓ).trace w (G.base.nodeEquiv v) = (fun u : G.base.Node ↦
      G.nodeG x ℓ u (WithLp.toLp 2 fun i ↦ (G.program x ℓ).trace w (G.nodeParent u i)))
        (G.base.nodeEquiv.symm (G.base.nodeEquiv v)) :=
    (G.program x ℓ).trace_of_not_lt w hv
  rw [h, Equiv.symm_apply_apply]

/-- The trace at a weight node is the weight. -/
theorem program_trace_paramNode (w : EuclideanSpace ℝ (Fin G.base.numParams))
    (i : Fin G.base.numParams) : (G.program x ℓ).trace w (G.base.paramNode i) = w i := by
  rw [(G.program x ℓ).trace_of_lt w (by rw [FFNet.paramNode_val]; exact i.2)]
  show (WithLp.ofLp w) _ = (WithLp.ofLp w) i
  exact congrArg _ (Fin.ext (G.base.paramNode_val i))

/-- The trace at an activation node is the activation. -/
theorem program_trace_actNode (w : EuclideanSpace ℝ (Fin G.base.numParams)) (j : ℕ)
    (hj : j < G.base.L + 1) (c : Fin (G.base.n j)) :
    (G.program x ℓ).trace w (G.base.actNode ⟨j, hj⟩ c) = G.layer w x j c := by
  induction j with
  | zero =>
    rw [FFNet.actNode, G.program_trace_nodeEquiv x ℓ w _
      (by rw [← FFNet.actNode, FFNet.actNode_val]; omega)]
    rfl
  | succ j ih =>
    rw [FFNet.actNode, G.program_trace_nodeEquiv x ℓ w _
      (by rw [← FFNet.actNode, FFNet.actNode_val]; omega)]
    have hjL : j < G.base.L := by omega
    simp only [nodeG, layer, hjL, ↓reduceDIte]
    refine congrArg (fun z ↦ G.σ j z c) ?_
    ext r
    simp only [vecAffine, nodeParent, Fin.addCases_left, Fin.addCases_right,
      program_trace_paramNode, ih (by omega)]
    rfl

/-- **Lemma 7** (l:BP) of arXiv:1909.10300v4 (general activations): the program computes
`w ↦ l(g(w, x))`. -/
theorem program_eval : (G.program x ℓ).eval = fun w ↦ ℓ (G.predictor w x) := by
  funext w
  have hlast : (G.program x ℓ).last = G.base.nodeEquiv (Sum.inr (Sum.inr ())) :=
    Fin.ext (by
      rw [FFNet.lossNode_val]
      show G.base.numParams + (G.base.numNeurons + 1) - 1 = G.base.numParams + G.base.numNeurons
      omega)
  rw [Program.eval, hlast, G.program_trace_nodeEquiv x ℓ w _ (by rw [FFNet.lossNode_val]; omega)]
  simp only [nodeG, nodeParent, predictor]
  congr 1
  ext c
  exact G.program_trace_actNode x ℓ w G.base.L (by omega) c

/-! #### Conservative fields of the nodes and Corollary 7 -/

/-- The pre-activation is smooth. -/
theorem contDiff_vecAffine (j : ℕ) : ContDiff ℝ 1 (G.vecAffine j) := by
  refine (contDiff_piLp 2).2 fun r ↦ ?_
  refine ContDiff.add (ContDiff.sum fun c _ ↦ ContDiff.mul ?_ ?_) ?_ <;>
    exact contDiff_piLp_apply 2

/-- The coordinate `z ↦ z r` has the conservative field `{e_r}`. -/
theorem isConservativeFieldFor_coord {m : ℕ} (r : Fin m) :
    IsConservativeFieldFor (fun _ : EuclideanSpace ℝ (Fin m) ↦ {EuclideanSpace.single r (1 : ℝ)})
      fun z ↦ z r := by
  refine isConservativeFieldFor_of_hasFDerivAt (fun z ↦ ?_) continuous_const
  have he : (innerSL ℝ (EuclideanSpace.single r (1 : ℝ)) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) =
      EuclideanSpace.proj r :=
    ContinuousLinearMap.ext fun v ↦ by simp [EuclideanSpace.inner_single_left]
  rw [he]
  exact ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)

/-- Families of set valued Jacobians for the activations `σ_j`. -/
abbrev ActMaps : Type :=
  (j : ℕ) → EuclideanSpace ℝ (Fin (G.base.n (j + 1))) →
    Set (EuclideanSpace ℝ (Fin (G.base.n (j + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (G.base.n (j + 1))))

/-- The conservative fields of the nodes, from conservative mappings `Jσ j` for `σ j`
(Definition 5): for a neuron `r` of layer `j + 1`, the outer chain rule (Lemma 6) applied twice,
`{∇A(u)ᵀ Vᵀ e_r | V ∈ Jσ_j (A u)}`, `A` the pre-activation. -/
noncomputable def nodeD
    (Jσ : G.ActMaps)
    (Dℓ : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) →
      Set (EuclideanSpace ℝ (Fin (G.base.n G.base.L)))) :
    (v : G.base.Node) → EuclideanSpace ℝ (Fin (G.nodeArity v)) →
      Set (EuclideanSpace ℝ (Fin (G.nodeArity v)))
  | Sum.inl _ => fun _ ↦ {0}
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => fun _ ↦ {0}
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, r⟩) =>
    outerChainField (fun u ↦ {fderiv ℝ (G.vecAffine j) u})
      (outerChainField (Jσ j) (fun _ ↦ {EuclideanSpace.single r (1 : ℝ)}) (G.σ j)) (G.vecAffine j)
  | Sum.inr (Sum.inr _) => Dℓ

/-- Hypotheses on the conservative mappings of the activations: Definition 5 together with the
standing assumptions (local boundedness, closed graph, nonempty values). -/
structure IsActivationMapping {m : ℕ} (J : EuclideanSpace ℝ (Fin m) →
    Set (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop where
  isConservativeMappingFor : IsConservativeMappingFor J σ
  locallyBounded : LocallyBounded J
  hasClosedGraph : HasClosedGraph J
  nonempty : ∀ z, (J z).Nonempty

variable {G x ℓ} in
/-- The node fields are conservative for the elementary functions (Lemmas 5 and 6). -/
theorem isConservativeFieldFor_nodeD
    {Jσ : G.ActMaps}
    {Dℓ : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) →
      Set (EuclideanSpace ℝ (Fin (G.base.n G.base.L)))}
    (hσ : ∀ j, IsActivationMapping (Jσ j) (G.σ j)) (hℓ : IsConservativeFieldFor Dℓ ℓ)
    (v : G.base.Node) : IsConservativeFieldFor (G.nodeD Jσ Dℓ v) (G.nodeG x ℓ v) := by
  match v with
  | Sum.inl _ => exact isConservativeFieldFor_zero
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, c⟩) =>
    show IsConservativeFieldFor (fun _ : EuclideanSpace ℝ (Fin 0) ↦ ({0} : Set _)) fun _ ↦ x c
    simpa using (isConservativeFieldFor_zero (E := EuclideanSpace ℝ (Fin 0))).add_const (x c)
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, r⟩) =>
    have hin := isConservativeFieldFor_outerChainField (hσ j).isConservativeMappingFor
      (hσ j).locallyBounded (hσ j).hasClosedGraph (hσ j).nonempty (isConservativeFieldFor_coord r)
    have hc := (G.contDiff_vecAffine j).continuous_fderiv one_ne_zero
    exact isConservativeFieldFor_outerChainField (isConservativeMappingFor_fderiv
      (G.contDiff_vecAffine j)) (locallyBounded_singleton_aux hc) (hasClosedGraph_singleton_aux hc)
      (fun _ ↦ singleton_nonempty _) hin
  | Sum.inr (Sum.inr _) => exact hℓ

/-- The backpropagation field `BP_{f_i}` (general activations): reverse mode on the program of
Lemma 7. -/
noncomputable def bpField
    (Jσ : G.ActMaps)
    (Dℓ : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) →
      Set (EuclideanSpace ℝ (Fin (G.base.n G.base.L)))) :
    EuclideanSpace ℝ (Fin G.base.numParams) → Set (EuclideanSpace ℝ (Fin G.base.numParams)) :=
  (G.program x ℓ).backwardField fun k ↦ G.nodeD Jσ Dℓ (G.base.nodeEquiv.symm k)

variable {G x ℓ} in
/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4 with general activations, without definability:
`BP_{f_i}` is a conservative field for `f_i`. -/
theorem isConservativeFieldFor_bpField
    {Jσ : G.ActMaps}
    {Dℓ : EuclideanSpace ℝ (Fin (G.base.n G.base.L)) →
      Set (EuclideanSpace ℝ (Fin (G.base.n G.base.L)))}
    (hσ : ∀ j, IsActivationMapping (Jσ j) (G.σ j)) (hℓ : IsConservativeFieldFor Dℓ ℓ) :
    IsConservativeFieldFor (G.bpField x ℓ Jσ Dℓ) fun w ↦ ℓ (G.predictor w x) := by
  rw [← G.program_eval x ℓ]
  exact (G.program x ℓ).isConservativeFieldFor_backwardField fun k _ ↦
    isConservativeFieldFor_nodeD hσ hℓ _

/-! #### Coordinatewise activations as an instance -/

/-- The diagonal matrix `diag s`. -/
noncomputable def diagCLM {m : ℕ} (s : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ∑ r, s r • (EuclideanSpace.proj (𝕜 := ℝ) r : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single r (1 : ℝ))

/-- Coordinates of `diag s h`. -/
theorem diagCLM_apply {m : ℕ} (s : Fin m → ℝ) (h : EuclideanSpace ℝ (Fin m)) (c : Fin m) :
    diagCLM s h c = s c * h c := by
  simp [diagCLM, WithLp.ofLp_sum, Pi.single_apply]

/-- `s ↦ diag s` is continuous. -/
theorem continuous_diagCLM {m : ℕ} : Continuous (diagCLM (m := m)) :=
  continuous_finsetSum _ fun r _ ↦ (continuous_apply r).smul continuous_const

/-- The conservative mapping of a coordinatewise activation `z ↦ (σ z_r)_r`: the diagonal matrices
`diag s`, `s_r ∈ D(z_r)`. -/
noncomputable def diagField {m : ℕ} (D : ℝ → Set ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  diagCLM '' univ.pi fun r ↦ D (z r)

/-- The coordinatewise map `z ↦ (σ z_r)_r`. -/
noncomputable def coordwise {m : ℕ} (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun r ↦ σ (z r)

/-- A conservative field `D` for `σ : ℝ → ℝ` gives the diagonal conservative mapping for the
coordinatewise map (Lemma 3 in diagonal form). -/
theorem isActivationMapping_diagField {m : ℕ} {σ : ℝ → ℝ} {D : ℝ → Set ℝ}
    (hD : IsConservativeFieldFor D σ) :
    IsActivationMapping (diagField (m := m) D) (coordwise σ) := by
  have hpr : ∀ r : Fin m, Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ z r :=
    fun r ↦ (EuclideanSpace.proj (𝕜 := ℝ) r).continuous
  have hA : LocallyBounded fun z : EuclideanSpace ℝ (Fin m) ↦ univ.pi fun r ↦ D (z r) :=
    LocallyBounded.pi_aux fun r ↦ hD.locallyBounded.comp_aux (hpr r)
  have hAc : HasClosedGraph fun z : EuclideanSpace ℝ (Fin m) ↦ univ.pi fun r ↦ D (z r) :=
    HasClosedGraph.pi_aux fun r ↦ hD.hasClosedGraph.comp_aux (hpr r)
  have hφ : Continuous fun q : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦ diagCLM q.2 :=
    continuous_diagCLM.comp continuous_snd
  refine ⟨⟨?_, fun γ hγ ↦ ?_⟩, locallyBounded_image_aux hA hφ, hasClosedGraph_image_aux hA hAc hφ,
    fun z ↦ ?_⟩
  · have hF : LocallyLipschitz fun z : EuclideanSpace ℝ (Fin m) ↦ fun r ↦ σ (z r) :=
      locallyLipschitz_pi_aux fun r ↦ hD.locallyLipschitz.comp
        (EuclideanSpace.proj (𝕜 := ℝ) r).lipschitzWith.locallyLipschitz
    exact (ContinuousLinearMap.lipschitzWith
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m ↦ ℝ).symm :
        (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))).locallyLipschitz.comp hF
  · have hγr : ∀ r : Fin m, AbsolutelyContinuousOnInterval (fun t ↦ γ t r) 0 1 := fun r ↦
      LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux
        (EuclideanSpace.proj (𝕜 := ℝ) r).lipschitzWith.locallyLipschitz hγ
    filter_upwards [ae_all_iff.2 fun r ↦ hD.chainRule _ (hγr r),
      ae_differentiableAt_euclidean_aux hγ] with t ht hγd htI
    have hdr : ∀ r, DifferentiableAt ℝ (fun s ↦ (coordwise σ ∘ γ) s r) t :=
      fun r ↦ (ht r htI).1
    have hd : DifferentiableAt ℝ (coordwise σ ∘ γ) t := differentiableAt_euclidean.2 hdr
    refine ⟨hd, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    ext c
    rw [deriv_euclidean_apply_aux hd, diagCLM_apply, deriv_euclidean_apply_aux (hγd htI)]
    have := (ht c htI).2 (s c) (hs c trivial)
    simp only [Function.comp_def] at this
    rw [show (fun s ↦ (coordwise σ ∘ γ) s c) = fun s ↦ σ (γ s c) from rfl, this]
    simp [mul_comm]
  · choose s hs using fun r ↦ hD.nonempty (z r)
    exact ⟨diagCLM s, s, fun r _ ↦ hs r, rfl⟩

end GFFNet

/-- A network with coordinatewise activations, as a network with general activations. -/
noncomputable def FFNet.toGFFNet (N : FFNet) : GFFNet :=
  ⟨N.L, N.n, fun j ↦ GFFNet.coordwise (N.σ j)⟩

namespace GFFNet

/-- The coordinatewise network has the same layers. -/
theorem layer_toGFFNet (N : FFNet) (w : EuclideanSpace ℝ (Fin N.numParams))
    (x : EuclideanSpace ℝ (Fin (N.n 0))) (j : ℕ) :
    (N.toGFFNet.layer w x j : Fin (N.n j) → ℝ) = N.layer w x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext r
    by_cases hj : j < N.L
    · simp only [layer, FFNet.layer, hj, ↓reduceDIte, FFNet.toGFFNet, coordwise]
      rw [← ih]
      rfl
    · have hj' : ¬ j < N.toGFFNet.L := hj
      simp only [layer, FFNet.layer, hj, hj', ↓reduceDIte]
      rfl

/-- The coordinatewise network has the same predictor. -/
theorem predictor_toGFFNet (N : FFNet) (w : EuclideanSpace ℝ (Fin N.numParams))
    (x : EuclideanSpace ℝ (Fin (N.n 0))) : N.toGFFNet.predictor w x = N.predictor w x := by
  simp only [predictor, FFNet.predictor, ← layer_toGFFNet]
  rfl

/-- **Corollary 7** for coordinatewise activations through the general construction: the
backpropagation field of `N.toGFFNet` with the diagonal mappings is conservative for `f_i`. -/
theorem isConservativeFieldFor_bpField_toGFFNet (N : FFNet) {Dσ : ℕ → ℝ → Set ℝ}
    (hσ : ∀ j, IsConservativeFieldFor (Dσ j) (N.σ j))
    {ℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ}
    {Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}
    (hℓ : IsConservativeFieldFor Dℓ ℓ) (x : EuclideanSpace ℝ (Fin (N.n 0))) :
    IsConservativeFieldFor (N.toGFFNet.bpField x ℓ (fun j ↦ diagField (Dσ j)) Dℓ)
      fun w ↦ ℓ (N.predictor w x) := by
  have := isConservativeFieldFor_bpField (G := N.toGFFNet) (x := x) (ℓ := ℓ)
    (fun j ↦ isActivationMapping_diagField (hσ j)) hℓ
  convert this using 2 with w
  exact congrArg ℓ (predictor_toGFFNet N w x).symm

end GFFNet

end SVaiterLib.Conservative
