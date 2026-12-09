import SVaiterLib.Conservative.Backprop
import SVaiterLib.Conservative.Tame.Definable

/-!
# Definability of automatic differentiation and backpropagation

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4, §5 and §6.2: the definability parts of Theorem 9
and Corollary 7, in a fixed o-minimal structure `S`.

## Main results

* `Program.isDefinableFunIn_eval`, `Program.isDefinableSetValued_forwardField`,
  `Program.isDefinableSetValued_backwardField`: if the elementary functions `g_k` and their fields
  `D_k` are definable, so are the program, its forward-mode field and its reverse-mode field.
* `FFNet.isDefinable_bpField`: `f_i` and `BP_{f_i}` are definable when `σ_j`, `ℓ` and their fields
  are; `FFNet.isDefinable_empLoss_bpEmpLoss`: `J` and `BP_J`.
* `defFun₁_relu`, `defSetValued₁_reluField`, `isDefinableFunIn_sqLoss`,
  `isDefinableSetValued_sqLossField`, `isDefinable_reluNet_sqLoss` (any `S`) and
  `isDefinable_reluNet_sqLoss_semialgebraic`: ReLU networks with the square loss.

## Implementation notes

The set valued maps are encoded through the tuple calculus of `Tame.Definable`: the graph of the
forward field is the projection of the set of `(x, v, d)` with `d` admissible and `v` the
forward-mode value, a finite conjunction of definable conditions.
-/

open Set
open scoped RealInnerProductSpace Pointwise

namespace SVaiterLib.Conservative

variable {S : Real.OMinimalStructure}

/-- A finite intersection of definable sets is definable. -/
theorem DefSet.iInter_fintype_aux {α ι : Type} [Fintype ι] {s : ι → Set (α → ℝ)}
    (hs : ∀ i, DefSet S (s i)) : DefSet S (⋂ i, s i) := by
  classical
  have key : ∀ t : Finset ι, DefSet S (⋂ i ∈ t, s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (DefSet.univ (S := S) (α := α))
    | insert a t _ ih =>
      simpa [Finset.set_biInter_insert] using (hs a).inter ih
  simpa using key Finset.univ

namespace Program

variable {p q : ℕ} (P : Program p q)

/-- Each intermediate value of the program is a definable function of the input. -/
theorem defFun_trace (hg : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableFunIn S (P.g k)) (k : Fin q) :
    DefFun S (fun x : Fin p → ℝ ↦ P.trace (WithLp.toLp 2 x) k) := by
  induction hn : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  subst hn
  by_cases hk : (k : ℕ) < p
  · exact (DefFun.proj (⟨k, hk⟩ : Fin p)).congr fun x ↦ (P.trace_of_lt _ hk).symm
  · exact ((hg k (not_lt.1 hk)).defFun
      (F := fun x i ↦ P.trace (WithLp.toLp 2 x) (P.parent k i))
      fun i ↦ ih _ (P.parent_lt k (not_lt.1 hk) i) _ rfl).congr
      fun x ↦ (P.trace_of_not_lt _ hk).symm

/-- Forward-mode values are definable functions of definable choices. -/
theorem defFun_forward {α : Type} {d : (α → ℝ) → P.Choice}
    (hd : ∀ k i, DefFun S (fun z ↦ d z k i)) (k : Fin q) (c : Fin p) :
    DefFun S (fun z ↦ P.forward (d z) k c) := by
  induction hn : (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  subst hn
  by_cases hk : (k : ℕ) < p
  · exact (DefFun.const ((EuclideanSpace.single (⟨k, hk⟩ : Fin p) (1 : ℝ)) c)).congr
      fun z ↦ by rw [P.forward_of_lt _ hk]
  · exact (DefFun.sum Finset.univ fun i _ ↦ (hd k i).mul
      (ih _ (P.parent_lt k (not_lt.1 hk) i) (P.parent k i) rfl)).congr fun z ↦ by
        rw [P.forward_of_not_lt _ hk]; simp [WithLp.ofLp_sum]

/-- Theorem 9 (definability): the program is definable when its elementary functions are. -/
theorem isDefinableFunIn_eval (hg : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableFunIn S (P.g k)) :
    IsDefinableFunIn S P.eval :=
  isDefinableFunIn_iff.2 (P.defFun_trace hg P.last)

/-- **Theorem 9** (th:mainAD) of arXiv:1909.10300v4, definability part: the forward-mode field
is definable when the elementary functions and their fields are. -/
theorem isDefinableSetValued_forwardField {D : P.Fields}
    (hg : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableFunIn S (P.g k))
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableSetValued S (D k)) :
    IsDefinableSetValued S (P.forwardField D) := by
  let β := Σ k : Fin q, Fin (P.arity k)
  let X : ((Fin p ⊕ Fin p) ⊕ β → ℝ) → Fin p → ℝ := fun z ↦ z ∘ (Sum.inl ∘ Sum.inl)
  let dOf : ((Fin p ⊕ Fin p) ⊕ β → ℝ) → P.Choice :=
    fun z k ↦ WithLp.toLp 2 fun i ↦ z (Sum.inr ⟨k, i⟩)
  let R : Set ((Fin p ⊕ Fin p) ⊕ β → ℝ) :=
    (⋂ k : Fin q, {z | p ≤ (k : ℕ) → dOf z k ∈ D k (P.parentVals (WithLp.toLp 2 (X z)) k)}) ∩
      ⋂ c : Fin p, {z | z (Sum.inl (Sum.inr c)) = P.forward (dOf z) P.last c}
  have hR : DefSet S R := by
    refine (DefSet.iInter_fintype_aux fun k ↦ ?_).inter (DefSet.iInter_fintype_aux fun c ↦ ?_)
    · by_cases hk : p ≤ (k : ℕ)
      · refine ((hD k hk).defSet
          (F := fun z i ↦ P.trace (WithLp.toLp 2 (X z)) (P.parent k i))
          (G := fun z i ↦ z (Sum.inr ⟨k, i⟩))
          (fun i ↦ (P.defFun_trace hg _).comp (DefMap.var _)) (fun i ↦ DefFun.proj _)).of_eq ?_
        ext z
        simp only [mem_ofPred_eq, hk, forall_const]
        rfl
      · exact DefSet.univ.of_eq (by ext z; simp [hk])
    · exact DefSet.eq_fun (DefFun.proj _) (P.defFun_forward (fun k i ↦ DefFun.proj _) _ _)
  rw [isDefinableSetValued_iff]
  refine (DefSet.exists_ hR).of_eq ?_
  ext w
  simp only [mem_ofPred_eq, R, mem_inter_iff, mem_iInter, forwardField, mem_image, X, dOf]
  constructor
  · rintro ⟨u, hu, hv⟩
    refine ⟨fun k ↦ WithLp.toLp 2 fun i ↦ u ⟨k, i⟩, fun k hk ↦ ?_, ?_⟩
    · simpa [Function.comp_def] using hu k hk
    · ext c
      simpa [Function.comp_def] using (hv c).symm
  · rintro ⟨d, hd, hdv⟩
    refine ⟨fun ki ↦ d ki.1 ki.2, fun k hk ↦ ?_, fun c ↦ ?_⟩
    · simpa [Function.comp_def] using hd k hk
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have : (fun k ↦ WithLp.toLp 2 fun i ↦ (d k).ofLp i : P.Choice) = d := rfl
      rw [this, hdv]
      rfl

/-- **Theorem 9** (th:mainAD), definability part, reverse mode. -/
theorem isDefinableSetValued_backwardField {D : P.Fields}
    (hg : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableFunIn S (P.g k))
    (hD : ∀ k : Fin q, p ≤ (k : ℕ) → IsDefinableSetValued S (D k)) :
    IsDefinableSetValued S (P.backwardField D) :=
  P.backwardField_eq_forwardField D ▸ P.isDefinableSetValued_forwardField hg hD

end Program
/-! ### Definability of backpropagation -/

/-- A set valued map `D : ℝ ⇉ ℝ` is definable: its graph `{(t, s) | s ∈ D t}` is definable. -/
def DefSetValued₁ (S : Real.OMinimalStructure) (D : ℝ → Set ℝ) : Prop :=
  DefSet S {w : Fin 2 → ℝ | w 1 ∈ D (w 0)}

/-- The constant field `{0}` is definable. -/
theorem isDefinableSetValued_const_zero {m : ℕ} :
    IsDefinableSetValued S (fun _ : EuclideanSpace ℝ (Fin m) ↦ ({0} : Set _)) := by
  rw [isDefinableSetValued_iff]
  refine (DefSet.iInter_fintype_aux fun c : Fin m ↦
    DefSet.eq_fun (DefFun.proj (Sum.inr c)) (DefFun.const 0)).of_eq ?_
  ext w
  simp only [mem_iInter, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro h; ext c; simpa using h c
  · intro h c; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v c) h

namespace FFNet

variable (N : FFNet)

/-- The pre-activation of a neuron is definable. -/
theorem defFun_affine (j : ℕ) {α : Type} {G : (α → ℝ) → Fin ((N.n j + 1) + N.n j) → ℝ}
    (hG : DefMap S G) : DefFun S (fun z ↦ N.affine j (WithLp.toLp 2 (G z))) :=
  ((DefFun.sum Finset.univ fun _ _ ↦ (hG _).mul (hG _)).add (hG _)).congr fun _ ↦ rfl

/-- Its gradient is definable. -/
theorem defFun_gradAffine (j : ℕ) {α : Type} {G : (α → ℝ) → Fin ((N.n j + 1) + N.n j) → ℝ}
    (hG : DefMap S G) (i : Fin ((N.n j + 1) + N.n j)) :
    DefFun S (fun z ↦ N.gradAffine j (WithLp.toLp 2 (G z)) i) := by
  induction i using Fin.addCases with
  | left c =>
    induction c using Fin.lastCases with
    | last => exact (DefFun.const 1).congr fun z ↦ by simp [gradAffine]
    | cast c => exact (hG (Fin.natAdd (N.n j + 1) c)).congr fun z ↦ by simp [gradAffine]
  | right c => exact (hG (Fin.castAdd (N.n j) c.castSucc)).congr fun z ↦ by simp [gradAffine]

variable (x : EuclideanSpace ℝ (Fin (N.n 0))) (ℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ)

variable {N} in
/-- The elementary functions of the program of Lemma 7 are definable. -/
theorem isDefinableFunIn_nodeG (hσ : ∀ j, DefFun₁ S (N.σ j)) (hℓ : IsDefinableFunIn S ℓ)
    (v : N.Node) : IsDefinableFunIn S (N.nodeG x ℓ v) := by
  rw [isDefinableFunIn_iff]
  match v with
  | Sum.inl _ => exact DefFun.const 0
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, c⟩) => exact DefFun.const (x c)
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, _⟩) =>
    exact ((hσ j).comp (F := fun z ↦ ![N.affine j (WithLp.toLp 2 z)]) fun i ↦ by
      fin_cases i; exact N.defFun_affine j DefMap.id).congr fun _ ↦ rfl
  | Sum.inr (Sum.inr _) => exact isDefinableFunIn_iff.1 hℓ

variable {N} in
/-- The node fields of the program of Lemma 7 are definable. -/
theorem isDefinableSetValued_nodeD {Dσ : ℕ → ℝ → Set ℝ}
    {Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}
    (hDσ : ∀ j, DefSetValued₁ S (Dσ j)) (hDℓ : IsDefinableSetValued S Dℓ) (v : N.Node) :
    IsDefinableSetValued S (N.nodeD Dσ Dℓ v) := by
  match v with
  | Sum.inl _ => exact isDefinableSetValued_const_zero
  | Sum.inr (Sum.inl ⟨⟨0, _⟩, _⟩) => exact isDefinableSetValued_const_zero
  | Sum.inr (Sum.inl ⟨⟨j + 1, _⟩, _⟩) =>
    show IsDefinableSetValued S
      (outerChainField (fun u ↦ {fderiv ℝ (N.affine j) u}) (Dσ j) (N.affine j))
    set m := (N.n j + 1) + N.n j
    rw [isDefinableSetValued_iff]
    -- variables: `inl (inl c)` = u, `inl (inr c)` = v, `inr 0` = s
    let U : ((Fin m ⊕ Fin m) ⊕ Fin 1 → ℝ) → Fin m → ℝ := fun z ↦ z ∘ (Sum.inl ∘ Sum.inl)
    have hU : DefMap S U := DefMap.var _
    let R : Set ((Fin m ⊕ Fin m) ⊕ Fin 1 → ℝ) :=
      {z | z (Sum.inr 0) ∈ Dσ j (N.affine j (WithLp.toLp 2 (U z)))} ∩
        ⋂ c : Fin m, {z | z (Sum.inl (Sum.inr c)) =
          z (Sum.inr 0) * N.gradAffine j (WithLp.toLp 2 (U z)) c}
    have hR : DefSet S R := by
      refine DefSet.inter ?_ (DefSet.iInter_fintype_aux fun c ↦
        DefSet.eq_fun (DefFun.proj _) ((DefFun.proj _).mul (N.defFun_gradAffine j hU c)))
      refine ((hDσ j).preimage (F := fun z ↦ ![N.affine j (WithLp.toLp 2 (U z)), z (Sum.inr 0)])
        fun i ↦ ?_).of_eq (by ext z; simp)
      fin_cases i
      · exact N.defFun_affine j hU
      · exact DefFun.proj _
    refine (DefSet.exists_ hR).of_eq ?_
    ext w
    simp only [R, U, mem_ofPred_eq, mem_inter_iff, mem_iInter, outerChainField_affine_eq]
    constructor
    · rintro ⟨u, hu, hv⟩
      refine ⟨u 0, by simpa [Function.comp_def] using hu, ?_⟩
      ext c
      simpa [Function.comp_def] using hv c
    · rintro ⟨s, hs, hv⟩
      refine ⟨![s], by simpa [Function.comp_def] using hs, fun c ↦ ?_⟩
      have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v c) hv
      simpa [Function.comp_def] using this
  | Sum.inr (Sum.inr _) => exact hDℓ

variable {N x ℓ} in
/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4, definability part: `f_i` and `BP_{f_i}` are
definable when the activations, the loss and their fields are. -/
theorem isDefinable_bpField {Dσ : ℕ → ℝ → Set ℝ}
    {Dℓ : EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}
    (hσ : ∀ j, DefFun₁ S (N.σ j)) (hℓ : IsDefinableFunIn S ℓ)
    (hDσ : ∀ j, DefSetValued₁ S (Dσ j)) (hDℓ : IsDefinableSetValued S Dℓ) :
    IsDefinableFunIn S (fun w ↦ ℓ (N.predictor w x)) ∧
      IsDefinableSetValued S (N.bpField x ℓ Dσ Dℓ) := by
  refine ⟨?_, (N.program x ℓ).isDefinableSetValued_backwardField
    (fun k _ ↦ isDefinableFunIn_nodeG x ℓ hσ hℓ _) (fun k _ ↦ isDefinableSetValued_nodeD hDσ hDℓ _)⟩
  rw [← N.program_eval x ℓ]
  exact (N.program x ℓ).isDefinableFunIn_eval fun k _ ↦ isDefinableFunIn_nodeG x ℓ hσ hℓ _

end FFNet

/-- `x ↦ c • ∑ᵢ Aᵢ x` is definable when the `Aᵢ` are. -/
theorem isDefinableSetValued_smul_sum {p m : ℕ} (c : ℝ)
    {A : Fin m → EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    (hA : ∀ i, IsDefinableSetValued S (A i)) :
    IsDefinableSetValued S (fun x ↦ c • ∑ i, A i x) := by
  rw [isDefinableSetValued_iff]
  let X : ((Fin p ⊕ Fin p) ⊕ (Fin m × Fin p) → ℝ) → Fin p → ℝ := fun z ↦ z ∘ (Sum.inl ∘ Sum.inl)
  let Yv : ((Fin p ⊕ Fin p) ⊕ (Fin m × Fin p) → ℝ) → Fin m → Fin p → ℝ :=
    fun z i a ↦ z (Sum.inr (i, a))
  let R : Set ((Fin p ⊕ Fin p) ⊕ (Fin m × Fin p) → ℝ) :=
    (⋂ i, {z | WithLp.toLp 2 (Yv z i) ∈ A i (WithLp.toLp 2 (X z))}) ∩
      ⋂ a, {z | z (Sum.inl (Sum.inr a)) = c * ∑ i, Yv z i a}
  have hR : DefSet S R :=
    (DefSet.iInter_fintype_aux fun i ↦ (hA i).defSet (DefMap.var _) (fun a ↦ DefFun.proj _)).inter
      (DefSet.iInter_fintype_aux fun a ↦ DefSet.eq_fun (DefFun.proj _)
        ((DefFun.const c).mul (DefFun.sum Finset.univ fun i _ ↦ DefFun.proj _)))
  refine (DefSet.exists_ hR).of_eq ?_
  ext w
  simp only [R, X, Yv, mem_ofPred_eq, mem_inter_iff, mem_iInter, Set.mem_smul_set]
  constructor
  · rintro ⟨u, hu, hv⟩
    refine ⟨∑ i, WithLp.toLp 2 fun a ↦ u (i, a),
      (Set.mem_fintype_sum _ _).2 ⟨_, fun i ↦ by simpa [Function.comp_def] using hu i, rfl⟩, ?_⟩
    ext a
    simpa [Function.comp_def, WithLp.ofLp_sum] using (hv a).symm
  · rintro ⟨t, ht, hv⟩
    obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_sum _ _).1 ht
    refine ⟨fun ia ↦ g ia.1 ia.2, fun i ↦ by simpa [Function.comp_def] using hg i, fun a ↦ ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v a) hv
    simp only [Sum.elim_inl, Sum.elim_inr]
    simpa [Function.comp_def, WithLp.ofLp_sum] using this.symm

namespace FFNet

variable {N : FFNet} {m : ℕ} {Y : Type*} {X : Fin m → EuclideanSpace ℝ (Fin (N.n 0))}
  {lab : Fin m → Y} {l : Y → EuclideanSpace ℝ (Fin (N.n N.L)) → ℝ} {Dσ : ℕ → ℝ → Set ℝ}
  {Dl : Y → EuclideanSpace ℝ (Fin (N.n N.L)) → Set (EuclideanSpace ℝ (Fin (N.n N.L)))}

/-- **Corollary 7** (l:BP) of arXiv:1909.10300v4, definability part: `J` and `BP_J`. -/
theorem isDefinable_empLoss_bpEmpLoss (hσ : ∀ j, DefFun₁ S (N.σ j))
    (hl : ∀ y, IsDefinableFunIn S (l y)) (hDσ : ∀ j, DefSetValued₁ S (Dσ j))
    (hDl : ∀ y, IsDefinableSetValued S (Dl y)) :
    IsDefinableFunIn S (N.empLoss X lab l) ∧
      IsDefinableSetValued S (N.bpEmpLoss X lab l Dσ Dl) :=
  ⟨isDefinableFunIn_iff.2 ((DefFun.const _).mul (DefFun.sum Finset.univ fun i _ ↦
    isDefinableFunIn_iff.1 (isDefinable_bpField (x := X i) hσ (hl (lab i)) hDσ (hDl (lab i))).1)),
    isDefinableSetValued_smul_sum _ fun i ↦
      (isDefinable_bpField (x := X i) hσ (hl (lab i)) hDσ (hDl (lab i))).2⟩

end FFNet

/-! ### Instances: ReLU, its field, the square loss (definable in every o-minimal structure,
in particular in the semialgebraic one) -/

/-- ReLU is definable. -/
theorem defFun₁_relu : DefFun₁ S relu :=
  (DefFun.max (DefFun.proj 0) (DefFun.const 0)).congr fun _ ↦ rfl

/-- The ReLU field (`D(0) = [0, 1]`) is definable. -/
theorem defSetValued₁_reluField : DefSetValued₁ S reluField := by
  refine ((((DefSet.lt_fun (DefFun.const 0) (DefFun.proj 0)).inter
    (DefSet.eq_fun (DefFun.proj 1) (DefFun.const 1))).union
    ((DefSet.lt_fun (DefFun.proj 0) (DefFun.const 0)).inter
      (DefSet.eq_fun (DefFun.proj 1) (DefFun.const 0)))).union
    ((DefSet.eq_fun (DefFun.proj 0) (DefFun.const 0)).inter
      ((DefSet.le_fun (DefFun.const 0) (DefFun.proj 1)).inter
        (DefSet.le_fun (DefFun.proj 1) (DefFun.const 1))))).of_eq ?_
  ext w
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, reluField]
  rcases lt_trichotomy (w 0) 0 with h | h | h
  · simp [h, not_lt.2 h.le, h.ne]
  · simp [h]
  · simp [h, not_lt.2 h.le, h.ne']

/-- The square loss is definable. -/
theorem isDefinableFunIn_sqLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    IsDefinableFunIn S (sqLoss y) := by
  rw [isDefinableFunIn_iff]
  have h := defFun_norm (S := S) (F := fun x : Fin m → ℝ ↦ x - y.ofLp)
    (DefMap.sub DefMap.id (DefMap.const _))
  refine ((h.mul h).mul (DefFun.const (1 / 2))).congr fun x ↦ ?_
  simp only [sqLoss]
  rw [show (WithLp.toLp 2 (x - y.ofLp) : EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 x - y from rfl]
  ring

/-- Its gradient field is definable. -/
theorem isDefinableSetValued_sqLossField {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    IsDefinableSetValued S (fun a : EuclideanSpace ℝ (Fin m) ↦ ({a - y} : Set _)) := by
  rw [isDefinableSetValued_iff]
  refine (DefSet.iInter_fintype_aux fun c : Fin m ↦ DefSet.eq_fun (DefFun.proj (Sum.inr c))
    ((DefFun.proj (Sum.inl c)).sub (DefFun.const (y c)))).of_eq ?_
  ext w
  simp only [mem_iInter, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro h; ext c; simpa using h c
  · intro h c; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v c) h

/-- Corollary 7, definability part, for ReLU networks and the square loss, in any o-minimal
structure (e.g. `Real.semialgebraicOMinimalStructure`). -/
theorem isDefinable_reluNet_sqLoss (L : ℕ) (n : ℕ → ℕ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin (n 0))) (lab : Fin m → EuclideanSpace ℝ (Fin (n L))) :
    IsDefinableFunIn S ((reluNet L n).empLoss X lab sqLoss) ∧
      IsDefinableSetValued S
        ((reluNet L n).bpEmpLoss X lab sqLoss (fun _ ↦ reluField) fun y a ↦ {a - y}) :=
  FFNet.isDefinable_empLoss_bpEmpLoss (fun _ ↦ defFun₁_relu) isDefinableFunIn_sqLoss
    (fun _ ↦ defSetValued₁_reluField) isDefinableSetValued_sqLossField

/-- The semialgebraic instance. -/
theorem isDefinable_reluNet_sqLoss_semialgebraic (L : ℕ) (n : ℕ → ℕ) {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin (n 0))) (lab : Fin m → EuclideanSpace ℝ (Fin (n L))) :
    IsDefinableFunIn Real.semialgebraicOMinimalStructure ((reluNet L n).empLoss X lab sqLoss) ∧
      IsDefinableSetValued Real.semialgebraicOMinimalStructure
        ((reluNet L n).bpEmpLoss X lab sqLoss (fun _ ↦ reluField) fun y a ↦ {a - y}) :=
  isDefinable_reluNet_sqLoss L n X lab

end SVaiterLib.Conservative
