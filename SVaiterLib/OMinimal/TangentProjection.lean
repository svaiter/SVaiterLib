import Mathlib
import SVaiterLib.Conservative.Tame.Stratification
import SVaiterLib.Conservative.Tame.Definable

/-!
# Definability of the tangent projection of a definable submanifold

For a `C¹` submanifold `M` of a real inner product space, a vector `v` is tangent to `M` at `x ∈ M` if and
only if `x + t v` is at distance `o(t)` of `M` as `t → 0⁺` (`mem_tangentSpace_iff_tangentApprox`). This
characterisation is first order, so for a definable `C¹` submanifold `M ⊆ ℝⁿ` the relation
`v ∈ T_x M` is definable, and so is the orthogonal projection `(x, v) ↦ P_{T_x M} v`, characterised by
`P v ∈ T_x M` and `v - P v ⊥ T_x M`.

## Main definitions

* `SVaiterLib.OMinimal.TangentApprox M x v`: `dist (x + t v, M) = o(t)` as `t → 0⁺`.
* `SVaiterLib.OMinimal.tangentProj M x`: the orthogonal projection on `T_x M` if `x ∈ M`, `0` otherwise.

## Main results

* `SVaiterLib.OMinimal.mem_tangentSpace_iff_tangentApprox`: on a `C¹` submanifold, `v ∈ T_x M` iff
  `TangentApprox M x v`.
* `SVaiterLib.OMinimal.defSet_mem_tangentSpace`: for a definable `C¹` submanifold, the set of pairs
  `(x, v)` with `x ∈ M` and `v ∈ T_x M` is definable (with the substitution of definable maps for `x`, `v`).
* `SVaiterLib.OMinimal.defMap_tangentProj`: `(x, v) ↦ tangentProj M x v` is a definable map (again with
  the substitution of definable maps for `x` and `v`).
* `SVaiterLib.OMinimal.defFun_inner_tangentProj`: the matrix entries `x ↦ ⟪e_i, P_{T_x M} e_j⟫` and more
  generally `⟪u, P_{T_x M} v⟫` are definable.

No cell decomposition is used: the argument is a direct first-order description of the tangent space.
-/

open Set Filter Topology Metric
open SVaiterLib.Conservative
open scoped RealInnerProductSpace

namespace SVaiterLib.OMinimal

/-! ### Tangent vectors of a `C¹` submanifold, first-order description -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `x + t v` is at distance `o(t)` of `M` as `t → 0⁺`. For a `C¹` submanifold `M` and `x ∈ M` this
characterises `v ∈ T_x M` (`mem_tangentSpace_iff_tangentApprox`). -/
def TangentApprox (M : Set E) (x v : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∃ y, y ∈ M ∧ ‖x + t • v - y‖ ≤ ε * t

/-- A `TangentApprox` vector belongs to the tangent cone. -/
theorem mem_tangentConeAt_of_tangentApprox {M : Set E} {x v : E} (h : TangentApprox M x v) :
    v ∈ tangentConeAt ℝ M x := by
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  choose δ hδ hδM using fun n : ℕ ↦ h _ (hε n)
  set t : ℕ → ℝ := fun n ↦ min (δ n / 2) (1 / (n + 1)) with ht_def
  have ht0 : ∀ n, 0 < t n := fun n ↦ lt_min (by linarith [hδ n]) (hε n)
  have htδ : ∀ n, t n < δ n := fun n ↦ (min_le_left _ _).trans_lt (by linarith [hδ n])
  have ht1 : ∀ n, t n ≤ 1 / (n + 1) := fun n ↦ min_le_right _ _
  choose y hyM hy using fun n ↦ hδM n (t n) (ht0 n) (htδ n)
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htlim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ht0 n).le) ht1 hlim
  refine mem_tangentConeAt_of_seq atTop (fun n ↦ (t n)⁻¹) (fun n ↦ y n - x) ?_
    (Eventually.of_forall fun n ↦ by simpa using hyM n) ?_
  · -- `‖y n - x‖ ≤ t n ‖v‖ + t n / (n + 1)`
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using htlim.mul_const (‖v‖ + 1))
    · have h1 : ‖y n - x‖ ≤ ‖x + t n • v - y n‖ + ‖t n • v‖ := by
        calc ‖y n - x‖ = ‖t n • v - (x + t n • v - y n)‖ := by congr 1; abel
          _ ≤ ‖t n • v‖ + ‖x + t n • v - y n‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have h2 : 1 / ((n : ℝ) + 1) * t n ≤ t n := by
        have : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
        nlinarith [ht0 n]
      rw [norm_smul, Real.norm_of_nonneg (ht0 n).le] at h1
      nlinarith [hy n, norm_nonneg v]
  · -- `‖(t n)⁻¹ • (y n - x) - v‖ ≤ 1 / (n + 1)`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    have heq : (t n)⁻¹ • (y n - x) - v = -((t n)⁻¹ • (x + t n • v - y n)) := by
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (ht0 n).ne', one_smul]
      abel
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht0 n).le)]
    calc (t n)⁻¹ * ‖x + t n • v - y n‖ ≤ (t n)⁻¹ * (1 / (n + 1) * t n) :=
          mul_le_mul_of_nonneg_left (hy n) (inv_nonneg.mpr (ht0 n).le)
      _ = 1 / (n + 1) := by field_simp [(ht0 n).ne']

/-- If a map `ψ` fixing `x`, differentiable at `x` with `Dψ(x) v = v`, sends a neighbourhood of `x` into
`M`, then `TangentApprox M x v`. -/
theorem tangentApprox_of_hasFDerivAt {M : Set E} {x v : E} {ψ : E → E} {L : E →L[ℝ] E}
    (hψ : HasFDerivAt ψ L x) (hψx : ψ x = x) (hLv : L v = v) (hM : ∀ᶠ z in 𝓝 x, ψ z ∈ M) :
    TangentApprox M x v := by
  intro ε hε
  have hc : 0 < ε / (‖v‖ + 1) := by positivity
  have ho := hψ.isLittleO.def hc
  -- a ball around `x` where both estimates hold
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp (ho.and hM)
  refine ⟨η / (‖v‖ + 1), by positivity, fun t ht0 htη ↦ ⟨ψ (x + t • v), ?_, ?_⟩⟩
  · have hz : x + t • v ∈ ball x η := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith
        _ < η / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
        _ = η := by field_simp
    exact (hball _ hz).2
  · have hz : x + t • v ∈ ball x η := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith
        _ < η / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
        _ = η := by field_simp
    have h1 := (hball _ hz).1
    rw [add_sub_cancel_left, hψx, map_smul, hLv, norm_smul, Real.norm_of_nonneg ht0.le] at h1
    calc ‖x + t • v - ψ (x + t • v)‖ = ‖ψ (x + t • v) - x - t • v‖ := by
          rw [← norm_neg]; congr 1; abel
      _ ≤ ε / (‖v‖ + 1) * (t * ‖v‖) := h1
      _ ≤ ε * t := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg v, mul_pos hε ht0]

/-- On a `C¹` submanifold, tangent vectors satisfy `TangentApprox`. -/
theorem tangentApprox_of_isSubmanifold {M : Set E} (hM : IsSubmanifold 1 M) {x v : E} (hx : x ∈ M)
    (hv : v ∈ tangentSpace M x) : TangentApprox M x v := by
  obtain ⟨T, _, g, U, hU, hxU, hg, hMU⟩ := hM x hx
  have hgd : DifferentiableAt ℝ g (T.orthogonalProjectionOnto x) := (hg.differentiable (by norm_num)) _
  have hv' : v ∈ tangentConeAt ℝ M x := by
    rw [← (hM.coe_tangentSpace le_rfl hx)]; exact hv
  rw [tangentConeAt_eq_of_chart hx hU hxU hgd hMU] at hv'
  set L := fderiv ℝ g (T.orthogonalProjectionOnto x)
  have hxMU : x ∈ M ∩ U := ⟨hx, hxU⟩
  have hgx : Tᗮ.orthogonalProjectionOnto x = g (T.orthogonalProjectionOnto x) := by
    rw [hMU] at hxMU
    exact hxMU.2
  set ψ : E → E := fun z ↦ (T.orthogonalProjectionOnto z : E) + (g (T.orthogonalProjectionOnto z) : E)
  have hψ : HasFDerivAt ψ (T.subtypeL ∘L T.orthogonalProjectionOnto +
      Tᗮ.subtypeL ∘L L ∘L T.orthogonalProjectionOnto) x :=
    (T.subtypeL.comp T.orthogonalProjectionOnto).hasFDerivAt.add
      (Tᗮ.subtypeL.hasFDerivAt.comp x (hgd.hasFDerivAt.comp x T.orthogonalProjectionOnto.hasFDerivAt))
  have hψx : ψ x = x := by
    have := T.starProjection_add_starProjection_orthogonal x
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hgx] at this
    exact this
  have hψU : ψ ⁻¹' U ∈ 𝓝 x := hψ.continuousAt.preimage_mem_nhds (by rw [hψx]; exact hU.mem_nhds hxU)
  refine tangentApprox_of_hasFDerivAt hψ hψx ?_ (Filter.mem_of_superset hψU fun z hz ↦ ?_)
  · have := T.starProjection_add_starProjection_orthogonal v
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply, hv'] at this
    simpa using this
  · have hmem : ψ z ∈ M ∩ U := by
      rw [hMU]
      refine ⟨hz, ?_⟩
      have h1 : T.orthogonalProjectionOnto (ψ z) = T.orthogonalProjectionOnto z := by
        simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g _).2, add_zero]
      have h2 : Tᗮ.orthogonalProjectionOnto (ψ z) = g (T.orthogonalProjectionOnto z) := by
        simp only [ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (T.orthogonalProjectionOnto z).2,
          zero_add]
      rw [h1, h2]
    exact hmem.1

/-- **First-order description of tangent vectors**: on a `C¹` submanifold `M`, at `x ∈ M`,
`v ∈ T_x M` iff `x + t v` is at distance `o(t)` of `M` as `t → 0⁺`. -/
theorem mem_tangentSpace_iff_tangentApprox {M : Set E} (hM : IsSubmanifold 1 M) {x v : E}
    (hx : x ∈ M) : v ∈ tangentSpace M x ↔ TangentApprox M x v :=
  ⟨tangentApprox_of_isSubmanifold hM hx, fun h ↦ tangentConeAt_subset_tangentSpace M x
    (mem_tangentConeAt_of_tangentApprox h)⟩

open scoped Classical in
/-- The **tangent projection** of `M` at `x`: the orthogonal projection `P_{T_x M}` on the tangent space
if `x ∈ M`, `0` otherwise. -/
noncomputable def tangentProj [FiniteDimensional ℝ E] (M : Set E) (x : E) : E →L[ℝ] E :=
  if x ∈ M then (tangentSpace M x).starProjection else 0

theorem tangentProj_of_mem [FiniteDimensional ℝ E] {M : Set E} {x : E} (hx : x ∈ M) :
    tangentProj M x = (tangentSpace M x).starProjection := by
  classical
  simp [tangentProj, hx]

theorem tangentProj_of_notMem [FiniteDimensional ℝ E] {M : Set E} {x : E} (hx : x ∉ M) :
    tangentProj M x = 0 := by
  classical
  simp [tangentProj, hx]

/-- Characterisation of `tangentProj` on a `C¹` submanifold by first-order conditions. -/
theorem tangentProj_eq_iff [FiniteDimensional ℝ E] {M : Set E} (hM : IsSubmanifold 1 M)
    (x v u : E) : tangentProj M x v = u ↔
      (x ∈ M ∧ TangentApprox M x u ∧ ∀ w, TangentApprox M x w → ⟪v - u, w⟫ = 0) ∨
        (x ∉ M ∧ u = 0) := by
  by_cases hx : x ∈ M
  · rw [tangentProj_of_mem hx]
    simp only [hx, true_and, not_true_eq_false, false_and, or_false, ← mem_tangentSpace_iff_tangentApprox hM hx]
    constructor
    · rintro rfl
      exact ⟨Submodule.starProjection_apply_mem _ _,
        fun w hw ↦ Submodule.starProjection_inner_eq_zero v w hw⟩
    · rintro ⟨hu, hvo⟩
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu hvo
  · rw [tangentProj_of_notMem hx]
    simp [hx, eq_comm]

end Analytic

/-! ### Definability -/

section Definability

open Real.OMinimalStructure

variable {S : Real.OMinimalStructure} {n : ℕ} {α : Type}

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Substitution of variables in a definable function (no finiteness needed). -/
theorem defFun_comp_var {β : Type} {f : (α → ℝ) → ℝ} (hf : DefFun S f) (σ : α → β) :
    DefFun S (fun w : β → ℝ ↦ f (w ∘ σ)) :=
  DefFun.of_graph (hf.graph.comp (Option.map σ)) fun _ ↦ Iff.rfl

/-- Substitution of variables in a definable map (no finiteness needed). -/
theorem defMap_comp_var {β γ : Type} {F : (α → ℝ) → (γ → ℝ)} (hF : DefMap S F) (σ : α → β) :
    DefMap S (fun w : β → ℝ ↦ F (w ∘ σ)) :=
  fun c ↦ defFun_comp_var (hF c) σ

/-- Implication, in predicate form. -/
theorem defSet_imp {p q : (α → ℝ) → Prop} (hp : DefSet S {w | p w}) (hq : DefSet S {w | q w}) :
    DefSet S {w | p w → q w} :=
  DefSet.imp hp hq

/-- Conjunction, in predicate form. -/
theorem defSet_and {p q : (α → ℝ) → Prop} (hp : DefSet S {w | p w}) (hq : DefSet S {w | q w}) :
    DefSet S {w | p w ∧ q w} :=
  DefSet.inter hp hq

/-- Disjunction, in predicate form. -/
theorem defSet_or {p q : (α → ℝ) → Prop} (hp : DefSet S {w | p w}) (hq : DefSet S {w | q w}) :
    DefSet S {w | p w ∨ q w} :=
  DefSet.union hp hq

/-- Negation, in predicate form. -/
theorem defSet_not {p : (α → ℝ) → Prop} (hp : DefSet S {w | p w}) : DefSet S {w | ¬ p w} :=
  DefSet.compl hp

/-- Universal quantification over one real variable, in predicate form. -/
theorem defSet_forall_real {P : (α → ℝ) → ℝ → Prop}
    (h : DefSet S {z : α ⊕ Fin 1 → ℝ | P (z ∘ Sum.inl) (z (Sum.inr 0))}) :
    DefSet S {w | ∀ t, P w t} :=
  (DefSet.forall_ h).of_eq (by
    ext w
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun h t ↦ h ![t], fun h u ↦ h _⟩)

/-- Existential quantification over one real variable, in predicate form. -/
theorem defSet_exists_real {P : (α → ℝ) → ℝ → Prop}
    (h : DefSet S {z : α ⊕ Fin 1 → ℝ | P (z ∘ Sum.inl) (z (Sum.inr 0))}) :
    DefSet S {w | ∃ t, P w t} :=
  (DefSet.exists_ h).of_eq (by
    ext w
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, hu⟩, fun ⟨t, ht⟩ ↦ ⟨![t], ht⟩⟩)

/-- Universal quantification over a vector of `ℝⁿ`, in predicate form. -/
theorem defSet_forall_vec {P : (α → ℝ) → (𝔼 n) → Prop}
    (h : DefSet S {z : α ⊕ Fin n → ℝ | P (z ∘ Sum.inl) (WithLp.toLp 2 (z ∘ Sum.inr))}) :
    DefSet S {w | ∀ y, P w y} :=
  (DefSet.forall_ h).of_eq (by
    ext w
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨fun h y ↦ h y.ofLp, fun h u ↦ h _⟩)

/-- Existential quantification over a vector of `ℝⁿ`, in predicate form. -/
theorem defSet_exists_vec {P : (α → ℝ) → (𝔼 n) → Prop}
    (h : DefSet S {z : α ⊕ Fin n → ℝ | P (z ∘ Sum.inl) (WithLp.toLp 2 (z ∘ Sum.inr))}) :
    DefSet S {w | ∃ y, P w y} :=
  (DefSet.exists_ h).of_eq (by
    ext w
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, hu⟩, fun ⟨y, hy⟩ ↦ ⟨y.ofLp, hy⟩⟩)

/-- A map into `ℝⁿ` with a definable graph is definable. -/
theorem defMap_of_graph {F : (α → ℝ) → (𝔼 n)}
    (h : DefSet S {z : α ⊕ Fin n → ℝ | WithLp.toLp 2 (z ∘ Sum.inr) = F (z ∘ Sum.inl)}) :
    DefMap S (fun w ↦ (F w).ofLp) := by
  intro b
  have hR : DefSet S {w : Option α → ℝ | ∃ u : 𝔼 n,
      u = F (w ∘ some) ∧ u.ofLp b = w none} := by
    refine defSet_exists_vec (P := fun w u ↦ u = F (w ∘ some) ∧ u.ofLp b = w none) ?_
    refine defSet_and (h.comp (Sum.map some id)) ?_
    exact DefSet.eq_fun (DefFun.proj (Sum.inr b)) (DefFun.proj (Sum.inl none))
  refine DefFun.of_graph hR fun w ↦ ?_
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, hub⟩ ↦ hu ▸ hub, fun h ↦ ⟨_, rfl, h⟩⟩

/-- `TangentApprox M x v` is definable in `(x, v)` (here substituted by definable maps `X`, `V`) for a
definable `M`. -/
theorem defSet_tangentApprox {M : Set (𝔼 n)} (hM : IsDefinableIn S M)
    {X V : (α → ℝ) → (Fin n → ℝ)} (hX : DefMap S X) (hV : DefMap S V) :
    DefSet S {w | TangentApprox M (WithLp.toLp 2 (X w)) (WithLp.toLp 2 (V w))} := by
  unfold TangentApprox
  refine defSet_forall_real (defSet_imp (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
  refine defSet_exists_real (defSet_and (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
  refine defSet_forall_real (defSet_imp (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
  refine defSet_imp (DefSet.lt_fun (DefFun.proj _) (DefFun.proj _)) ?_
  refine defSet_exists_vec (defSet_and (hM.defSet (DefMap.var Sum.inr)) ?_)
  have hX' := defMap_comp_var hX (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl :
    α → (((α ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin n)
  have hV' := defMap_comp_var hV (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl :
    α → (((α ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin n)
  have hN := defFun_norm ((hX'.add (DefMap.smul (DefFun.proj (Sum.inl (Sum.inr 0))) hV')).sub
    (DefMap.var Sum.inr))
  refine DefSet.le_fun (hN.congr fun z ↦ ?_)
    ((DefFun.proj (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))).mul (DefFun.proj (Sum.inl (Sum.inr 0))))
  simp [Function.comp_def]

/-- **Definability of the tangent bundle.** For a definable `C¹` submanifold `M ⊆ ℝⁿ`, the set of pairs
`(x, v)` with `x ∈ M` and `v ∈ T_x M` is definable; here `x` and `v` are substituted by definable maps
`X`, `V` of a tuple of variables `w`. -/
theorem defSet_mem_tangentSpace {M : Set (𝔼 n)} (hM : IsSubmanifold 1 M) (hMd : IsDefinableIn S M)
    {X V : (α → ℝ) → (Fin n → ℝ)} (hX : DefMap S X) (hV : DefMap S V) :
    DefSet S {w | WithLp.toLp 2 (X w) ∈ M ∧
      WithLp.toLp 2 (V w) ∈ tangentSpace M (WithLp.toLp 2 (X w))} :=
  (defSet_and (hMd.defSet hX) (defSet_tangentApprox hMd hX hV)).of_eq (by
    ext w
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hx ↦ (mem_tangentSpace_iff_tangentApprox hM hx).symm)

/-- The graph of `(x, v) ↦ tangentProj M x v` is definable (with definable substitutions for `x`, `v`). -/
theorem defSet_graph_tangentProj {M : Set (𝔼 n)} (hM : IsSubmanifold 1 M) (hMd : IsDefinableIn S M)
    {X V : (α → ℝ) → (Fin n → ℝ)} (hX : DefMap S X) (hV : DefMap S V) :
    DefSet S {z : α ⊕ Fin n → ℝ | WithLp.toLp 2 (z ∘ Sum.inr) =
      tangentProj M (WithLp.toLp 2 (X (z ∘ Sum.inl))) (WithLp.toLp 2 (V (z ∘ Sum.inl)))} := by
  have hX₁ := defMap_comp_var hX (Sum.inl : α → α ⊕ Fin n)
  have hV₁ := defMap_comp_var hV (Sum.inl : α → α ⊕ Fin n)
  have hU₁ := DefMap.var (S := S) (Sum.inr : Fin n → α ⊕ Fin n)
  have hX₂ := defMap_comp_var hX (Sum.inl ∘ Sum.inl : α → (α ⊕ Fin n) ⊕ Fin n)
  have hV₂ := defMap_comp_var hV (Sum.inl ∘ Sum.inl : α → (α ⊕ Fin n) ⊕ Fin n)
  have hU₂ := DefMap.var (S := S) (Sum.inl ∘ Sum.inr : Fin n → (α ⊕ Fin n) ⊕ Fin n)
  have hY₂ := DefMap.var (S := S) (Sum.inr : Fin n → (α ⊕ Fin n) ⊕ Fin n)
  have hG : DefSet S {z : α ⊕ Fin n → ℝ |
      (WithLp.toLp 2 (X (z ∘ Sum.inl)) ∈ M ∧
        TangentApprox M (WithLp.toLp 2 (X (z ∘ Sum.inl))) (WithLp.toLp 2 (z ∘ Sum.inr)) ∧
        ∀ y : 𝔼 n, TangentApprox M (WithLp.toLp 2 (X (z ∘ Sum.inl))) y →
          ⟪WithLp.toLp 2 (V (z ∘ Sum.inl)) - WithLp.toLp 2 (z ∘ Sum.inr), y⟫ = 0) ∨
      (WithLp.toLp 2 (X (z ∘ Sum.inl)) ∉ M ∧ WithLp.toLp 2 (z ∘ Sum.inr) = 0)} := by
    refine defSet_or (defSet_and (hMd.defSet hX₁) (defSet_and
      (defSet_tangentApprox hMd hX₁ hU₁) (defSet_forall_vec (defSet_imp
        (defSet_tangentApprox hMd hX₂ hY₂) ?_)))) (defSet_and (defSet_not (hMd.defSet hX₁)) ?_)
    · refine DefSet.eq_fun ?_ (DefFun.const 0)
      exact (defFun_inner (hV₂.sub hU₂) hY₂).congr fun w ↦ by simp [Function.comp_def]
    · refine (DefSet.eq_fun (defFun_norm hU₁) (DefFun.const 0)).of_eq ?_
      ext z
      simp
  refine hG.of_eq ?_
  ext z
  simp only [mem_ofPred_eq]
  exact (tangentProj_eq_iff hM _ _ _).symm.trans eq_comm

/-- **Definability of the tangent projection.** For a definable `C¹` submanifold `M ⊆ ℝⁿ`, the map
`(x, v) ↦ P_{T_x M} v` (extended by `0` off `M`, see `tangentProj`) is definable; here `x` and `v` are
substituted by definable maps `X`, `V` of a tuple of variables `w`. -/
theorem defMap_tangentProj {M : Set (𝔼 n)} (hM : IsSubmanifold 1 M) (hMd : IsDefinableIn S M)
    {X V : (α → ℝ) → (Fin n → ℝ)} (hX : DefMap S X) (hV : DefMap S V) :
    DefMap S (fun w ↦ (tangentProj M (WithLp.toLp 2 (X w)) (WithLp.toLp 2 (V w))).ofLp) :=
  defMap_of_graph (defSet_graph_tangentProj hM hMd hX hV)

/-- The entries `⟪u, P_{T_x M} v⟫` of the tangent projection of a definable `C¹` submanifold are
definable functions of `(x, u, v)` (substituted by definable maps `X`, `U`, `V`). With `U`, `V` constant
basis vectors these are the matrix entries of `x ↦ P_{T_x M}`. -/
theorem defFun_inner_tangentProj {M : Set (𝔼 n)} (hM : IsSubmanifold 1 M) (hMd : IsDefinableIn S M)
    {X U V : (α → ℝ) → (Fin n → ℝ)} (hX : DefMap S X) (hU : DefMap S U) (hV : DefMap S V) :
    DefFun S (fun w ↦
      ⟪WithLp.toLp 2 (U w), tangentProj M (WithLp.toLp 2 (X w)) (WithLp.toLp 2 (V w))⟫) :=
  (defFun_inner hU (defMap_tangentProj hM hMd hX hV)).congr fun w ↦ by simp

end Definability

end SVaiterLib.OMinimal
