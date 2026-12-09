/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Dynamics/Semigroup/Defs.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Dynamics/Semigroup/Defs.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Dynamics.Flow
public import TauCeti.Analysis.Semigroups.Basic

/-!
# Continuous Dynamical Semigroups, Dissipativity, and Global Attractors

This module develops the foundational definitions and basic properties of continuous-time
dissipative dynamical systems on sets, topological spaces, pseudometric spaces, and real normed
spaces:
1. Forward invariance (`IsForwardInvariant`), strict invariance
   (`PaperLib.Dynamics.Semigroup.IsStrictlyInvariant`), continuous dynamical semigroups
   (`PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`), closure invariance, and bridges from
   `Flow` and from `TauCeti.Semigroups.StronglyContinuousSemigroup` ($C_0$-semigroups).
2. The canonical linear exponential contraction semigroup
   `PaperLib.Dynamics.Semigroup.expContractionFlow` ($S_\gamma(t)(x) = e^{-\gamma t} x$) on a
   real normed space, together with its bundled continuous linear map
   `PaperLib.Dynamics.Semigroup.expContractionCLM` and continuous linear equivalence
   `PaperLib.Dynamics.Semigroup.expContractionCLE`.
3. Uniform attraction in the extended Hausdorff semidistance
   (`PaperLib.Dynamics.Semigroup.UniformlyAttracts`) and its real-valued Hausdorff semidistance
   characterization on eventually bounded orbits, absorbing sets
   (`PaperLib.Dynamics.Semigroup.IsAbsorbingSet`), ultimate dissipativity
   (`PaperLib.Dynamics.Semigroup.IsUltimatelyDissipative`), compact attracting sets
   (`PaperLib.Dynamics.Semigroup.HasCompactAttractingSet`), asymptotic smoothness
   (`PaperLib.Dynamics.Semigroup.IsAsymptoticallySmooth`), global attractors
   (`PaperLib.Dynamics.Semigroup.IsGlobalAttractor`), and compact global attractors
   (`PaperLib.Dynamics.Semigroup.IsCompactGlobalAttractor`), accompanied by concrete invariance,
   attraction, and dissipativity examples.

## Main declarations

- `PaperLib.Dynamics.Semigroup.isForwardInvariant_iff_image_subset`,
  `PaperLib.Dynamics.Semigroup.IsStrictlyInvariant`,
  `PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`: forward invariance, strict invariance,
  and continuous-time dynamical semigroup axioms.
- `PaperLib.Dynamics.Semigroup.StronglyContinuousSemigroup.isContinuousSemigroup_realOperator`,
  `PaperLib.Dynamics.Semigroup.ContractionSemigroup.isContinuousSemigroup_realOperator`: bridges
  from linear $C_0$-semigroups and contraction semigroups in `TauCeti` to
  `PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`.
- `PaperLib.Dynamics.Semigroup.expContractionFlow`,
  `PaperLib.Dynamics.Semigroup.expContractionCLM`,
  `PaperLib.Dynamics.Semigroup.expContractionCLE`,
  `PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero`: linear exponential
  contraction flow, bundled continuous linear equivalence, and exponential decay limit.
- `PaperLib.Dynamics.Semigroup.UniformlyAttracts`,
  `PaperLib.Dynamics.Semigroup.IsAbsorbingSet`,
  `PaperLib.Dynamics.Semigroup.IsUltimatelyDissipative`,
  `PaperLib.Dynamics.Semigroup.HasCompactAttractingSet`,
  `PaperLib.Dynamics.Semigroup.IsAsymptoticallySmooth`,
  `PaperLib.Dynamics.Semigroup.IsGlobalAttractor`,
  `PaperLib.Dynamics.Semigroup.IsCompactGlobalAttractor`: uniform attraction, absorbing sets,
  ultimate dissipativity, compact attracting sets, asymptotic smoothness, and global attractors.
-/

public section

namespace PaperLib.Dynamics.Semigroup

/-! ### Forward invariance and strict invariance -/

section Invariance

open Set

variable {H : Type*}

/-- Forward invariance of $B \subseteq H$ under $S : \mathbb{R} \to H \to H$ is equivalent to the
direct-image inclusion $S_t(B) \subseteq B$ for all $t \ge 0$. -/
lemma isForwardInvariant_iff_image_subset {S : ℝ → H → H} {B : Set H} :
    IsForwardInvariant S B ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → S t '' B ⊆ B := by
  simp_rw [IsForwardInvariant, mapsTo_iff_image_subset]

/-- If $B \subseteq H$ is forward invariant under $S$, then $S_t(x) \in B$ for all $t \ge 0$ and
$x \in B$. -/
lemma IsForwardInvariant.mem_of_mem {S : ℝ → H → H} {B : Set H}
    (hB : IsForwardInvariant S B) {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : x ∈ B) :
    S t x ∈ B :=
  hB ht hx

/-- The empty set $\emptyset \subseteq H$ is forward invariant under any family
$S : \mathbb{R} \to H \to H$. -/
lemma isForwardInvariant_empty (S : ℝ → H → H) : IsForwardInvariant S (∅ : Set H) :=
  fun _ _ ↦ mapsTo_empty _ _

/-- The whole space $H$ is forward invariant under any family $S : \mathbb{R} \to H \to H$. -/
lemma isForwardInvariant_univ (S : ℝ → H → H) : IsForwardInvariant S (univ : Set H) :=
  fun _ _ _ _ ↦ mem_univ _

/-- A subset $A \subseteq H$ is strictly invariant under $S : \mathbb{R} \to H \to H$ if
$S_t(A) = A$ for all $t \ge 0$. -/
@[expose]
def IsStrictlyInvariant (S : ℝ → H → H) (A : Set H) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → S t '' A = A

/-- A subset $A \subseteq H$ is strictly invariant under $S$ if and only if $S_t(A) = A$ for all
$t \ge 0$. -/
@[grind =]
lemma isStrictlyInvariant_iff {S : ℝ → H → H} {A : Set H} :
    IsStrictlyInvariant S A ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → S t '' A = A :=
  Iff.rfl

/-- Every strictly invariant subset $A \subseteq H$ under $S$ is forward invariant under $S$. -/
lemma IsStrictlyInvariant.isForwardInvariant {S : ℝ → H → H} {A : Set H}
    (hA : IsStrictlyInvariant S A) :
    IsForwardInvariant S A :=
  isForwardInvariant_iff_image_subset.mpr fun _ ht ↦ (hA ht).subset

/-- The empty set $\emptyset \subseteq H$ is strictly invariant under any family
$S : \mathbb{R} \to H \to H$. -/
lemma isStrictlyInvariant_empty (S : ℝ → H → H) : IsStrictlyInvariant S (∅ : Set H) :=
  fun _ _ ↦ image_empty _

end Invariance

/-! ### Continuous dynamical semigroups and bridges from flows and $C_0$-semigroups -/

section ContinuousSemigroups

open Set
open scoped NNReal

variable {H : Type*} [TopologicalSpace H]

/-- A continuous dynamical semigroup on a topological space $H$ is a family of maps
$S : \mathbb{R} \to H \to H$ satisfying $S_0(x) = x$, $S_{t + s}(x) = S_t(S_s(x))$ for all
$t, s \ge 0$ and $x \in H$, and continuity of $S_t : H \to H$ for all $t \ge 0$. -/
@[expose]
def IsContinuousSemigroup (S : ℝ → H → H) : Prop :=
  (∀ x : H, S 0 x = x) ∧
    (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x)) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → Continuous (S t)

/-- A family $S : \mathbb{R} \to H \to H$ is a continuous semigroup on $H$ if and only if
$S_0(x) = x$, $S_{t + s}(x) = S_t(S_s(x))$ for all $t, s \ge 0$ and $x \in H$, and $S_t$ is
continuous for all $t \ge 0$. -/
@[grind =]
lemma isContinuousSemigroup_iff {S : ℝ → H → H} :
    IsContinuousSemigroup S ↔
      (∀ x : H, S 0 x = x) ∧
        (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x)) ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → Continuous (S t) :=
  Iff.rfl

/-- Every continuous flow $\phi : \mathrm{Flow}\;\mathbb{R}\;H$ defines a continuous dynamical
semigroup on $H$. -/
lemma Flow.isContinuousSemigroup (ϕ : Flow ℝ H) : IsContinuousSemigroup ϕ :=
  ⟨ϕ.map_zero', fun _ _ _ _ x ↦ ϕ.map_add _ _ x, fun t _ ↦ ϕ.continuous_toFun t⟩

/-- Every continuous semiflow $\phi : \mathrm{Flow}\;\mathbb{R}_{\ge 0}\;H$ extended to
$\mathbb{R}$ via $t \mapsto \max(t, 0)$ defines a continuous dynamical semigroup on $H$. -/
lemma Flow.isContinuousSemigroup_nnreal (ϕ : Flow ℝ≥0 H) :
    IsContinuousSemigroup (fun t x ↦ ϕ (Real.toNNReal t) x) := by
  refine ⟨fun x ↦ by simp, fun t s ht hs x ↦ ?_, fun t _ ↦ ϕ.continuous_toFun (Real.toNNReal t)⟩
  dsimp only
  rw [Real.toNNReal_add ht hs, ϕ.map_add]

/-- For a continuous semigroup $S$, $S_0(x) = x$ for every $x \in H$. -/
lemma IsContinuousSemigroup.map_zero {S : ℝ → H → H} (hS : IsContinuousSemigroup S) (x : H) :
    S 0 x = x :=
  hS.1 x

/-- For a continuous semigroup $S$, $S_{t + s}(x) = S_t(S_s(x))$ for all $t, s \ge 0$ and
$x \in H$. -/
lemma IsContinuousSemigroup.map_add {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : H) :
    S (t + s) x = S t (S s x) :=
  hS.2.1 ht hs x

/-- For a continuous semigroup $S$, the time-$t$ map $S_t : H \to H$ is continuous for every
$t \ge 0$. -/
lemma IsContinuousSemigroup.continuous_map {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (S t) :=
  hS.2.2 ht

/-- For a continuous semigroup $S$, the time-$0$ image of any subset $B \subseteq H$ is $B$. -/
lemma IsContinuousSemigroup.image_zero {S : ℝ → H → H} (hS : IsContinuousSemigroup S) (B : Set H) :
    S 0 '' B = B := by
  ext x
  simp [hS.map_zero]

/-- For a continuous semigroup $S$, $S_{t + s}(B) = S_t(S_s(B))$ for all $t, s \ge 0$ and
$B \subseteq H$. -/
lemma IsContinuousSemigroup.image_add {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (B : Set H) :
    S (t + s) '' B = S t '' (S s '' B) :=
  Metric.semigroup_image_add_eq (fun _ _ h₁ h₂ x ↦ hS.map_add h₁ h₂ x) B ht hs

/-- For a continuous semigroup $S$, a subset $B \subseteq H$ is forward invariant if and only if
$S_t(B) \subseteq B$ for all strictly positive $t > 0$. -/
lemma IsContinuousSemigroup.isForwardInvariant_iff_forall_pos {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B : Set H} :
    IsForwardInvariant S B ↔ ∀ ⦃t : ℝ⦄, 0 < t → S t '' B ⊆ B := by
  rw [isForwardInvariant_iff_image_subset]
  constructor
  · exact fun h t ht ↦ h ht.le
  · intro h t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hS.image_zero]
    · exact h hpos

/-- If $(S_t, H)$ is a continuous semigroup and $B \subseteq H$ is forward invariant under $S$,
then $\overline{B}$ is forward invariant under $S$. -/
lemma IsForwardInvariant.closure_of_isContinuousSemigroup {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {B : Set H} (hB : IsForwardInvariant S B) :
    IsForwardInvariant S (closure B) := by
  rw [isForwardInvariant_iff_image_subset] at hB ⊢
  intro t ht
  calc
    S t '' closure B ⊆ closure (S t '' B) :=
      image_closure_subset_closure_image (hS.continuous_map ht)
    _ ⊆ closure B := closure_mono (hB ht)

/-- On any nontrivial topological space $H$, there exists a family $S : \mathbb{R} \to H \to H$
that is not a continuous semigroup. -/
theorem exists_not_isContinuousSemigroup [Nontrivial H] :
    ∃ S : ℝ → H → H, ¬ IsContinuousSemigroup S := by
  rcases exists_pair_ne H with ⟨x, y, hxy⟩
  refine ⟨fun _ _ ↦ y, fun h ↦ hxy ?_⟩
  exact (h.map_zero x).symm

end ContinuousSemigroups

section TauCetiBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every strongly continuous linear one-parameter semigroup ($C_0$-semigroup) on a real normed
space `X` induces a continuous dynamical semigroup via its real-time operator
`fun t x ↦ S.realOperator t x`. -/
theorem StronglyContinuousSemigroup.isContinuousSemigroup_realOperator
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsContinuousSemigroup (fun t x ↦ S.realOperator t x) :=
  ⟨S.realOperator_zero_apply,
    fun t s ht hs x ↦ S.realOperator_add_apply t s ht hs x,
    fun t _ ↦ (S.realOperator t).continuous⟩

/-- Every linear contraction $C_0$-semigroup on a real normed space `X` induces a continuous
dynamical semigroup via its real-time operator `fun t x ↦ S.realOperator t x`. -/
theorem ContractionSemigroup.isContinuousSemigroup_realOperator
    (S : TauCeti.Semigroups.ContractionSemigroup X) :
    IsContinuousSemigroup (fun t x ↦ S.realOperator t x) :=
  StronglyContinuousSemigroup.isContinuousSemigroup_realOperator S.toStronglyContinuousSemigroup

end TauCetiBridge

/-! ### Linear exponential contraction semigroup -/

section ExpContractionFlow

open Set Filter Topology

/-- For any $\gamma > 0$ and $C \in \mathbb{R}$, $C e^{-\gamma t} \to 0$ as $t \to +\infty$. -/
lemma tendsto_const_mul_exp_neg_mul_atTop_nhds_zero {γ : ℝ} (hγ : 0 < γ) (C : ℝ) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-γ * t)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul C

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear exponential contraction flow $S_\gamma(t)(x) = e^{-\gamma t} x$ on a real normed
space $E$. -/
@[expose]
noncomputable def expContractionFlow (γ : ℝ) (t : ℝ) (x : E) : E :=
  Real.exp (-γ * t) • x

/-- Function-level definitional equality for `PaperLib.Dynamics.Semigroup.expContractionFlow`. -/
lemma expContractionFlow_def (γ : ℝ) :
    expContractionFlow (E := E) γ = fun t x ↦ Real.exp (-γ * t) • x :=
  rfl

/-- Pointwise evaluation of the linear exponential contraction flow
$S_\gamma(t)(x) = e^{-\gamma t} x$. -/
@[simp, grind =]
lemma expContractionFlow_apply (γ t : ℝ) (x : E) :
    expContractionFlow γ t x = Real.exp (-γ * t) • x :=
  rfl

/-- At time $t = 0$, the linear exponential contraction flow acts as the identity on $E$. -/
@[grind =]
lemma expContractionFlow_zero (γ : ℝ) (x : E) :
    expContractionFlow γ 0 x = x := by
  simp [expContractionFlow_apply]

/-- The linear exponential contraction flow satisfies the group/semigroup law
$S_\gamma(t + s)(x) = S_\gamma(t)(S_\gamma(s)(x))$ for all $t, s \in \mathbb{R}$ and $x \in E$. -/
lemma expContractionFlow_add (γ t s : ℝ) (x : E) :
    expContractionFlow γ (t + s) x = expContractionFlow γ t (expContractionFlow γ s x) := by
  simp only [expContractionFlow_apply, smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- The linear exponential contraction flow preserves $0 \in E$ for all
$\gamma, t \in \mathbb{R}$. -/
lemma expContractionFlow_map_zero (γ t : ℝ) :
    expContractionFlow γ t (0 : E) = 0 := by
  simp [expContractionFlow_apply]

/-- The linear exponential contraction flow is additive in the state variable on $E$. -/
lemma expContractionFlow_map_add (γ t : ℝ) (x y : E) :
    expContractionFlow γ t (x + y) = expContractionFlow γ t x + expContractionFlow γ t y := by
  simp [expContractionFlow_apply, smul_add]

/-- The linear exponential contraction flow commutes with real scalar multiplication on $E$. -/
lemma expContractionFlow_map_smul (γ t c : ℝ) (x : E) :
    expContractionFlow γ t (c • x) = c • expContractionFlow γ t x := by
  rw [expContractionFlow_apply, expContractionFlow_apply, smul_comm]

/-- The time-$t$ linear exponential contraction operator $x \mapsto e^{-\gamma t} x$ bundled as a
continuous linear map on $E$. -/
@[expose]
noncomputable def expContractionCLM (γ t : ℝ) : E →L[ℝ] E :=
  Real.exp (-γ * t) • ContinuousLinearMap.id ℝ E

/-- Function-level definitional equality for `PaperLib.Dynamics.Semigroup.expContractionCLM`. -/
lemma expContractionCLM_def (γ t : ℝ) :
    expContractionCLM (E := E) γ t = Real.exp (-γ * t) • ContinuousLinearMap.id ℝ E :=
  rfl

/-- Pointwise evaluation of the bundled continuous linear exponential contraction operator. -/
@[simp, grind =]
lemma expContractionCLM_apply (γ t : ℝ) (x : E) :
    expContractionCLM γ t x = expContractionFlow γ t x :=
  rfl

/-- At time $t = 0$, the bundled continuous linear exponential contraction operator is the identity
continuous linear map on $E$. -/
@[simp]
lemma expContractionCLM_zero (γ : ℝ) :
    expContractionCLM (E := E) γ 0 = ContinuousLinearMap.id ℝ E := by
  ext x
  simp

/-- Semigroup composition law for `PaperLib.Dynamics.Semigroup.expContractionCLM`. -/
lemma expContractionCLM_add (γ t s : ℝ) :
    expContractionCLM (E := E) γ (t + s) =
      (expContractionCLM γ t).comp (expContractionCLM γ s) := by
  ext x
  exact expContractionFlow_add γ t s x

/-- Applying the bundled linear exponential contraction operator at time $-t$ after time $t$
recovers the identity on $E$. -/
lemma expContractionCLM_comp_neg (γ t : ℝ) (x : E) :
    expContractionCLM γ (-t) (expContractionCLM γ t x) = x := by
  rw [expContractionCLM_apply, expContractionCLM_apply, ← expContractionFlow_add, neg_add_cancel,
    expContractionFlow_zero]

/-- Applying the bundled linear exponential contraction operator at time $t$ after time $-t$
recovers the identity on $E$. -/
lemma expContractionCLM_neg_comp (γ t : ℝ) (x : E) :
    expContractionCLM γ t (expContractionCLM γ (-t) x) = x := by
  simpa only [neg_neg] using expContractionCLM_comp_neg γ (-t) x

/-- The time-$t$ linear exponential contraction operator $x \mapsto e^{-\gamma t} x$ bundled as a
continuous linear equivalence on $E$ with inverse $x \mapsto e^{\gamma t} x$. -/
@[expose]
noncomputable def expContractionCLE (γ t : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (expContractionCLM γ t) (expContractionCLM γ (-t))
    (expContractionCLM_comp_neg γ t) (expContractionCLM_neg_comp γ t)

/-- Function-level definitional equality for `PaperLib.Dynamics.Semigroup.expContractionCLE`. -/
lemma expContractionCLE_def (γ t : ℝ) :
    expContractionCLE (E := E) γ t =
      ContinuousLinearEquiv.equivOfInverse (expContractionCLM γ t) (expContractionCLM γ (-t))
        (expContractionCLM_comp_neg γ t) (expContractionCLM_neg_comp γ t) :=
  rfl

/-- Pointwise evaluation of the bundled continuous linear exponential contraction equivalence. -/
@[simp, grind =]
lemma expContractionCLE_apply (γ t : ℝ) (x : E) :
    expContractionCLE γ t x = expContractionFlow γ t x :=
  rfl

/-- Pointwise evaluation of the inverse of the bundled continuous linear exponential contraction
equivalence. -/
@[simp, grind =]
lemma expContractionCLE_symm_apply (γ t : ℝ) (x : E) :
    (expContractionCLE γ t).symm x = expContractionFlow γ (-t) x :=
  rfl

/-- At time $t = 0$, the bundled continuous linear exponential contraction equivalence is
`ContinuousLinearEquiv.refl ℝ E`. -/
@[simp]
lemma expContractionCLE_zero (γ : ℝ) :
    expContractionCLE (E := E) γ 0 = ContinuousLinearEquiv.refl ℝ E := by
  ext x
  simp

/-- Group composition law for `PaperLib.Dynamics.Semigroup.expContractionCLE` under `trans`. -/
lemma expContractionCLE_add (γ t s : ℝ) :
    expContractionCLE (E := E) γ (t + s) =
      (expContractionCLE γ s).trans (expContractionCLE γ t) := by
  ext x
  exact expContractionFlow_add γ t s x

/-- The inverse of `expContractionCLE γ t` is `expContractionCLE γ (-t)`. -/
@[simp]
lemma expContractionCLE_symm (γ t : ℝ) :
    (expContractionCLE (E := E) γ t).symm = expContractionCLE γ (-t) := by
  ext x
  rfl

/-- Norm scaling identity $\|S_\gamma(t)(x)\| = e^{-\gamma t}\|x\|$ for the linear exponential
contraction flow. -/
@[grind =]
lemma norm_expContractionFlow (γ t : ℝ) (x : E) :
    ‖expContractionFlow γ t x‖ = Real.exp (-γ * t) * ‖x‖ := by
  rw [expContractionFlow_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Distance scaling identity $d(S_\gamma(t)(x), S_\gamma(t)(y)) = e^{-\gamma t} d(x, y)$ for the
linear exponential contraction flow. -/
lemma dist_expContractionFlow (γ t : ℝ) (x y : E) :
    dist (expContractionFlow γ t x) (expContractionFlow γ t y) =
      Real.exp (-γ * t) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, expContractionFlow_apply, expContractionFlow_apply, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- For every $\gamma \in \mathbb{R}$, the linear exponential contraction flow is a continuous
semigroup on $E$. -/
theorem isContinuousSemigroup_expContractionFlow (γ : ℝ) :
    IsContinuousSemigroup (expContractionFlow (E := E) γ) :=
  ⟨expContractionFlow_zero γ, fun t s _ _ x ↦ expContractionFlow_add γ t s x,
    fun t _ ↦ (expContractionCLM γ t).continuous⟩

/-- Any closed ball around the origin is forward invariant under the linear exponential contraction
flow when $\gamma \ge 0$. -/
theorem isForwardInvariant_closedBall_expContractionFlow {γ : ℝ} (hγ : 0 ≤ γ) (R : ℝ) :
    IsForwardInvariant (expContractionFlow (E := E) γ) (Metric.closedBall 0 R) := by
  intro t ht x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [norm_expContractionFlow]
  have hexp : Real.exp (-γ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc
    Real.exp (-γ * t) * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖
    _ ≤ R := hx

/-- The singleton $\{0\}$ is strictly invariant under the linear exponential contraction flow for
every $\gamma \in \mathbb{R}$. -/
theorem isStrictlyInvariant_singleton_zero_expContractionFlow (γ : ℝ) :
    IsStrictlyInvariant (expContractionFlow (E := E) γ) ({0} : Set E) := by
  intro _ _
  ext y
  simp [expContractionFlow_apply]

/-- On a nontrivial normed space, a singleton $\{v\}$ with $v \ne 0$ is not forward invariant
under the linear exponential contraction flow with $\gamma = 1$. -/
theorem exists_not_isForwardInvariant_expContractionFlow [Nontrivial E] :
    ∃ B : Set E, B.Nonempty ∧ ¬ IsForwardInvariant (expContractionFlow (E := E) 1) B := by
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  refine ⟨{v}, singleton_nonempty v, fun h ↦ ?_⟩
  have hmem : expContractionFlow 1 1 v ∈ ({v} : Set E) :=
    IsForwardInvariant.mem_of_mem h zero_le_one rfl
  rw [mem_singleton_iff, expContractionFlow_apply] at hmem
  have hnorm : ‖Real.exp (-1 * 1) • v‖ = ‖v‖ := congr_arg norm hmem
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hnorm
  have hexp : Real.exp (-1 * 1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

end ExpContractionFlow

/-! ### Uniform attraction, dissipativity, asymptotic smoothness, and global attractors -/

section DissipativityGlobalAttractors

open Set Filter Topology Bornology Metric
open scoped ENNReal

variable {H : Type*} [PseudoMetricSpace H]

/-- A subset $K \subseteq H$ uniformly attracts a subset $D \subseteq H$ under
$S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ if the extended Hausdorff semidistance
$d_H^{\mathrm{ext}}(S_t(D), K)$ converges to $0$ in $[0, \infty]$ as $t \to +\infty$. -/
@[expose]
def UniformlyAttracts (S : ℝ → H → H) (K D : Set H) : Prop :=
  Tendsto (fun t ↦ hausdorffESemidist (S t '' D) K) atTop (𝓝 0)

/-- Unfolding characterization of uniform attraction in terms of the extended Hausdorff
semidistance. -/
@[grind =]
lemma uniformlyAttracts_iff {S : ℝ → H → H} {K D : Set H} :
    UniformlyAttracts S K D ↔
      Tendsto (fun t ↦ hausdorffESemidist (S t '' D) K) atTop (𝓝 0) :=
  Iff.rfl

/-- The empty set $\emptyset \subseteq H$ is uniformly attracted by any subset $K \subseteq H$
under $S$. -/
lemma uniformlyAttracts_empty (S : ℝ → H → H) (K : Set H) :
    UniformlyAttracts S K (∅ : Set H) := by
  simp [uniformlyAttracts_iff]

/-- Monotonicity of uniform attraction in the attracted set: if $K$ uniformly attracts $D_2$ and
$D_1 \subseteq D_2$, then $K$ uniformly attracts $D_1$. -/
lemma UniformlyAttracts.mono_right {S : ℝ → H → H} {K D₁ D₂ : Set H}
    (h : UniformlyAttracts S K D₂) (hsub : D₁ ⊆ D₂) :
    UniformlyAttracts S K D₁ :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun _ ↦ hausdorffESemidist_mono_left (image_mono hsub))

/-- Monotonicity of uniform attraction in the attracting set: if $K_1$ uniformly attracts $D$ and
$K_1 \subseteq K_2$, then $K_2$ uniformly attracts $D$. -/
lemma UniformlyAttracts.mono_left {S : ℝ → H → H} {K₁ K₂ D : Set H}
    (h : UniformlyAttracts S K₁ D) (hsub : K₁ ⊆ K₂) :
    UniformlyAttracts S K₂ D :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun _ ↦ hausdorffESemidist_anti_right hsub)

/-- If $K \subseteq H$ uniformly attracts a nonempty subset $D \subseteq H$ under $S$, then $K$ is
nonempty. -/
lemma UniformlyAttracts.nonempty_of_nonempty {S : ℝ → H → H} {K D : Set H}
    (h : UniformlyAttracts S K D) (hD : D.Nonempty) :
    K.Nonempty := by
  by_contra hK
  rw [not_nonempty_iff_eq_empty] at hK
  subst hK
  have htop : (fun t : ℝ ↦ hausdorffESemidist (S t '' D) ∅) = fun _ ↦ ⊤ := by
    ext t
    exact hausdorffESemidist_empty_right (hD.image (S t))
  have hlim : Tendsto (fun _ : ℝ ↦ (⊤ : ℝ≥0∞)) atTop (𝓝 0) := htop ▸ h
  exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- If $K \subseteq H$ uniformly attracts $D \subseteq H$ under $S$, then the real-valued Hausdorff
semidistance $d_H(S_t(D), K)$ converges to $0$ as $t \to +\infty$. -/
lemma UniformlyAttracts.tendsto_hausdorffSemidist {S : ℝ → H → H} {K D : Set H}
    (h : UniformlyAttracts S K D) :
    Tendsto (fun t ↦ hausdorffSemidist (S t '' D) K) atTop (𝓝 0) := by
  have h_toReal : Tendsto (fun t ↦ (hausdorffESemidist (S t '' D) K).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  exact h_toReal.congr fun t ↦ toReal_hausdorffESemidist (S t '' D) K

/-- If $D \ne \emptyset \implies K \ne \emptyset$, $S_t(D)$ is eventually bounded as
$t \to +\infty$, and $d_H(S_t(D), K) \to 0$ in $\mathbb{R}$, then $K$ uniformly attracts $D$. -/
lemma uniformlyAttracts_of_tendsto_hausdorffSemidist {S : ℝ → H → H} {K D : Set H}
    (hK : D.Nonempty → K.Nonempty) (hbdd : ∀ᶠ t in atTop, IsBounded (S t '' D))
    (htend : Tendsto (fun t ↦ hausdorffSemidist (S t '' D) K) atTop (𝓝 0)) :
    UniformlyAttracts S K D := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact uniformlyAttracts_empty S K
  · have hK_ne := hK hD
    have h_eq : (fun t ↦ ENNReal.ofReal (hausdorffSemidist (S t '' D) K)) =ᶠ[atTop]
        fun t ↦ hausdorffESemidist (S t '' D) K := by
      filter_upwards [hbdd] with t ht
      exact ofReal_hausdorffSemidist ht hK_ne
    have h_ofReal :
        Tendsto (fun t ↦ ENNReal.ofReal (hausdorffSemidist (S t '' D) K)) atTop (𝓝 0) := by
      have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
      exact h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp htend
    exact h_ofReal.congr' h_eq

/-- When $S_t(D)$ is eventually bounded as $t \to +\infty$, uniform attraction of $D$ by $K$ is
equivalent to $(D \ne \emptyset \implies K \ne \emptyset)$ together with
$\lim_{t \to +\infty} d_H(S_t(D), K) = 0$ in $\mathbb{R}$. -/
theorem uniformlyAttracts_iff_tendsto_hausdorffSemidist {S : ℝ → H → H} {K D : Set H}
    (hbdd : ∀ᶠ t in atTop, IsBounded (S t '' D)) :
    UniformlyAttracts S K D ↔
      (D.Nonempty → K.Nonempty) ∧
        Tendsto (fun t ↦ hausdorffSemidist (S t '' D) K) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.nonempty_of_nonempty, h.tendsto_hausdorffSemidist⟩,
   fun ⟨hK, htend⟩ ↦ uniformlyAttracts_of_tendsto_hausdorffSemidist hK hbdd htend⟩

/-- A subset $B_0 \subseteq H$ of a pseudometric space $H$ is an absorbing set for
$S : \mathbb{R} \to H \to H$ if for every bounded set $B \subseteq H$ there exists $t_B \ge 0$ such
that $S_t(B) \subseteq B_0$ for all $t \ge t_B$. -/
@[expose]
def IsAbsorbingSet (S : ℝ → H → H) (B₀ : Set H) : Prop :=
  ∀ B : Set H, IsBounded B → ∃ t_B ≥ 0, ∀ ⦃t : ℝ⦄, t_B ≤ t → S t '' B ⊆ B₀

/-- A subset $B_0 \subseteq H$ is an absorbing set for $S$ if and only if for every bounded set
$B \subseteq H$ there exists $t_B \ge 0$ such that $S_t(B) \subseteq B_0$ for all $t \ge t_B$. -/
@[grind =]
lemma isAbsorbingSet_iff {S : ℝ → H → H} {B₀ : Set H} :
    IsAbsorbingSet S B₀ ↔
      ∀ B : Set H, IsBounded B → ∃ t_B ≥ 0, ∀ ⦃t : ℝ⦄, t_B ≤ t → S t '' B ⊆ B₀ :=
  Iff.rfl

/-- A family $S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ is ultimately dissipative if
it possesses a bounded absorbing set $B_0 \subseteq H$. -/
@[expose]
def IsUltimatelyDissipative (S : ℝ → H → H) : Prop :=
  ∃ B₀ : Set H, IsBounded B₀ ∧ IsAbsorbingSet S B₀

/-- A family $S : \mathbb{R} \to H \to H$ is ultimately dissipative if and only if there exists a
bounded absorbing set $B_0 \subseteq H$ for $S$. -/
@[grind =]
lemma isUltimatelyDissipative_iff {S : ℝ → H → H} :
    IsUltimatelyDissipative S ↔ ∃ B₀ : Set H, IsBounded B₀ ∧ IsAbsorbingSet S B₀ :=
  Iff.rfl

/-- A family $S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ has a compact attracting set
if there exists a compact set $K \subseteq H$ that uniformly attracts every bounded set
$D \subseteq H$. -/
@[expose]
def HasCompactAttractingSet (S : ℝ → H → H) : Prop :=
  ∃ K : Set H, IsCompact K ∧ ∀ D : Set H, IsBounded D → UniformlyAttracts S K D

/-- A family $S : \mathbb{R} \to H \to H$ has a compact attracting set if and only if there exists
a compact set $K \subseteq H$ that uniformly attracts every bounded subset $D \subseteq H$. -/
@[grind =]
lemma hasCompactAttractingSet_iff {S : ℝ → H → H} :
    HasCompactAttractingSet S ↔
      ∃ K : Set H, IsCompact K ∧ ∀ D : Set H, IsBounded D → UniformlyAttracts S K D :=
  Iff.rfl

/-- A family $S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ is asymptotically smooth if
for every bounded forward invariant set $D \subseteq H$ there exists a compact set
$K \subseteq \overline{D}$ that uniformly attracts $D$. -/
@[expose]
def IsAsymptoticallySmooth (S : ℝ → H → H) : Prop :=
  ∀ D : Set H, IsBounded D → IsForwardInvariant S D →
    ∃ K : Set H, IsCompact K ∧ K ⊆ closure D ∧ UniformlyAttracts S K D

/-- A family $S : \mathbb{R} \to H \to H$ is asymptotically smooth if and only if for every bounded
forward invariant subset $D \subseteq H$ there exists a compact subset $K \subseteq \overline{D}$
that uniformly attracts $D$. -/
@[grind =]
lemma isAsymptoticallySmooth_iff {S : ℝ → H → H} :
    IsAsymptoticallySmooth S ↔
      ∀ D : Set H, IsBounded D → IsForwardInvariant S D →
        ∃ K : Set H, IsCompact K ∧ K ⊆ closure D ∧ UniformlyAttracts S K D :=
  Iff.rfl

/-- A subset $A \subseteq H$ of a pseudometric space $H$ is a global attractor for
$S : \mathbb{R} \to H \to H$ if $A$ is closed, bounded, strictly invariant ($S_t(A) = A$ for all
$t \ge 0$), and uniformly attracts every bounded set $D \subseteq H$. -/
@[expose]
def IsGlobalAttractor (S : ℝ → H → H) (A : Set H) : Prop :=
  IsClosed A ∧ IsBounded A ∧ IsStrictlyInvariant S A ∧
    ∀ D : Set H, IsBounded D → UniformlyAttracts S A D

/-- A subset $A \subseteq H$ is a global attractor for $S$ if and only if $A$ is closed, bounded,
strictly invariant under $S$, and uniformly attracts every bounded subset $D \subseteq H$. -/
@[grind =]
lemma isGlobalAttractor_iff {S : ℝ → H → H} {A : Set H} :
    IsGlobalAttractor S A ↔
      IsClosed A ∧ IsBounded A ∧ IsStrictlyInvariant S A ∧
        ∀ D : Set H, IsBounded D → UniformlyAttracts S A D :=
  Iff.rfl

/-- Every global attractor $A \subseteq H$ for $S$ is closed in $H$. -/
lemma IsGlobalAttractor.isClosed {S : ℝ → H → H} {A : Set H} (hA : IsGlobalAttractor S A) :
    IsClosed A :=
  hA.1

/-- Every global attractor $A \subseteq H$ for $S$ is bounded in $H$. -/
lemma IsGlobalAttractor.isBounded {S : ℝ → H → H} {A : Set H} (hA : IsGlobalAttractor S A) :
    IsBounded A :=
  hA.2.1

/-- Every global attractor $A \subseteq H$ for $S$ is strictly invariant under $S$. -/
lemma IsGlobalAttractor.isStrictlyInvariant {S : ℝ → H → H} {A : Set H}
    (hA : IsGlobalAttractor S A) :
    IsStrictlyInvariant S A :=
  hA.2.2.1

/-- Every global attractor $A \subseteq H$ for $S$ uniformly attracts every bounded subset
$D \subseteq H$. -/
lemma IsGlobalAttractor.uniformlyAttracts {S : ℝ → H → H} {A : Set H}
    (hA : IsGlobalAttractor S A) {D : Set H} (hD : IsBounded D) :
    UniformlyAttracts S A D :=
  hA.2.2.2 D hD

/-- A subset $A \subseteq H$ of a pseudometric space $H$ is a compact global attractor for
$S : \mathbb{R} \to H \to H$ if $A$ is compact, strictly invariant ($S_t(A) = A$ for all
$t \ge 0$), and uniformly attracts every bounded set $D \subseteq H$. -/
@[expose]
def IsCompactGlobalAttractor (S : ℝ → H → H) (A : Set H) : Prop :=
  IsCompact A ∧ IsStrictlyInvariant S A ∧ ∀ D : Set H, IsBounded D → UniformlyAttracts S A D

/-- A subset $A \subseteq H$ is a compact global attractor for $S$ if and only if $A$ is compact,
strictly invariant under $S$, and uniformly attracts every bounded subset $D \subseteq H$. -/
@[grind =]
lemma isCompactGlobalAttractor_iff {S : ℝ → H → H} {A : Set H} :
    IsCompactGlobalAttractor S A ↔
      IsCompact A ∧ IsStrictlyInvariant S A ∧
        ∀ D : Set H, IsBounded D → UniformlyAttracts S A D :=
  Iff.rfl

/-- Every compact global attractor $A \subseteq H$ for $S$ is compact in $H$. -/
lemma IsCompactGlobalAttractor.isCompact {S : ℝ → H → H} {A : Set H}
    (hA : IsCompactGlobalAttractor S A) :
    IsCompact A :=
  hA.1

/-- Every compact global attractor $A \subseteq H$ for $S$ is strictly invariant under $S$. -/
lemma IsCompactGlobalAttractor.isStrictlyInvariant {S : ℝ → H → H} {A : Set H}
    (hA : IsCompactGlobalAttractor S A) :
    IsStrictlyInvariant S A :=
  hA.2.1

/-- Every compact global attractor $A \subseteq H$ for $S$ uniformly attracts every bounded subset
$D \subseteq H$. -/
lemma IsCompactGlobalAttractor.uniformlyAttracts {S : ℝ → H → H} {A : Set H}
    (hA : IsCompactGlobalAttractor S A) {D : Set H} (hD : IsBounded D) :
    UniformlyAttracts S A D :=
  hA.2.2 D hD

/-- If $S : \mathbb{R} \to H \to H$ admits a compact global attractor $A \subseteq H$, then $S$
has a compact attracting set. -/
lemma IsCompactGlobalAttractor.hasCompactAttractingSet {S : ℝ → H → H} {A : Set H}
    (hA : IsCompactGlobalAttractor S A) :
    HasCompactAttractingSet S :=
  ⟨A, hA.isCompact, fun _ hD ↦ hA.uniformlyAttracts hD⟩

end DissipativityGlobalAttractors

section MetricCompactGlobalAttractor

open Bornology

variable {H : Type*} [MetricSpace H]

/-- In a metric space $H$, every compact global attractor for $S$ is a global attractor for $S$. -/
lemma IsCompactGlobalAttractor.isGlobalAttractor {S : ℝ → H → H} {A : Set H}
    (hA : IsCompactGlobalAttractor S A) :
    IsGlobalAttractor S A :=
  ⟨hA.isCompact.isClosed, hA.isCompact.isBounded, hA.isStrictlyInvariant,
    fun _ hD ↦ hA.uniformlyAttracts hD⟩

end MetricCompactGlobalAttractor

/-! ### Concrete invariance, attraction, and dissipativity examples -/

section NonVacuityExamples

open Set Filter Bornology Metric

/-- The closed half-line $[0, \infty) \subseteq \mathbb{R}$ is strictly invariant under the
linear exponential contraction flow with rate $\gamma = 1$. -/
lemma isStrictlyInvariant_Ici_zero_expContractionFlow :
    IsStrictlyInvariant (expContractionFlow (E := ℝ) 1) (Ici (0 : ℝ)) := by
  intro t _
  ext y
  simp only [mem_image, mem_Ici, expContractionFlow_apply, smul_eq_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le hx
  · intro hy
    refine ⟨Real.exp (1 * t) * y, mul_nonneg (Real.exp_pos _).le hy, ?_⟩
    have h0 : -1 * t + 1 * t = 0 := by ring
    rw [← mul_assoc, ← Real.exp_add, h0, Real.exp_zero, one_mul]

/-- The closed unit ball $[-1, 1] \subseteq \mathbb{R}$ is not strictly invariant under the
linear exponential contraction flow with rate $\gamma = 1$. -/
lemma not_isStrictlyInvariant_closedBall_expContractionFlow :
    ¬ IsStrictlyInvariant (expContractionFlow (E := ℝ) 1) (Metric.closedBall 0 1) := by
  intro h_inv
  have h1 : (1 : ℝ) ∈ expContractionFlow (E := ℝ) 1 1 '' Metric.closedBall 0 1 := by
    rw [h_inv zero_le_one]
    simp
  rcases h1 with ⟨x, hx, hxeq⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  rw [expContractionFlow_apply, smul_eq_mul] at hxeq
  have hexp : Real.exp (-1 * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hprod : Real.exp (-1 * 1) * x ≤ Real.exp (-1 * 1) * 1 :=
    mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) (Real.exp_pos _).le
  linarith

/-- The closed unit ball $[-1, 1] \subseteq \mathbb{R}$ is not a global attractor for the linear
exponential contraction flow with rate $\gamma = 1$. -/
lemma not_isGlobalAttractor_closedBall_expContractionFlow :
    ¬ IsGlobalAttractor (expContractionFlow (E := ℝ) 1) (Metric.closedBall 0 1) :=
  fun hA ↦ not_isStrictlyInvariant_closedBall_expContractionFlow hA.isStrictlyInvariant

/-- The closed unit ball $[-1, 1] \subseteq \mathbb{R}$ is not a compact global attractor for the
linear exponential contraction flow with rate $\gamma = 1$. -/
lemma not_isCompactGlobalAttractor_closedBall_expContractionFlow :
    ¬ IsCompactGlobalAttractor (expContractionFlow (E := ℝ) 1) (Metric.closedBall 0 1) :=
  fun hA ↦ not_isStrictlyInvariant_closedBall_expContractionFlow hA.isStrictlyInvariant

/-- Under the stationary flow $S_0(t)(x) = x$ on $\mathbb{R}$, the singleton $\{0\}$ does not
uniformly attract $\{1\}$. -/
lemma not_uniformlyAttracts_singleton_expContractionFlow_zero :
    ¬ UniformlyAttracts (expContractionFlow (E := ℝ) 0) ({0} : Set ℝ) ({1} : Set ℝ) := by
  intro h_attr
  have h_const : ∀ t : ℝ,
      hausdorffSemidist (expContractionFlow (E := ℝ) 0 t '' ({1} : Set ℝ)) {0} =
        hausdorffSemidist ({1} : Set ℝ) {0} := fun _ ↦ by simp [expContractionFlow_apply]
  have h_zero : hausdorffSemidist ({1} : Set ℝ) {0} = 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      (h_attr.tendsto_hausdorffSemidist.congr h_const)
  have h10 : (1 : ℝ) ∈ closure ({0} : Set ℝ) :=
    subset_closure_of_hausdorffSemidist_eq_zero isBounded_singleton (singleton_nonempty 0)
      h_zero rfl
  rw [closure_singleton, mem_singleton_iff] at h10
  exact one_ne_zero h10

/-- Under the stationary flow $S_0(t)(x) = x$ on $\mathbb{R}$, the closed unit ball $[-1, 1]$ is
not an absorbing set. -/
lemma not_isAbsorbingSet_closedBall_expContractionFlow_zero :
    ¬ IsAbsorbingSet (expContractionFlow (E := ℝ) 0) (Metric.closedBall 0 1) := by
  intro h_abs
  rcases h_abs {2} isBounded_singleton with ⟨t₀, _, ht₀⟩
  have hmem : expContractionFlow (E := ℝ) 0 t₀ 2 ∈ Metric.closedBall (0 : ℝ) 1 :=
    ht₀ le_rfl ⟨2, rfl, rfl⟩
  rw [expContractionFlow_apply, neg_zero, zero_mul, Real.exp_zero, one_smul,
    mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos zero_lt_two] at hmem
  linarith

/-- The translation flow $T_t(x) = x + t$ on $\mathbb{R}$ is not ultimately dissipative. -/
lemma not_isUltimatelyDissipative_add_right :
    ¬ IsUltimatelyDissipative (fun (t : ℝ) (x : ℝ) ↦ x + t) := by
  rintro ⟨B, hB_bdd, hB_abs⟩
  rcases hB_bdd.subset_closedBall 0 with ⟨R, hR⟩
  rcases hB_abs {0} isBounded_singleton with ⟨t₀, ht₀_nonneg, h_abs⟩
  let t := max t₀ (max R 0 + 1)
  have ht_mem : (0 : ℝ) + t ∈ B := h_abs (le_max_left _ _) ⟨0, rfl, rfl⟩
  have ht_le : ‖(0 : ℝ) + t‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hR ht_mem)).trans (le_max_left R 0)
  have ht_pos : 0 ≤ t := ht₀_nonneg.trans (le_max_left _ _)
  rw [zero_add, Real.norm_of_nonneg ht_pos] at ht_le
  have ht_ge : max R 0 + 1 ≤ t := le_max_right _ _
  linarith

/-- The translation flow $T_t(x) = x + t$ on $\mathbb{R}$ does not have a compact attracting
set. -/
lemma not_hasCompactAttractingSet_add_right :
    ¬ HasCompactAttractingSet (fun (t : ℝ) (x : ℝ) ↦ x + t) := by
  rintro ⟨K, hK_compact, hK_attr⟩
  have h0_attr : UniformlyAttracts (fun (t : ℝ) (x : ℝ) ↦ x + t) K {0} :=
    hK_attr {0} isBounded_singleton
  have hK_ne : K.Nonempty := h0_attr.nonempty_of_nonempty (singleton_nonempty 0)
  rcases hK_compact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hev := (Metric.tendsto_nhds.mp h0_attr.tendsto_hausdorffSemidist) 1 zero_lt_one
  rcases eventually_atTop.mp hev with ⟨T, hT⟩
  let t := max T (max R 0 + 2)
  have ht_dist : hausdorffSemidist ((fun x : ℝ ↦ x + t) '' ({0} : Set ℝ)) K < 1 := by
    have h := hT t (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffSemidist_nonneg _ _)] at h
    exact h
  have ht_bdd : IsBounded ((fun x : ℝ ↦ x + t) '' ({0} : Set ℝ)) := by
    rw [image_singleton]
    exact isBounded_singleton
  have h_inf : Metric.infDist (0 + t) K ≤
      hausdorffSemidist ((fun x : ℝ ↦ x + t) '' ({0} : Set ℝ)) K :=
    infDist_le_hausdorffSemidist ht_bdd ⟨0, rfl, rfl⟩
  rcases hK_compact.exists_infDist_eq_dist hK_ne (0 + t) with ⟨k, hk, hk_eq⟩
  have hk_le : ‖k‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hk)).trans (le_max_left R 0)
  have ht_ge : max R 0 + 2 ≤ t := le_max_right _ _
  have htk : max R 0 + 2 - max R 0 ≤ dist (0 + t) k := by
    rw [Real.dist_eq, zero_add]
    rw [Real.norm_eq_abs] at hk_le
    linarith [le_abs_self (t - k), le_abs_self k]
  linarith

/-- On the open half-line $(0, \infty)$ equipped with the Euclidean metric, the truncation
semigroup $S_t(x) = \min(x, 1)$ is not asymptotically smooth. -/
lemma not_isAsymptoticallySmooth_min_Ioi :
    ¬ IsAsymptoticallySmooth
      (Function.const ℝ fun x : Ioi (0 : ℝ) ↦ ⟨min x.1 1, lt_min x.2 zero_lt_one⟩) := by
  intro h_smooth
  let x₁ : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hD_bdd : IsBounded (Iic x₁) := by
    rw [Metric.isBounded_iff]
    refine ⟨1, fun x hx y hy ↦ ?_⟩
    have hx1 : x.1 ≤ 1 := hx
    have hy1 : y.1 ≤ 1 := hy
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [mem_Ioi.mp x.2], by linarith [mem_Ioi.mp y.2]⟩
  have hD_img : ∀ t : ℝ,
      (fun (x : Ioi (0 : ℝ)) ↦ (⟨min x.1 1, lt_min x.2 zero_lt_one⟩ : Ioi (0 : ℝ))) '' Iic x₁ =
        Iic x₁ := by
    intro _
    ext y
    simp only [mem_image, mem_Iic, x₁]
    constructor
    · rintro ⟨x, _, rfl⟩
      exact min_le_right x.1 1
    · intro hy
      exact ⟨y, hy, Subtype.ext (min_eq_left hy)⟩
  have hD_inv : IsForwardInvariant
      (Function.const ℝ fun x : Ioi (0 : ℝ) ↦ ⟨min x.1 1, lt_min x.2 zero_lt_one⟩) (Iic x₁) :=
    isForwardInvariant_iff_image_subset.mpr fun t _ ↦ (hD_img t).subset
  rcases h_smooth (Iic x₁) hD_bdd hD_inv with ⟨K, hK_compact, _, hK_attr⟩
  have hK_ne : K.Nonempty := hK_attr.nonempty_of_nonempty ⟨x₁, le_rfl⟩
  have h_const : ∀ t : ℝ,
      hausdorffSemidist
        ((fun (x : Ioi (0 : ℝ)) ↦
          (⟨min x.1 1, lt_min x.2 zero_lt_one⟩ : Ioi (0 : ℝ))) '' Iic x₁) K =
        hausdorffSemidist (Iic x₁) K := fun t ↦ by rw [hD_img t]
  have h_zero : hausdorffSemidist (Iic x₁) K = 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      (hK_attr.tendsto_hausdorffSemidist.congr h_const)
  have hD_sub_K : Iic x₁ ⊆ K := by
    rw [← hK_compact.isClosed.closure_eq]
    exact subset_closure_of_hausdorffSemidist_eq_zero hD_bdd hK_ne h_zero
  rcases hK_compact.exists_isMinOn hK_ne continuous_subtype_val.continuousOn with
    ⟨k₀, _, hk₀_min⟩
  let y : Ioi (0 : ℝ) := ⟨min (k₀.1 / 2) 1, lt_min (half_pos k₀.2) zero_lt_one⟩
  have hy_D : y ∈ Iic x₁ := min_le_right (k₀.1 / 2) 1
  have hk₀_le : k₀.1 ≤ y.1 := hk₀_min (hD_sub_K hy_D)
  have hy_le : y.1 ≤ k₀.1 / 2 := min_le_left (k₀.1 / 2) 1
  linarith [mem_Ioi.mp k₀.2]

end NonVacuityExamples

end PaperLib.Dynamics.Semigroup
