/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/ODE/FilippovSignum.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/ODE/FilippovSignum.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.ODE.DifferentialInclusion

import SVaiterLib.PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Filippov Set-Valued Signum Inclusions, AC Lyapunov Calculus, and Global Existence

This module develops Filippov differential inclusion infrastructure on real normed and Euclidean
spaces, extending `PaperLib.Analysis.ODE.DifferentialInclusion`:

1. **Scalar and coordinatewise set-valued signum** (`ODE.scalarSgn`, `ODE.setValuedSgn`,
   `ODE.euclideanSetValuedSgn`): exact algebraic characterizations, compactness, convexity,
   Marchaud regularity, inner-product identity `⟪z, η⟫ = ∑ i, |z i|`, Euclidean norm bound
   `‖η‖ ≤ √|ι|`, and continuous linear pullback/image closure for Marchaud maps
   (`ODE.isMarchaudMap_comp_clm`, `ODE.isMarchaudMap_image_clm`,
   `ODE.isMarchaudMap_image_comp_clm`).
2. **Non-autonomous differential inclusion solutions** (`ODE.IsNonautDiffInclusionSolOn`,
   `ODE.IsNonautDiffInclusionSolFrom`): Bochner-integral finite-horizon and global solutions of
   $\dot{\gamma}(t) \in F(t, \gamma(t))$, absolute continuity and a.e. derivative membership,
   subinterval restriction, field monotonicity, time shifts, concatenation, and equivalence with
   autonomous `ODE.IsDiffInclusionSol`.
3. **Almost-everywhere AC calculus, quadratic Lyapunov dissipation, exponential decay, and AC
   Barbalat** (`ODE.bilinear_sub_eq_intervalIntegral`, `ODE.symm_bilinear_sub_eq_intervalIntegral`,
   `ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos`,
   `ODE.le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le`,
   `ODE.integral_norm_sq_le_of_lyapunov_dissipation`,
   `ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd`): bilinear and quadratic
   chain rules along absolutely continuous curves, a.e. nonincrease and exponential decay,
   $L^2$-dissipation bounds, and an absolutely continuous Barbalat convergence lemma.
4. **Global Filippov existence for affine-plus-bounded-Marchaud inclusions**
   (`ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud`,
   `ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud`): finite-horizon Euler–Carathéodory
   approximation with Arzelà–Ascoli compactness (`BoundedContinuousFunction.arzela_ascoli`) and
   convex slope averaging, extended globally to $[t_0, \infty)$ by unit-interval concatenation.

## Main declarations

- `ODE.scalarSgn`, `ODE.setValuedSgn`, `ODE.mem_setValuedSgn_iff`, `ODE.isMarchaudMap_setValuedSgn`:
  scalar signum and Filippov set-valued signum.
- `ODE.euclideanSetValuedSgn`, `ODE.inner_of_mem_euclideanSetValuedSgn`,
  `ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn`,
  `ODE.isMarchaudMap_euclideanSetValuedSgn`, `ODE.isMarchaudMap_comp_clm`,
  `ODE.isMarchaudMap_image_clm`, `ODE.isMarchaudMap_image_comp_clm`: coordinatewise Euclidean
  signum and continuous linear closure rules for Marchaud maps.
- `ODE.IsNonautDiffInclusionSolOn`, `ODE.IsNonautDiffInclusionSolFrom`,
  `ODE.IsNonautDiffInclusionSolOn.mono`, `ODE.IsNonautDiffInclusionSolOn.shift`,
  `ODE.IsNonautDiffInclusionSolOn.concat`, `ODE.IsNonautDiffInclusionSolFrom.shift`,
  `ODE.IsNonautDiffInclusionSolFrom.concat`,
  `ODE.isDiffInclusionSol_iff_isNonautDiffInclusionSolFrom`: non-autonomous differential inclusion
  solutions and structural invariance.
- `ODE.bilinear_sub_eq_intervalIntegral`, `ODE.symm_bilinear_sub_eq_intervalIntegral`,
  `ODE.norm_sq_sub_eq_intervalIntegral`: bilinear and quadratic AC integral identities.
- `ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos`,
  `ODE.le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le`,
  `ODE.integral_norm_sq_le_of_lyapunov_dissipation`,
  `ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd`: AC Lyapunov dissipation,
  exponential decay, and Barbalat convergence.
- `ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud`,
  `ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud`: finite-horizon and global Filippov
  existence for affine-plus-bounded-Marchaud non-autonomous inclusions.
- `ODE.exists_mem_and_not_mem_setValuedSgn`, `ODE.exists_isNonautDiffInclusionSolFrom_and_not`,
  `ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud_witness`: nontrivial witnesses.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped BoundedContinuousFunction NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## 1. Scalar and Coordinatewise Set-Valued Signum -/

section ScalarSignum

/-- Scalar real signum function taking values `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`.
-/
noncomputable def scalarSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `ODE.scalarSgn`. -/
theorem scalarSgn_def (x : ℝ) :
    scalarSgn x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

@[simp]
theorem scalarSgn_of_pos {x : ℝ} (hx : 0 < x) : scalarSgn x = 1 := ite_eq_left hx

@[simp]
theorem scalarSgn_of_neg {x : ℝ} (hx : x < 0) : scalarSgn x = -1 := by
  rw [scalarSgn_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]

@[simp]
theorem scalarSgn_zero : scalarSgn 0 = 0 := by simp [scalarSgn_def]

@[simp, grind =]
theorem scalarSgn_neg (x : ℝ) : scalarSgn (-x) = -scalarSgn x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [scalarSgn_of_neg hx, scalarSgn_of_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [scalarSgn_of_pos hx, scalarSgn_of_neg (neg_lt_zero.mpr hx)]

/-- The scalar signum has absolute value at most `1`. -/
theorem abs_scalarSgn_le_one (x : ℝ) : |scalarSgn x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> simp [*]

/-- Multiplying any real number `x` by `ODE.scalarSgn x` recovers `|x|`. -/
theorem mul_scalarSgn_eq_abs (x : ℝ) : x * scalarSgn x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [scalarSgn_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [scalarSgn_of_pos hx, abs_of_pos hx, mul_one]

/-- Filippov set-valued signum on `ℝ`: `{1}` for `x > 0`, `{-1}` for `x < 0`, and `[-1, 1]` at
`x = 0`. -/
noncomputable def setValuedSgn (x : ℝ) : Set ℝ :=
  if 0 < x then {1} else if x < 0 then {-1} else Set.Icc (-1) 1

/-- Definitional unfolding of `ODE.setValuedSgn`. -/
theorem setValuedSgn_def (x : ℝ) :
    setValuedSgn x = if 0 < x then {1} else if x < 0 then {-1} else Set.Icc (-1) 1 := rfl

@[simp]
theorem setValuedSgn_of_pos {x : ℝ} (hx : 0 < x) : setValuedSgn x = {1} := ite_eq_left hx

@[simp]
theorem setValuedSgn_of_neg {x : ℝ} (hx : x < 0) : setValuedSgn x = {-1} := by
  rw [setValuedSgn_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]

@[simp]
theorem setValuedSgn_zero : setValuedSgn 0 = Set.Icc (-1) 1 := by simp [setValuedSgn_def]

/-- Algebraic characterization of membership in `ODE.setValuedSgn`. -/
@[simp, grind =]
theorem mem_setValuedSgn_iff {x η : ℝ} : η ∈ setValuedSgn x ↔ |η| ≤ 1 ∧ x * η = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [setValuedSgn_of_neg hx, mem_singleton_iff, abs_of_neg hx]
    exact ⟨by rintro rfl; exact ⟨by norm_num, by ring⟩, fun ⟨_, hmul⟩ ↦ by nlinarith⟩
  · simp [abs_le]
  · rw [setValuedSgn_of_pos hx, mem_singleton_iff, abs_of_pos hx]
    exact ⟨by rintro rfl; exact ⟨by norm_num, mul_one x⟩, fun ⟨_, hmul⟩ ↦ by nlinarith⟩

/-- `ODE.scalarSgn x` is a canonical selection of `ODE.setValuedSgn x`. -/
theorem scalarSgn_mem_setValuedSgn (x : ℝ) : scalarSgn x ∈ setValuedSgn x :=
  mem_setValuedSgn_iff.mpr ⟨abs_scalarSgn_le_one x, mul_scalarSgn_eq_abs x⟩

/-- Oddness of `ODE.setValuedSgn`: `η ∈ setValuedSgn x` implies `-η ∈ setValuedSgn (-x)`. -/
theorem neg_mem_setValuedSgn_neg {x η : ℝ} (h : η ∈ setValuedSgn x) :
    -η ∈ setValuedSgn (-x) := by
  rw [mem_setValuedSgn_iff] at h ⊢
  exact ⟨by simpa using h.1, by rw [neg_mul_neg, abs_neg]; exact h.2⟩

/-- Every value `ODE.setValuedSgn x` is convex. -/
theorem convex_setValuedSgn (x : ℝ) : Convex ℝ (setValuedSgn x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [setValuedSgn_of_neg hx]; exact convex_singleton (-1)
  · rw [setValuedSgn_zero]; exact convex_Icc (-1) 1
  · rw [setValuedSgn_of_pos hx]; exact convex_singleton 1

/-- Every value `ODE.setValuedSgn x` is compact. -/
theorem isCompact_setValuedSgn (x : ℝ) : IsCompact (setValuedSgn x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [setValuedSgn_of_neg hx]; exact isCompact_singleton
  · rw [setValuedSgn_zero]; exact isCompact_Icc
  · rw [setValuedSgn_of_pos hx]; exact isCompact_singleton

/-- `ODE.setValuedSgn` is a Marchaud map on `ℝ`. -/
theorem isMarchaudMap_setValuedSgn : IsMarchaudMap setValuedSgn := by
  rw [isMarchaudMap_iff]
  refine ⟨fun x ↦ ⟨scalarSgn x, scalarSgn_mem_setValuedSgn x⟩, convex_setValuedSgn, ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff]
    have heq : {p : ℝ × ℝ | p.2 ∈ setValuedSgn p.1} =
        {p : ℝ × ℝ | |p.2| ≤ 1} ∩ {p : ℝ × ℝ | p.1 * p.2 = |p.1|} := by
      ext p; simp
    rw [heq]
    exact (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_fst.mul continuous_snd) (continuous_abs.comp continuous_fst))
  · rw [isLocallyBoundedSetValued_iff]
    exact fun _ ↦ ⟨univ, univ_mem, 1, fun _ _ v hv ↦ by
      simpa [Real.norm_eq_abs] using (mem_setValuedSgn_iff.mp hv).1⟩

end ScalarSignum

section EuclideanSignumBasic

variable {ι : Type*}

/-- Coordinatewise Filippov set-valued signum on `EuclideanSpace ℝ ι`. -/
def euclideanSetValuedSgn (z : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {η | ∀ i, η i ∈ setValuedSgn (z i)}

/-- Definitional unfolding of `ODE.euclideanSetValuedSgn`. -/
theorem euclideanSetValuedSgn_def (z : EuclideanSpace ℝ ι) :
    euclideanSetValuedSgn z = {η | ∀ i, η i ∈ setValuedSgn (z i)} := rfl

/-- Membership characterization for `ODE.euclideanSetValuedSgn`. -/
@[simp, grind =]
theorem mem_euclideanSetValuedSgn_iff {z η : EuclideanSpace ℝ ι} :
    η ∈ euclideanSetValuedSgn z ↔ ∀ i, η i ∈ setValuedSgn (z i) := Iff.rfl

/-- Oddness of `ODE.euclideanSetValuedSgn`. -/
theorem neg_mem_euclideanSetValuedSgn_neg {z η : EuclideanSpace ℝ ι}
    (h : η ∈ euclideanSetValuedSgn z) : -η ∈ euclideanSetValuedSgn (-z) := fun i ↦ by
  simpa using neg_mem_setValuedSgn_neg (h i)

end EuclideanSignumBasic

section EuclideanSignumFinite

variable {ι : Type*} [Fintype ι]

/-- Exact $\ell^1$ pairing identity: if `η ∈ euclideanSetValuedSgn z`, then
`⟪z, η⟫ = ∑ i, |z i|`. -/
theorem inner_of_mem_euclideanSetValuedSgn {z η : EuclideanSpace ℝ ι}
    (h : η ∈ euclideanSetValuedSgn z) : inner ℝ z η = ∑ i : ι, |z i| := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (mem_setValuedSgn_iff.mp (h i)).2
  simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hi

/-- Uniform Euclidean norm bound `‖η‖ ≤ √(Fintype.card ι)` for `η ∈ euclideanSetValuedSgn z`. -/
theorem norm_le_sqrt_card_of_mem_euclideanSetValuedSgn {z η : EuclideanSpace ℝ ι}
    (h : η ∈ euclideanSetValuedSgn z) : ‖η‖ ≤ Real.sqrt (Fintype.card ι) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : ι, ‖η i‖ ^ 2
      ≤ ∑ _i : ι, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi : |η i| ≤ 1 := (mem_setValuedSgn_iff.mp (h i)).1
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (η i)]
    _ = (Fintype.card ι : ℝ) := by simp

/-- Coordinatewise `ODE.euclideanSetValuedSgn` is a Marchaud map on `EuclideanSpace ℝ ι`. -/
theorem isMarchaudMap_euclideanSetValuedSgn :
    IsMarchaudMap (euclideanSetValuedSgn (ι := ι)) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun z ↦ ⟨WithLp.toLp 2 (fun i ↦ scalarSgn (z i)), fun i ↦
    scalarSgn_mem_setValuedSgn (z i)⟩, ?_, ?_, ?_⟩
  · intro z η₁ h₁ η₂ h₂ a b ha hb hab i
    exact convex_setValuedSgn (z i) (h₁ i) (h₂ i) ha hb hab
  · rw [hasClosedGraphSetValued_iff]
    have heq : {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | p.2 ∈ euclideanSetValuedSgn p.1} =
        ⋂ i : ι, (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (p.1 i, p.2 i)) ⁻¹'
          {q : ℝ × ℝ | q.2 ∈ setValuedSgn q.1} := by
      ext p; simp [mem_euclideanSetValuedSgn_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ isMarchaudMap_setValuedSgn.hasClosedGraph.preimage ?_
    exact ((EuclideanSpace.proj i).continuous.comp continuous_fst).prodMk
      ((EuclideanSpace.proj i).continuous.comp continuous_snd)
  · rw [isLocallyBoundedSetValued_iff]
    exact fun _ ↦ ⟨univ, univ_mem, Real.sqrt (Fintype.card ι), fun _ _ η hη ↦
      norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη⟩

end EuclideanSignumFinite

section MarchaudLinearClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precomposing a Marchaud map `H : E → Set E` with a continuous linear endomorphism `C` yields a
Marchaud map. -/
theorem isMarchaudMap_comp_clm {H : E → Set E} (hH : IsMarchaudMap H) (C : E →L[ℝ] E) :
    IsMarchaudMap (fun x ↦ H (C x)) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun x ↦ hH.nonempty (C x), fun x ↦ hH.convex (C x), ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff]
    exact hH.hasClosedGraph.preimage ((C.continuous.comp continuous_fst).prodMk continuous_snd)
  · rw [isLocallyBoundedSetValued_iff]
    intro x
    obtain ⟨U, hU, M, hM⟩ := hH.isLocallyBounded (C x)
    exact ⟨C ⁻¹' U, C.continuous.continuousAt.preimage_mem_nhds hU, M,
      fun y hy v hv ↦ hM (C y) hy v hv⟩

/-- Postcomposing and precomposing a Marchaud map `H : F → Set F` on a proper space `F` with
continuous linear maps `B : F →L[ℝ] E` and `C : E →L[ℝ] F` yields a Marchaud map on `E`. -/
theorem isMarchaudMap_image_comp_clm [ProperSpace F] {H : F → Set F} (hH : IsMarchaudMap H)
    (B : F →L[ℝ] E) (C : E →L[ℝ] F) : IsMarchaudMap (fun x : E ↦ B '' H (C x)) := by
  rw [isMarchaudMap_iff]
  refine ⟨fun x ↦ (hH.nonempty (C x)).image B,
    fun x ↦ (hH.convex (C x)).linear_image B.toLinearMap, ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    rintro p q hp hlim
    have hx : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hv : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have hCx : Tendsto (fun n ↦ C (p n).1) atTop (𝓝 (C q.1)) :=
      C.continuous.continuousAt.tendsto.comp hx
    choose w hw hBw using fun n ↦ hp n
    obtain ⟨U, hU, M, hM⟩ := hH.isLocallyBounded (C q.1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hCx.eventually hU)
    have hball : ∀ k, w (k + N) ∈ closedBall (0 : F) M := fun k ↦ by
      simpa [mem_closedBall, dist_zero_right] using hM _ (hN (k + N) (Nat.le_add_left N k)) _ (hw _)
    obtain ⟨w₀, _, φ, hφ, hw_lim⟩ := (isCompact_closedBall (0 : F) M).tendsto_subseq hball
    have hshift : Tendsto (fun k ↦ φ k + N) atTop atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N) hφ.tendsto_atTop
    have hw₀_mem : w₀ ∈ H (C q.1) :=
      hH.hasClosedGraph.mem_of_tendsto (hCx.comp hshift) hw_lim fun k ↦ hw (φ k + N)
    have hBw_lim : Tendsto (fun k ↦ (p (φ k + N)).2) atTop (𝓝 (B w₀)) := by
      simpa only [Function.comp_def, hBw] using B.continuous.continuousAt.tendsto.comp hw_lim
    exact ⟨w₀, hw₀_mem, tendsto_nhds_unique hBw_lim (hv.comp hshift)⟩
  · rw [isLocallyBoundedSetValued_iff]
    intro x
    obtain ⟨U, hU, M, hM⟩ := hH.isLocallyBounded (C x)
    refine ⟨C ⁻¹' U, C.continuous.continuousAt.preimage_mem_nhds hU, ‖B‖ * max 0 M, ?_⟩
    rintro y hy _ ⟨w, hw, rfl⟩
    exact (B.le_opNorm w).trans
      (mul_le_mul_of_nonneg_left ((hM (C y) hy w hw).trans (le_max_right 0 M)) (norm_nonneg B))

/-- Pushing a Marchaud map `H : E → Set E` on a proper space forward along a continuous linear
endomorphism `B : E →L[ℝ] E` yields a Marchaud map. -/
theorem isMarchaudMap_image_clm [ProperSpace E] {H : E → Set E} (hH : IsMarchaudMap H)
    (B : E →L[ℝ] E) : IsMarchaudMap (fun x : E ↦ B '' H x) :=
  isMarchaudMap_image_comp_clm hH B (ContinuousLinearMap.id ℝ E)

end MarchaudLinearClosure

/-! ## 2. Non-Autonomous Differential Inclusion Solutions -/

section NonautSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-horizon Bochner-integral solution of the non-autonomous differential inclusion
$\dot{\gamma}(t) \in F(t, \gamma(t))$ on `[a, b]`. -/
def IsNonautDiffInclusionSolOn (F : ℝ → E → Set E) (a b : ℝ) (γ : ℝ → E) : Prop :=
  ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
    (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ F t (γ t)

/-- Definitional unfolding of `ODE.IsNonautDiffInclusionSolOn`. -/
theorem isNonautDiffInclusionSolOn_def (F : ℝ → E → Set E) (a b : ℝ) (γ : ℝ → E) :
    IsNonautDiffInclusionSolOn F a b γ =
      (∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ F t (γ t)) := rfl

/-- Characterization of `ODE.IsNonautDiffInclusionSolOn`. -/
@[simp, grind =]
theorem isNonautDiffInclusionSolOn_iff {F : ℝ → E → Set E} {a b : ℝ} {γ : ℝ → E} :
    IsNonautDiffInclusionSolOn F a b γ ↔
      ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ F t (γ t) := Iff.rfl

/-- Global forward solution of the non-autonomous differential inclusion
$\dot{\gamma}(t) \in F(t, \gamma(t))$ on `[t₀, ∞)`. -/
def IsNonautDiffInclusionSolFrom (F : ℝ → E → Set E) (t₀ : ℝ) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Set.Ici t₀) ∧ ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T γ

/-- Definitional unfolding of `ODE.IsNonautDiffInclusionSolFrom`. -/
theorem isNonautDiffInclusionSolFrom_def (F : ℝ → E → Set E) (t₀ : ℝ) (γ : ℝ → E) :
    IsNonautDiffInclusionSolFrom F t₀ γ =
      (ContinuousOn γ (Set.Ici t₀) ∧ ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T γ) := rfl

/-- Characterization of `ODE.IsNonautDiffInclusionSolFrom`. -/
@[simp, grind =]
theorem isNonautDiffInclusionSolFrom_iff {F : ℝ → E → Set E} {t₀ : ℝ} {γ : ℝ → E} :
    IsNonautDiffInclusionSolFrom F t₀ γ ↔
      ContinuousOn γ (Set.Ici t₀) ∧ ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T γ := Iff.rfl

/-- Every finite-horizon non-autonomous differential inclusion solution is absolutely continuous on
`[a, b]`. -/
theorem IsNonautDiffInclusionSolOn.isAbsolutelyContinuousOn {F : ℝ → E → Set E} {a b : ℝ}
    {γ : ℝ → E} (hγ : IsNonautDiffInclusionSolOn F a b γ) :
    IsAbsolutelyContinuousOn γ a b := by
  obtain ⟨v, hv, hrep, _⟩ := hγ
  exact ⟨v, hv, hrep⟩

/-- Every global non-autonomous differential inclusion solution from `t₀` is absolutely continuous
on every compact interval `[t₀, T]` with `t₀ ≤ T`. -/
theorem IsNonautDiffInclusionSolFrom.isAbsolutelyContinuousOn {F : ℝ → E → Set E} {t₀ T : ℝ}
    {γ : ℝ → E} (hγ : IsNonautDiffInclusionSolFrom F t₀ γ) (hT : t₀ ≤ T) :
    IsAbsolutelyContinuousOn γ t₀ T := by
  rcases hT.eq_or_lt with rfl | hlt
  · exact ⟨0, intervalIntegrable_const, fun t ht ↦ by
      have hteq : t = t₀ := le_antisymm ht.2 ht.1; simp [hteq]⟩
  · exact (hγ.2 T hlt).isAbsolutelyContinuousOn

/-- In a complete space, any finite-horizon non-autonomous solution on `[a, b]` (`a ≤ b`) is a.e.
differentiable with `deriv γ t ∈ F t (γ t)`. -/
theorem IsNonautDiffInclusionSolOn.ae_hasDerivAt_mem [CompleteSpace E] {F : ℝ → E → Set E}
    {a b : ℝ} {γ : ℝ → E} (hab : a ≤ b) (hγ : IsNonautDiffInclusionSolOn F a b γ) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ F t (γ t) := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep, hae] with t hdt hmem
  rw [hdt.deriv]; exact ⟨hdt, hmem⟩

/-- In a complete space, any global non-autonomous solution from `t₀` is a.e. differentiable on
`[t₀, T]` (`t₀ ≤ T`) with `deriv γ t ∈ F t (γ t)`. -/
theorem IsNonautDiffInclusionSolFrom.ae_hasDerivAt_mem [CompleteSpace E] {F : ℝ → E → Set E}
    {t₀ T : ℝ} {γ : ℝ → E} (hγ : IsNonautDiffInclusionSolFrom F t₀ γ) (hT : t₀ ≤ T) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ F t (γ t) := by
  rcases hT.eq_or_lt with rfl | hlt
  · simp [Set.Icc_self]
  · exact (hγ.2 T hlt).ae_hasDerivAt_mem hlt.le

/-- Restricting a finite-horizon non-autonomous solution from `[a, b]` to a subinterval `[a', b']`.
-/
theorem IsNonautDiffInclusionSolOn.mono {F : ℝ → E → Set E} {a b a' b' : ℝ} {γ : ℝ → E}
    (hγ : IsNonautDiffInclusionSolOn F a b γ) (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    IsNonautDiffInclusionSolOn F a' b' γ := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  have hab : a ≤ b := (ha.trans hab').trans hb
  have hsub : Set.Icc a' b' ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  have hv' : IntervalIntegrable v volume a' b' :=
    hv.mono_set (by rw [uIcc_of_le hab', uIcc_of_le hab]; exact hsub)
  refine ⟨v, hv', fun t ht ↦ ?_, ae_restrict_of_ae_restrict_of_subset hsub hae⟩
  have h1 : IntervalIntegrable v volume a a' := hv.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right (hab'.trans hb))
  have h2 : IntervalIntegrable v volume a' t := hv.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc ha (ht.2.trans hb))
  rw [hrep t (hsub ht), hrep a' ⟨ha, hab'.trans hb⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Monotonicity of finite-horizon solutions under enlargement of the set-valued right-hand side.
-/
theorem IsNonautDiffInclusionSolOn.mono_field {F₁ F₂ : ℝ → E → Set E} {a b : ℝ} {γ : ℝ → E}
    (hγ : IsNonautDiffInclusionSolOn F₁ a b γ) (hsub : ∀ t ∈ Set.Icc a b, ∀ x, F₁ t x ⊆ F₂ t x) :
    IsNonautDiffInclusionSolOn F₂ a b γ := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  exact hsub t htmem (γ t) ht

/-- Monotonicity of global solutions under enlargement of the set-valued right-hand side. -/
theorem IsNonautDiffInclusionSolFrom.mono_field {F₁ F₂ : ℝ → E → Set E} {t₀ : ℝ} {γ : ℝ → E}
    (hγ : IsNonautDiffInclusionSolFrom F₁ t₀ γ) (hsub : ∀ t ≥ t₀, ∀ x, F₁ t x ⊆ F₂ t x) :
    IsNonautDiffInclusionSolFrom F₂ t₀ γ :=
  ⟨hγ.1, fun T hT ↦ (hγ.2 T hT).mono_field fun t ht x ↦ hsub t ht.1 x⟩

/-- Time-shifting a finite-horizon non-autonomous solution on `[a + s, b + s]` to `[a, b]`. -/
theorem IsNonautDiffInclusionSolOn.shift {F : ℝ → E → Set E} {a b s : ℝ} {γ : ℝ → E}
    (hγ : IsNonautDiffInclusionSolOn F (a + s) (b + s) γ) :
    IsNonautDiffInclusionSolOn (fun t x ↦ F (t + s) x) a b (fun t ↦ γ (t + s)) := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  have hv_shift : IntervalIntegrable (fun u ↦ v (u + s)) volume a b := by
    simpa only [add_sub_cancel_right] using hv.comp_add_right s
  refine ⟨fun u ↦ v (u + s), hv_shift, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    rw [intervalIntegral.integral_comp_add_right v s]
    exact hrep (t + s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    have hcomp := (measurePreserving_add_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae hae
    filter_upwards [hcomp] with t ht htmem
    exact ht ⟨by linarith [htmem.1], by linarith [htmem.2]⟩

/-- Time-shifting a global non-autonomous solution from `t₀` by `s ≥ 0`. -/
theorem IsNonautDiffInclusionSolFrom.shift {F : ℝ → E → Set E} {t₀ s : ℝ} {γ : ℝ → E}
    (hγ : IsNonautDiffInclusionSolFrom F t₀ γ) (hs : 0 ≤ s) :
    IsNonautDiffInclusionSolFrom (fun t x ↦ F (t + s) x) t₀ (fun t ↦ γ (t + s)) :=
  ⟨hγ.1.comp (continuous_id.add continuous_const).continuousOn
      fun _ ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht]),
    fun T hT ↦ ((hγ.2 (T + s) (by linarith)).mono (by linarith) (by linarith) le_rfl).shift⟩

/-- Concatenation of two finite-horizon non-autonomous solutions on `[a, c]` and `[c, b]` matching
at `c`. -/
theorem IsNonautDiffInclusionSolOn.concat {F : ℝ → E → Set E} {a c b : ℝ} {γ₁ γ₂ : ℝ → E}
    (hac : a ≤ c) (hcb : c ≤ b) (h₁ : IsNonautDiffInclusionSolOn F a c γ₁)
    (h₂ : IsNonautDiffInclusionSolOn F c b γ₂) (hmatch : γ₂ c = γ₁ c) :
    IsNonautDiffInclusionSolOn F a b (fun t ↦ if t ≤ c then γ₁ t else γ₂ t) := by
  set γ : ℝ → E := fun t ↦ if t ≤ c then γ₁ t else γ₂ t
  have hγ_le : ∀ t ≤ c, γ t = γ₁ t := fun t ht ↦ ite_eq_left ht
  have hγ_ge : ∀ t ≥ c, γ t = γ₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hmatch]
    · exact ite_eq_right (not_le_of_gt hlt)
  obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁
  obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := h₂
  let v : ℝ → E := fun u ↦ if u ≤ c then v₁ u else v₂ u
  have hv_ac : IntervalIntegrable v volume a c :=
    hv₁.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
      Eventually.of_forall fun u hu ↦ by rw [uIoc_of_le hac] at hu; exact (ite_eq_left hu.2).symm
  have hv_cb : IntervalIntegrable v volume c b :=
    hv₂.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
      Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le hcb] at hu; exact (ite_eq_right (not_le_of_gt hu.1)).symm
  refine ⟨v, hv_ac.trans hv_cb, fun t ht ↦ ?_, ?_⟩
  · rw [hγ_le a hac]
    rcases le_or_gt t c with htc | hct
    · rw [hγ_le t htc, hrep₁ t ⟨ht.1, htc⟩]; congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le ht.1] at hu; exact (ite_eq_left (hu.2.trans htc)).symm
    · rw [hγ_ge t hct.le, hrep₂ t ⟨hct.le, ht.2⟩, hmatch, hrep₁ c ⟨hac, le_rfl⟩, add_assoc]
      congr 1
      have h1 : ∫ u in a..c, v₁ u = ∫ u in a..c, v u :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hac] at hu; exact (ite_eq_left hu.2).symm)
      have h2 : ∫ u in c..t, v₂ u = ∫ u in c..t, v u :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hct.le] at hu; exact (ite_eq_right (not_le_of_gt hu.1)).symm)
      have hv_ct : IntervalIntegrable v volume c t := hv_cb.mono_set (by
        rw [uIcc_of_le hct.le, uIcc_of_le hcb]; exact Set.Icc_subset_Icc_right ht.2)
      rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals hv_ac hv_ct]
  · rw [ae_restrict_iff' measurableSet_Icc] at hae₁ hae₂ ⊢
    filter_upwards [hae₁, hae₂] with t ht₁ ht₂ htmem
    by_cases htc : t ≤ c
    · simpa [v, γ, htc] using ht₁ ⟨htmem.1, htc⟩
    · simpa [v, γ, htc] using ht₂ ⟨(not_le.mp htc).le, htmem.2⟩

/-- Concatenation of two global non-autonomous solutions `γ₁` from `t₀` and `γ₂` from `s ≥ t₀`
matching at `s`. -/
theorem IsNonautDiffInclusionSolFrom.concat {F : ℝ → E → Set E} {t₀ s : ℝ} {γ₁ γ₂ : ℝ → E}
    (hs : t₀ ≤ s) (h₁ : IsNonautDiffInclusionSolFrom F t₀ γ₁)
    (h₂ : IsNonautDiffInclusionSolFrom F s γ₂) (hmatch : γ₂ s = γ₁ s) :
    IsNonautDiffInclusionSolFrom F t₀ (fun t ↦ if t ≤ s then γ₁ t else γ₂ t) := by
  set γ : ℝ → E := fun t ↦ if t ≤ s then γ₁ t else γ₂ t
  have hγ_le : ∀ t ≤ s, γ t = γ₁ t := fun t ht ↦ ite_eq_left ht
  have hγ_ge : ∀ t ≥ s, γ t = γ₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hmatch]
    · exact ite_eq_right (not_le_of_gt hlt)
  have hcont : ContinuousOn γ (Set.Ici t₀) := by
    have hunion : Set.Ici t₀ = Set.Icc t₀ s ∪ Set.Ici s := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t s).imp (fun h ↦ ⟨ht, h⟩) id, fun h ↦ h.elim And.left hs.trans⟩
    rw [hunion]
    exact ContinuousOn.union_of_isClosed ((h₁.1.mono Set.Icc_subset_Ici_self).congr
      fun t ht ↦ hγ_le t ht.2) (h₂.1.congr fun t ht ↦ hγ_ge t ht) isClosed_Icc isClosed_Ici
  refine ⟨hcont, fun T hT ↦ ?_⟩
  rcases le_or_gt T s with hTs | hsT
  · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁.2 T hT
    refine ⟨v₁, hv₁, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_le t (ht.2.trans hTs), hγ_le t₀ hs]; exact hrep₁ t ht
    · filter_upwards [hae₁, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rwa [hγ_le t (htmem.2.trans hTs)]
  · rcases hs.eq_or_lt with rfl | hs_lt
    · obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := h₂.2 T hsT
      refine ⟨v₂, hv₂, fun t ht ↦ ?_, ?_⟩
      · rw [hγ_ge t ht.1, hγ_ge t₀ le_rfl]; exact hrep₂ t ht
      · filter_upwards [hae₂, ae_restrict_mem measurableSet_Icc] with t ht htmem
        rwa [hγ_ge t htmem.1]
    · exact (h₁.2 s hs_lt).concat hs hsT.le (h₂.2 T hsT) hmatch

/-- Autonomous differential inclusion solutions `ODE.IsDiffInclusionSol H γ` coincide with global
non-autonomous solutions of `fun _ x ↦ -H x` starting at `t₀ = 0`. -/
theorem isDiffInclusionSol_iff_isNonautDiffInclusionSolFrom {H : E → Set E} {γ : ℝ → E} :
    IsDiffInclusionSol H γ ↔ IsNonautDiffInclusionSolFrom (fun _ x ↦ -H x) 0 γ := by
  simp only [isDiffInclusionSol_iff, isNonautDiffInclusionSolFrom_iff,
    isNonautDiffInclusionSolOn_iff, Set.mem_neg]

end NonautSolutions

/-! ## 3. Almost-Everywhere AC Calculus, Quadratic Lyapunov Dissipation, and AC Barbalat -/

section ACLyapunov

section BilinearAC

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Bilinear AC chain rule and integral identity.** If `γ₁, γ₂` are Bochner-integral absolutely
continuous curves on `[a, b]` (`a ≤ b`) with densities `v₁, v₂` and `B : E →L[ℝ] F →L[ℝ] ℝ` is a
continuous bilinear form, then `t ↦ B (γ₁ t) (γ₂ t)` is absolutely continuous on `[a, b]` with
`B (γ₁ b) (γ₂ b) - B (γ₁ a) (γ₂ a) = ∫ t in a..b, (B (v₁ t) (γ₂ t) + B (γ₁ t) (v₂ t))`. -/
theorem bilinear_sub_eq_intervalIntegral (B : E →L[ℝ] F →L[ℝ] ℝ) {γ₁ v₁ : ℝ → E} {γ₂ v₂ : ℝ → F}
    {a b : ℝ} (hab : a ≤ b) (hv₁ : IntervalIntegrable v₁ volume a b)
    (hrep₁ : ∀ t ∈ Set.Icc a b, γ₁ t = γ₁ a + ∫ s in a..t, v₁ s)
    (hv₂ : IntervalIntegrable v₂ volume a b)
    (hrep₂ : ∀ t ∈ Set.Icc a b, γ₂ t = γ₂ a + ∫ s in a..t, v₂ s) :
    IsAbsolutelyContinuousOn (fun t ↦ B (γ₁ t) (γ₂ t)) a b ∧
      B (γ₁ b) (γ₂ b) - B (γ₁ a) (γ₂ a) =
        ∫ t in a..b, (B (v₁ t) (γ₂ t) + B (γ₁ t) (v₂ t)) := by
  have h₁ := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hv₁)).mpr hrep₁
  have h₂ := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hv₂)).mpr hrep₂
  have hφ_ac : AbsolutelyContinuousOnInterval (fun t ↦ B (γ₁ t) (γ₂ t)) a b :=
    (h₁.1.prodMk h₂.1).comp_of_contDiffAt (φ := fun q : E × F ↦ B q.1 q.2)
      fun _ _ ↦ B.isBoundedBilinearMap.contDiff.contDiffAt
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt (fun s ↦ B (γ₁ s) (γ₂ s)) (B (v₁ t) (γ₂ t) + B (γ₁ t) (v₂ t)) t := by
    filter_upwards [h₁.2, h₂.2] with t ht₁ ht₂
    exact (B.hasFDerivAt.comp_hasDerivAt t ht₁).clm_apply ht₂
  have hderiv_eq : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)),
      deriv (fun s ↦ B (γ₁ s) (γ₂ s)) t = B (v₁ t) (γ₂ t) + B (γ₁ t) (v₂ t) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with t ht htmem
    exact (ht (Ioc_subset_Icc_self (uIoc_of_le hab ▸ htmem))).deriv
  have hint_deriv : IntervalIntegrable (fun t ↦ B (v₁ t) (γ₂ t) + B (γ₁ t) (v₂ t)) volume a b :=
    hφ_ac.intervalIntegrable_deriv.congr_ae hderiv_eq
  have hrep_all : ∀ t ∈ Set.Icc a b,
      B (γ₁ t) (γ₂ t) = B (γ₁ a) (γ₂ a) + ∫ s in a..t, (B (v₁ s) (γ₂ s) + B (γ₁ s) (v₂ s)) := by
    intro t ht
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
    have hftc := (hφ_ac.mono hsub).integral_deriv_eq_sub
    have hcongr : ∫ s in a..t, deriv (fun u ↦ B (γ₁ u) (γ₂ u)) s =
        ∫ s in a..t, (B (v₁ s) (γ₂ s) + B (γ₁ s) (v₂ s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hsmem
      have h := Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsmem)
      exact (hs ⟨h.1, h.2.trans ht.2⟩).deriv
    linarith
  exact ⟨⟨_, hint_deriv, hrep_all⟩, by linarith [hrep_all b (right_mem_Icc.mpr hab)]⟩

/-- **Symmetric quadratic AC chain rule.** For a continuous symmetric bilinear form
`B : E →L[ℝ] E →L[ℝ] ℝ` and a Bochner-integral AC curve `γ` with velocity `v` on `[a, b]`
(`a ≤ b`), `t ↦ (1 / 2) * B (γ t) (γ t)` is AC on `[a, b]` and
`(1 / 2) * B (γ b) (γ b) - (1 / 2) * B (γ a) (γ a) = ∫ t in a..b, B (γ t) (v t)`. -/
theorem symm_bilinear_sub_eq_intervalIntegral (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB_symm : ∀ x y : E, B x y = B y x) {γ v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) :
    IsAbsolutelyContinuousOn (fun t ↦ (1 / 2 : ℝ) * B (γ t) (γ t)) a b ∧
      (1 / 2 : ℝ) * B (γ b) (γ b) - (1 / 2 : ℝ) * B (γ a) (γ a) =
        ∫ t in a..b, B (γ t) (v t) := by
  obtain ⟨⟨w, hw, hrep_w⟩, hsub_eq⟩ := bilinear_sub_eq_intervalIntegral B hab hv hrep hv hrep
  have hrep_half : ∀ t ∈ Set.Icc a b,
      (1 / 2 : ℝ) * B (γ t) (γ t) =
        (1 / 2 : ℝ) * B (γ a) (γ a) + ∫ s in a..t, (1 / 2 : ℝ) * w s := fun t ht ↦ by
    rw [intervalIntegral.integral_const_mul, ← mul_add, ← hrep_w t ht]
  have hsimp : ∫ t in a..b, (B (v t) (γ t) + B (γ t) (v t)) = 2 * ∫ t in a..b, B (γ t) (v t) := by
    have heq : (fun t ↦ B (v t) (γ t) + B (γ t) (v t)) = fun t ↦ 2 * B (γ t) (v t) := by
      ext t; rw [hB_symm (v t) (γ t), two_mul]
    rw [heq, intervalIntegral.integral_const_mul]
  exact ⟨⟨_, hw.const_mul (1 / 2), hrep_half⟩, by linarith⟩

/-- **Squared-norm AC chain rule** on a real Hilbert space: for a Bochner-integral AC curve `γ`
with velocity `v` on `[a, b]` (`a ≤ b`), `t ↦ (1 / 2) * ‖γ t‖ ^ 2` is AC on `[a, b]` and
`(1 / 2) * ‖γ b‖ ^ 2 - (1 / 2) * ‖γ a‖ ^ 2 = ∫ t in a..b, ⟪γ t, v t⟫`. -/
theorem norm_sq_sub_eq_intervalIntegral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {γ v : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) :
    IsAbsolutelyContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖γ t‖ ^ 2) a b ∧
      (1 / 2 : ℝ) * ‖γ b‖ ^ 2 - (1 / 2 : ℝ) * ‖γ a‖ ^ 2 =
        ∫ t in a..b, inner ℝ (γ t) (v t) := by
  have hinner : ∀ x y : H, (innerSL ℝ x) y = inner ℝ x y := fun _ _ ↦ rfl
  simpa only [hinner, real_inner_self_eq_norm_sq] using
    symm_bilinear_sub_eq_intervalIntegral (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
      (fun x y ↦ real_inner_comm y x) hab hv hrep

end BilinearAC

section LyapunovDecay

/-- **Almost-everywhere nonincrease for AC functions.** If `f : ℝ → ℝ` is absolutely continuous on
`[a, b]` (`a ≤ b`) with `deriv f t ≤ 0` almost everywhere on `[a, b]`, then `f b ≤ f a`. -/
theorem antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsAbsolutelyContinuousOn f a b)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv f t ≤ 0) : f b ≤ f a := by
  obtain ⟨v, hv, hrep⟩ := hf
  have hv_le : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ≤ 0 := by
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep, hderiv] with t hdt hle
    rwa [← hdt.deriv]
  have hint_le : ∫ t in a..b, v t ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b)]
    exact intervalIntegral.integral_mono_ae_restrict hab hv intervalIntegrable_const hv_le
  linarith [hrep b (right_mem_Icc.mpr hab)]

/-- **Finite-interval AC exponential decay.** If `f : ℝ → ℝ` is absolutely continuous on `[t₀, T]`
(`t₀ ≤ T`) with `deriv f s ≤ -ρ * f s` almost everywhere on `[t₀, T]`, then
`f T ≤ f t₀ * Real.exp (-ρ * (T - t₀))`. -/
theorem le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le {f : ℝ → ℝ} {t₀ T ρ : ℝ}
    (ht₀T : t₀ ≤ T) (hf : IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv f s ≤ -ρ * f s) :
    f T ≤ f t₀ * Real.exp (-ρ * (T - t₀)) := by
  obtain ⟨v, hv, hrep⟩ := hf
  have hf_ac := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht₀T
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp hv)).mpr hrep
  let e : ℝ → ℝ := fun s ↦ Real.exp (ρ * (s - t₀))
  have he_ac : AbsolutelyContinuousOnInterval e t₀ T :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := e) fun _ _ ↦
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
  have hΦ_ac : AbsolutelyContinuousOnInterval (fun s ↦ f s * e s) t₀ T := hf_ac.1.mul he_ac
  have hΦ_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv (fun u ↦ f u * e u) s ≤ 0 := by
    filter_upwards [hf_ac.2, hderiv] with s hfs hle
    have hes : HasDerivAt e (ρ * e s) s := by
      have h1 : HasDerivAt (fun u ↦ ρ * (u - t₀)) ρ s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul ρ
      simpa [e, mul_comm] using h1.exp
    have hprod : HasDerivAt (fun u ↦ f u * e u) ((v s + ρ * f s) * e s) s :=
      (hfs.mul hes).congr_deriv (by ring)
    rw [hprod.deriv, ← hfs.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  have hint_le : f T * e T - f t₀ * e t₀ ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := t₀) (b := T)]
    exact intervalIntegral.integral_mono_ae_restrict ht₀T hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hΦ_nonpos
  have he0 : e t₀ = 1 := by simp [e]
  rw [he0, mul_one] at hint_le
  have hmul : f T * e T ≤ f t₀ := by linarith
  have hcancel : (f T * e T) * Real.exp (-ρ * (T - t₀)) = f T := by
    simp only [e, mul_assoc, ← Real.exp_add]
    rw [show ρ * (T - t₀) + -ρ * (T - t₀) = 0 by ring, Real.exp_zero, mul_one]
  linarith [mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg (-ρ * (T - t₀)))]

/-- **Global AC exponential decay.** If `f : ℝ → ℝ` is absolutely continuous on every `[t₀, T]`
(`T > t₀`) with `deriv f s ≤ -ρ * f s` almost everywhere on `[t₀, T]`, then
`f t ≤ f t₀ * Real.exp (-ρ * (t - t₀))` for all `t ≥ t₀`. -/
theorem le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le {f : ℝ → ℝ} {t₀ ρ : ℝ}
    (hf : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)), deriv f s ≤ -ρ * f s) :
    ∀ t ≥ t₀, f t ≤ f t₀ * Real.exp (-ρ * (t - t₀)) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · exact le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht (hf t hlt) (hderiv t hlt)

/-- **Lyapunov $L^2$-dissipation bound.** If `V : ℝ → ℝ` is absolutely continuous on `[t₀, T]`
(`t₀ ≤ T`) with `0 ≤ V T`, `x : ℝ → E` is a.e. strongly measurable on `[t₀, T]`, and
`deriv V t ≤ -c * ‖x t‖ ^ 2` a.e. on `[t₀, T]` with `0 < c`, then
`∫ t in t₀..T, ‖x t‖ ^ 2 ≤ V t₀ / c`. -/
theorem integral_norm_sq_le_of_lyapunov_dissipation {E : Type*} [NormedAddCommGroup E]
    {V : ℝ → ℝ} {x : ℝ → E} {t₀ T c : ℝ} (ht₀T : t₀ ≤ T) (hc : 0 < c)
    (hV : IsAbsolutelyContinuousOn V t₀ T) (hVT : 0 ≤ V T)
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Icc t₀ T)))
    (hdiss : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), deriv V t ≤ -c * ‖x t‖ ^ 2) :
    ∫ t in t₀..T, ‖x t‖ ^ 2 ≤ V t₀ / c := by
  obtain ⟨v, hv, hrep⟩ := hV
  have hv_le : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), v t ≤ -c * ‖x t‖ ^ 2 := by
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T hv hrep, hdiss] with t hdt hle
    rwa [← hdt.deriv]
  have hv_int : IntegrableOn v (Set.Icc t₀ T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp hv
  have hxsq_int : IntervalIntegrable (fun t ↦ ‖x t‖ ^ 2) volume t₀ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
    refine ((hv_int.neg.div_const c).norm).mono' (hx.norm.pow 2) ?_
    filter_upwards [hv_le] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have hle : ‖x t‖ ^ 2 ≤ (-v t) / c := (le_div_iff₀ hc).mpr (by linarith)
    exact hle.trans (le_abs_self _)
  have hint_mono : ∫ t in t₀..T, v t ≤ ∫ t in t₀..T, (-c) * ‖x t‖ ^ 2 :=
    intervalIntegral.integral_mono_ae_restrict ht₀T hv (hxsq_int.const_mul (-c)) hv_le
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hVT_eq := hrep T (right_mem_Icc.mpr ht₀T)
  rw [le_div_iff₀ hc]
  nlinarith

/-- **AC Barbalat's lemma.** If `γ : ℝ → E` is absolutely continuous on every `[t₀, T]` (`T > t₀`)
with a uniform $L^2$ bound `∫ t in t₀..T, ‖γ t‖ ^ 2 ≤ C` and an a.e. uniform velocity bound
`‖v t‖ ≤ M`, then `γ t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {t₀ C M : ℝ}
    (hM : 0 ≤ M)
    (hγ : ∀ T > t₀, ∃ v : ℝ → E, IntervalIntegrable v volume t₀ T ∧
      (∀ t ∈ Set.Icc t₀ T, γ t = γ t₀ + ∫ s in t₀..t, v s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ‖v t‖ ≤ M)
    (hl2 : ∀ T ≥ t₀, ∫ t in t₀..T, ‖γ t‖ ^ 2 ≤ C) :
    Tendsto γ atTop (𝓝 0) := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  have hγ_lip : LipschitzOnWith Mnn γ (Set.Ici t₀) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    obtain ⟨v, hv, hrep, hbdd⟩ := hγ (max s t + 1) (by linarith [mem_Ici.mp hs, le_max_left s t])
    have hlip := IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (M := Mnn) hv hrep hbdd
    exact (lipschitzOnWith_iff_dist_le_mul.mp hlip) s ⟨hs, by linarith [le_max_left s t]⟩
      t ⟨ht, by linarith [le_max_right s t]⟩
  have hsq_int : ∀ a b, t₀ ≤ a → a ≤ b → IntervalIntegrable (fun s ↦ ‖γ s‖ ^ 2) volume a b :=
    fun a b ha hab ↦
      ((hγ_lip.continuousOn.mono fun _ hx ↦ ha.trans (uIcc_of_le hab ▸ hx).1).norm.pow 2
        |>.intervalIntegrable)
  let I : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, ‖γ s‖ ^ 2
  have hI_mono : MonotoneOn I (Set.Ici t₀) := fun a ha b hb hab ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hsq_int t₀ a le_rfl ha) (hsq_int a b ha hab)
    have hnn : 0 ≤ ∫ s in a..b, ‖γ s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    linarith
  have hne : (I '' Set.Ici t₀).Nonempty := ⟨I t₀, t₀, le_rfl, rfl⟩
  have hbdd : BddAbove (I '' Set.Ici t₀) := ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hl2 t ht⟩
  let L : ℝ := sSup (I '' Set.Ici t₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨_, ⟨T, hT, rfl⟩, hTL⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self L (show 0 < (ε / 2) ^ 2 * δ by positivity))
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht₀ : t₀ ≤ t := hT.trans ht
  rw [dist_zero_right]
  by_contra hge
  push Not at hge
  have hlow : ∀ s ∈ Set.Icc t (t + δ), (ε / 2) ^ 2 ≤ ‖γ s‖ ^ 2 := fun s hs ↦ by
    have hdist : ‖γ s - γ t‖ ≤ M * δ := by
      have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) s (ht₀.trans hs.1) t ht₀
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM)
    have hMδ : M * δ < ε / 2 := by
      have hpos : 0 < M + 1 := by positivity
      calc M * δ < (M + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε / 2 := by dsimp only [δ]; field_simp [hpos.ne']
    have hγs : ε / 2 ≤ ‖γ s‖ := by linarith [norm_sub_norm_le (γ t) (γ s), norm_sub_rev (γ t) (γ s)]
    nlinarith
  have hint_ge : (ε / 2) ^ 2 * δ ≤ ∫ s in t..(t + δ), ‖γ s‖ ^ 2 := by
    have hconst : ∫ _s in t..(t + δ), (ε / 2) ^ 2 = (ε / 2) ^ 2 * δ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hsq_int t (t + δ) ht₀ (by linarith)) hlow
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hsq_int t₀ t le_rfl ht₀) (hsq_int t (t + δ) ht₀ (by linarith))
  have hI_le : I (t + δ) ≤ L := le_csSup hbdd ⟨t + δ, mem_Ici.mpr (by linarith), rfl⟩
  have hIT : I T ≤ I t := hI_mono hT ht₀ ht
  dsimp only [I] at hI_le hIT hTL
  linarith

end LyapunovDecay

end ACLyapunov

/-! ## 4. Global Existence for Affine-Plus-Bounded-Marchaud Non-Autonomous Inclusions -/

section AffineMarchaudExistence

/-- Helper: discrete exponential growth bound for `r_{k+1} ≤ (1 + α) r_k + β`. -/
private lemma discrete_affine_gronwall {r : ℕ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hstep : ∀ k, r (k + 1) ≤ (1 + α) * r k + β) (k : ℕ) :
    r k ≤ (r 0 + β / α) * (1 + α) ^ k := by
  have hshift : ∀ m, r m + β / α ≤ (r 0 + β / α) * (1 + α) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul : (1 + α) * (r m + β / α) = (1 + α) * r m + β + β / α := by
        field_simp [hα.ne']; ring
      calc r (m + 1) + β / α
          ≤ (1 + α) * r m + β + β / α := by linarith [hstep m]
        _ = (1 + α) * (r m + β / α) := hmul.symm
        _ ≤ (1 + α) * ((r 0 + β / α) * (1 + α) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (r 0 + β / α) * (1 + α) ^ (m + 1) := by rw [pow_succ]; ring
  linarith [hshift k, div_nonneg hβ hα.le]

/-- Helper: grid cell index `min n ⌊(n + 1) * (s - a) / (b - a)⌋₊` on `[a, b]`. -/
private noncomputable def eulerIdx (a b : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min n ⌊((n : ℝ) + 1) * (s - a) / (b - a)⌋₊

private lemma measurable_eulerIdx (a b : ℝ) (n : ℕ) : Measurable (eulerIdx a b n) :=
  measurable_const.min
    (((measurable_const.mul (measurable_id.sub measurable_const)).div_const (b - a)).nat_floor)

private lemma eulerIdx_le (a b : ℝ) (n : ℕ) (s : ℝ) : eulerIdx a b n s ≤ n := min_le_left _ _

private lemma eulerIdx_eq_of_mem_Ico {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : k ≤ n) {s : ℝ}
    (hs1 : a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ s)
    (hs2 : s < a + ((k + 1 : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1))) :
    eulerIdx a b n s = k := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu1 : (k : ℝ) ≤ u := by
    rw [le_div_iff₀ hba]
    have hcancel : ((n : ℝ) + 1) * ((k : ℝ) * ((b - a) / ((n : ℝ) + 1))) = (k : ℝ) * (b - a) := by
      field_simp [hn1.ne']
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hs1) hn1.le]
  have hu2 : u < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hba]
    have hsub : s - a < ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) := by push_cast at hs2; linarith
    have hcancel : ((n : ℝ) + 1) * (((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1))) =
        ((k : ℝ) + 1) * (b - a) := by field_simp [hn1.ne']
    linarith [mul_lt_mul_of_pos_left hsub hn1]
  have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hu1)).mpr ⟨hu1, hu2⟩
  simp only [eulerIdx, u] at hfl ⊢; rw [hfl, min_eq_right hk]

private lemma dist_eulerGrid_le {a b : ℝ} (hab : a < b) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    dist s (a + (eulerIdx a b n s : ℝ) * ((b - a) / ((n : ℝ) + 1))) ≤ (b - a) / ((n : ℝ) + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := (b - a) / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos hba hn1
  set u : ℝ := ((n : ℝ) + 1) * (s - a) / (b - a)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hn1.le (sub_nonneg.mpr hs.1)) hba.le
  have hu_le : u ≤ (n : ℝ) + 1 := by rw [div_le_iff₀ hba]; nlinarith [hs.2]
  have hidx_le : (eulerIdx a b n s : ℝ) ≤ u :=
    le_trans (by exact_mod_cast min_le_right n ⌊u⌋₊) (Nat.floor_le hu0)
  have hu_sub : u - (eulerIdx a b n s : ℝ) ≤ 1 := by
    unfold eulerIdx
    by_cases hfl : ⌊u⌋₊ ≤ n
    · rw [min_eq_right hfl]; linarith [Nat.lt_floor_add_one u]
    · rw [min_eq_left (le_of_not_ge hfl)]; linarith
  have hs_eq : s - a = u * h := by dsimp only [u, h]; field_simp [hba.ne', hn1.ne']
  rw [Real.dist_eq, show s - (a + (eulerIdx a b n s : ℝ) * h) = (u - eulerIdx a b n s) * h by
    linarith, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hidx_le) hh.le)]
  exact (mul_le_mul_of_nonneg_right hu_sub hh.le).trans (by rw [one_mul])

private lemma eulerGrid_mem_Icc {a b : ℝ} (hab : a < b) {n k : ℕ} (hk : k ≤ n + 1) :
    a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hba (by positivity)
  have hmul : (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ b - a := by
    calc (k : ℝ) * ((b - a) / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
      _ = b - a := by field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le], by linarith⟩

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- Helper: Arzelà–Ascoli subsequence extraction on `[a, b]` via `BoundedContinuousFunction`. -/
private lemma exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz {a b : ℝ} {M : ℝ≥0} {K : Set E}
    (hK : IsCompact K) {γn : ℕ → ℝ → E}
    (hmem : ∀ n, ∀ t ∈ Set.Icc a b, γn n t ∈ K)
    (hlip : ∀ n, LipschitzOnWith M (γn n) (Set.Icc a b)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E), StrictMono φ ∧ LipschitzOnWith M γ (Set.Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
  classical
  let f : ℕ → (Set.Icc a b) →ᵇ E := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ γn n t.1, (hlip n).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have heq : Equicontinuous (fun (p : Set.range f) (t : Set.Icc a b) ↦ p.1 t) := by
    intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((M : ℝ) + 1), by positivity, fun s hst ⟨_, n, rfl⟩ ↦ ?_⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n)) t.1 t.2 s.1 s.2
    have hpos : 0 < (M : ℝ) + 1 := by positivity
    rw [dist_comm] at hst
    exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left hst hpos).trans_eq (by field_simp [hpos.ne'])
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (Set.range f)
      (by rintro _ t ⟨n, rfl⟩; exact hmem n t.1 t.2) heq
  obtain ⟨f_lim, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let γ : ℝ → E := fun t ↦ if ht : t ∈ Set.Icc a b then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have hdist : dist (f (φ k) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN k hk)
    rw [dist_comm] at hdist
    simpa only [γ, dite_eq_left ht, f, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] using hdist
  have hγ_lip : LipschitzOnWith M γ (Set.Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) s hs t ht)
  exact ⟨φ, γ, hφ, hγ_lip, hunif⟩

variable [NormedSpace ℝ E]

/-- Helper: right-increment slope choice at a differentiable point `t < b`. -/
private lemma exists_right_step_of_hasDerivAt {ψ : ℝ → E} {t b c ε : ℝ} {w : E}
    (htb : t < b) (hc : 0 < c) (hε : 0 < ε) (hd : HasDerivAt ψ w t) :
    ∃ h : ℝ, 0 < h ∧ h < b - t ∧ h < c ∧ dist (h⁻¹ • (ψ (t + h) - ψ t)) w < ε := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 (b - t) := Ioo_mem_nhdsGT (sub_pos.mpr htb)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 c := Ioo_mem_nhdsGT hc
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (ψ (t + h) - ψ t)) w < ε :=
    (HasDerivAt.tendsto_slope_zero_right hd).eventually (Metric.ball_mem_nhds w hε)
      |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨h, hh1.1, hh1.2, hh2.2, hh3⟩

/-- Helper: uniform a priori norm bound for explicit Euler–Carathéodory grid iterates. -/
private lemma euler_grid_norm_bound (A : E →L[ℝ] E) {sel : E → E} {R Mg a b : ℝ}
    (hR : 0 ≤ R) (hMg : 0 ≤ Mg) (hab : a < b) (hsel_norm : ∀ x, ‖sel x‖ ≤ R)
    {g : ℝ → E} (hg_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖g t‖ ≤ Mg)
    (x₀ : E) (n : ℕ) :
    let hstep := (b - a) / ((n : ℝ) + 1)
    let tGrid := fun k : ℕ ↦ a + (k : ℝ) * hstep
    let z : ℕ → E := Nat.rec x₀ fun k zk ↦
      zk + hstep • (A zk + sel zk) + ∫ s in (tGrid k)..(tGrid (k + 1)), g s
    ∀ k ≤ n + 1, ‖z k‖ ≤ (‖x₀‖ + (R + Mg) / (‖A‖ + 1)) * Real.exp ((‖A‖ + 1) * (b - a)) := by
  intro hstep tGrid z k hk
  have hh_pos : 0 < hstep := div_pos (sub_pos.mpr hab) (by positivity)
  let L : ℝ := ‖A‖ + 1
  have hL_pos : 0 < L := by positivity
  let B₀ : ℝ := R + Mg
  let r : ℕ → ℝ := fun m ↦ if m ≤ n + 1 then ‖z m‖ else 0
  have hr_step : ∀ m, r (m + 1) ≤ (1 + L * hstep) * r m + B₀ * hstep := fun m ↦ by
    by_cases hm : m + 1 ≤ n + 1
    · have hmn : m ≤ n := Nat.le_of_succ_le_succ hm
      simp only [r, ite_eq_left hm, ite_eq_left (hmn.trans (Nat.le_succ n))]
      have hk1 : tGrid m ≤ tGrid (m + 1) := by dsimp only [tGrid]; push_cast; nlinarith
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (tGrid m) (tGrid (m + 1)) → ‖g s‖ ≤ Mg := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_bdd] with s hs hsmem
        rw [uIoc_of_le hk1] at hsmem
        exact hs ⟨(eulerGrid_mem_Icc hab (hmn.trans (Nat.le_succ n))).1.trans hsmem.1.le,
          hsmem.2.trans (eulerGrid_mem_Icc hab hm).2⟩
      have hcell := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
      rw [show tGrid (m + 1) - tGrid m = hstep by dsimp only [tGrid]; push_cast; ring,
        abs_of_pos hh_pos] at hcell
      have hsm : ‖hstep • (A (z m) + sel (z m))‖ ≤ hstep * (‖A‖ * ‖z m‖ + R) := by
        rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
        exact mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (A.le_opNorm _) (hsel_norm _))) hh_pos.le
      have htri1 := norm_add_le (z m + hstep • (A (z m) + sel (z m)))
        (∫ s in (tGrid m)..(tGrid (m + 1)), g s)
      have htri2 := norm_add_le (z m) (hstep • (A (z m) + sel (z m)))
      change ‖z m + hstep • (A (z m) + sel (z m)) +
        ∫ s in (tGrid m)..(tGrid (m + 1)), g s‖ ≤ _
      dsimp only [L, B₀]; nlinarith [norm_nonneg (z m)]
    · simp only [r, ite_eq_right hm]
      have hnn : 0 ≤ (if m ≤ n + 1 then ‖z m‖ else 0) := by split_ifs <;> positivity
      exact add_nonneg (mul_nonneg (by positivity) hnn)
        (mul_nonneg (add_nonneg hR hMg) hh_pos.le)
  have hgr := discrete_affine_gronwall (mul_pos hL_pos hh_pos)
    (mul_nonneg (add_nonneg hR hMg) hh_pos.le) hr_step k
  have hpow : (1 + L * hstep) ^ k ≤ Real.exp (L * (b - a)) := by
    calc (1 + L * hstep) ^ k
        ≤ (Real.exp (L * hstep)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L * hstep)]) k
      _ = Real.exp ((k : ℝ) * (L * hstep)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (L * (b - a)) := Real.exp_le_exp.mpr <| by
          calc (k : ℝ) * (L * ((b - a) / ((n : ℝ) + 1)))
              ≤ ((n : ℝ) + 1) * (L * ((b - a) / ((n : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
            _ = L * (b - a) := by field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  have hdiv : B₀ * hstep / (L * hstep) = B₀ / L := by field_simp [hL_pos.ne', hh_pos.ne']
  rw [show r k = ‖z k‖ from ite_eq_left hk, show r 0 = ‖x₀‖ by simp [r, z], hdiv] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left hpow
    (add_nonneg (norm_nonneg _) (div_nonneg (add_nonneg hR hMg) hL_pos.le)))

end NormedHelpers

section FiniteDimExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: convex slope averaging shows `v t - A (γ t) - g t ∈ K (γ t)` at a differentiable point
`t ∈ [a, b)` of the uniform Euler–Carathéodory limit `γ`. -/
private lemma residual_mem_marchaud_of_euler_limit
    (A : E →L[ℝ] E) {K : E → Set E} (hK : IsMarchaudMap K)
    {a b M : ℝ} (hab : a < b) (hM0 : 0 ≤ M) {Mnn : ℝ≥0} (hMnn : (Mnn : ℝ) = M)
    {g γ : ℝ → E} {γn z_pw w_pw : ℕ → ℝ → E} {hstep : ℕ → ℝ} {φ : ℕ → ℕ}
    (hg_int : IntervalIntegrable g volume a b)
    (hAγ_int : IntervalIntegrable (fun s ↦ A (γ s)) volume a b)
    (hz_int : ∀ n, IntervalIntegrable (fun s ↦ A (z_pw n s)) volume a b)
    (hw_int : ∀ n, IntervalIntegrable (w_pw n) volume a b)
    (hγn_diff : ∀ n s₁ s₂, s₁ ∈ Set.Icc a b → s₂ ∈ Set.Icc a b → s₁ ≤ s₂ →
      γn n s₂ - γn n s₁ = (∫ s in s₁..s₂, A (z_pw n s)) + (∫ s in s₁..s₂, g s) +
        ∫ s in s₁..s₂, w_pw n s)
    (hw_mem : ∀ n s, w_pw n s ∈ K (z_pw n s))
    (hgrid : ∀ n, ∀ s ∈ Set.Icc a b, dist (z_pw n s) (γn n s) ≤ M * hstep n)
    (hstep_lim : Tendsto (fun k ↦ hstep (φ k)) atTop (𝓝 0))
    (hunif : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b))
    (hγ_lip : LipschitzOnWith Mnn γ (Set.Icc a b))
    {t : ℝ} {vt x₀ : E} (htmem : t ∈ Set.Icc a b) (htb : t ≠ b)
    (hdψ : HasDerivAt (fun u ↦ γ u - x₀ - (∫ s in a..u, A (γ s)) - ∫ s in a..u, g s)
      (vt - A (γ t) - g t) t) :
    vt - A (γ t) - g t ∈ K (γ t) := by
  let ψ : ℝ → E := fun u ↦ γ u - x₀ - (∫ s in a..u, A (γ s)) - ∫ s in a..u, g s
  rw [(hK.isClosed_apply (γ t)).mem_iff_infDist_zero (hK.nonempty (γ t))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hK_uhc⟩ := hK.exists_delta_subset_thickening (γ t) (half_pos hε)
  obtain ⟨h, hh_pos, hhb, hhδ, hh_slope⟩ := exists_right_step_of_hasDerivAt
    (htmem.2.lt_of_ne htb) (show 0 < (δ / 3) / (M + 1) by positivity) (half_pos hε) hdψ
  have hth_mem : t + h ∈ Set.Icc a b := ⟨by linarith [htmem.1], by linarith⟩
  have hsub_th : Set.uIcc t (t + h) ⊆ Set.uIcc a b := by
    rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc htmem.1 hth_mem.2
  have hsub_at : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [uIcc_of_le htmem.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right htmem.2
  have hψ_diff : ψ (t + h) - ψ t =
      (γ (t + h) - γ t) - (∫ s in t..(t + h), A (γ s)) - ∫ s in t..(t + h), g s := by
    have hA_adj := intervalIntegral.integral_add_adjacent_intervals
      (hAγ_int.mono_set hsub_at) (hAγ_int.mono_set hsub_th)
    have hg_adj := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set hsub_at) (hg_int.mono_set hsub_th)
    dsimp only [ψ]; rw [← hA_adj, ← hg_adj]; abel
  have hw_avg_eq : ∀ k, h⁻¹ • (∫ s in t..(t + h), w_pw (φ k) s) =
      h⁻¹ • ((γn (φ k) (t + h) - γn (φ k) t) -
        (∫ s in t..(t + h), A (z_pw (φ k) s)) - ∫ s in t..(t + h), g s) := fun k ↦ by
    congr 1; rw [hγn_diff (φ k) t (t + h) htmem hth_mem (by linarith)]; abel
  have hMh_lim : Tendsto (fun k ↦ M * hstep (φ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstep_lim.const_mul M
  have hAz_lim : Tendsto (fun k ↦ ∫ s in t..(t + h), A (z_pw (φ k) s)) atTop
      (𝓝 (∫ s in t..(t + h), A (γ s))) := by
    rw [Metric.tendsto_atTop]; intro η hη
    set ρ : ℝ := η / ((‖A‖ + 1) * (h + 1) * 2)
    have hρ : 0 < ρ := by positivity
    refine eventually_atTop.mp ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ρ hρ,
      hMh_lim.eventually (gt_mem_nhds hρ)] with k hk_u hk_h
    rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hz_int (φ k)).mono_set hsub_th)
      (hAγ_int.mono_set hsub_th)]
    have hbd : ∀ s ∈ Set.uIoc t (t + h), ‖A (z_pw (φ k) s) - A (γ s)‖ ≤ (‖A‖ + 1) * (2 * ρ) := by
      intro s hs; rw [uIoc_of_le (by linarith : t ≤ t + h)] at hs
      have hsI : s ∈ Set.Icc a b := ⟨htmem.1.trans hs.1.le, hs.2.trans hth_mem.2⟩
      have h1 := hk_u s hsI; rw [dist_comm] at h1
      have hdist : dist (z_pw (φ k) s) (γ s) < 2 * ρ :=
        (dist_triangle _ (γn (φ k) s) _).trans_lt (by linarith [hgrid (φ k) s hsI])
      rw [← map_sub]
      exact (A.le_opNorm _).trans (by rw [← dist_eq_norm]; nlinarith [norm_nonneg A, hdist.le])
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [show |t + h - t| = h by rw [add_sub_cancel_left, abs_of_pos hh_pos]] at hint
    have heq : (‖A‖ + 1) * (2 * ρ) * (h + 1) = η := by
      dsimp only [ρ]; field_simp [show (‖A‖ + 1) ≠ 0 by positivity, show (h + 1) ≠ 0 by positivity]
    exact hint.trans_lt (by nlinarith [show 0 < (‖A‖ + 1) * (2 * ρ) by positivity])
  have hw_lim : Tendsto (fun k ↦ h⁻¹ • (∫ s in t..(t + h), w_pw (φ k) s)) atTop
      (𝓝 (h⁻¹ • (ψ (t + h) - ψ t))) := by
    simp_rw [hw_avg_eq, hψ_diff]
    exact (((((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).sub hAz_lim).sub
      tendsto_const_nhds).const_smul h⁻¹)
  have hmem_clos : h⁻¹ • (ψ (t + h) - ψ t) ∈ closure (Metric.thickening (ε / 2) (K (γ t))) := by
    refine isClosed_closure.mem_of_tendsto hw_lim ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (δ / 3) (by positivity),
      hMh_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))] with k hk_u hk_h
    have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
    have hvol_top : volume (Set.Ioc t (t + h)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hw_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
        w_pw (φ k) s ∈ Metric.thickening (ε / 2) (K (γ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsmem
      have hsI : s ∈ Set.Icc a b := ⟨htmem.1.trans hsmem.1.le, hsmem.2.trans hth_mem.2⟩
      have hst : dist s t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsmem.1.le)]; linarith [hsmem.2]
      have hdist_γ : dist (γ s) (γ t) < δ / 3 := by
        have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) s hsI t htmem
        rw [hMnn] at h1
        have hpos : 0 < M + 1 := by positivity
        have h2 : M * h < δ / 3 :=
          (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans_lt <|
            (mul_lt_mul_of_pos_left hhδ hpos).trans_eq (by field_simp [hpos.ne'])
        exact h1.trans_lt ((mul_le_mul_of_nonneg_left hst hM0).trans_lt h2)
      have hdist_u : dist (γn (φ k) s) (γ s) < δ / 3 := by rw [dist_comm]; exact hk_u s hsI
      have hdist_tot : dist (z_pw (φ k) s) (γ t) < δ := by
        linarith [dist_triangle (z_pw (φ k) s) (γn (φ k) s) (γ t),
          dist_triangle (γn (φ k) s) (γ s) (γ t), hgrid (φ k) s hsI]
      exact hK_uhc _ hdist_tot (hw_mem (φ k) s)
    have havg := ((hK.convex (γ t)).thickening (ε / 2)).set_average_mem_closure
      hvol_ne0 hvol_top hw_thick ((hw_int (φ k)).mono_set hsub_th).1
    have havg_eq : ⨍ s in Set.Ioc t (t + h), w_pw (φ k) s ∂volume =
        h⁻¹ • ∫ s in t..(t + h), w_pw (φ k) s := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    rwa [← havg_eq]
  have hinf1 : Metric.infDist (h⁻¹ • (ψ (t + h) - ψ t)) (K (γ t)) ≤ ε / 2 := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| Metric.mem_cthickening_iff.mp <|
      closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
        hmem_clos
  have hinf2 : Metric.infDist (vt - A (γ t) - g t) (K (γ t)) ≤
      Metric.infDist (h⁻¹ • (ψ (t + h) - ψ t)) (K (γ t)) +
        dist (vt - A (γ t) - g t) (h⁻¹ • (ψ (t + h) - ψ t)) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hinf2
  linarith

/-- **Finite-horizon Filippov existence for affine-plus-bounded-Marchaud inclusions.**
On any finite-dimensional real normed space `E`, given `a < b`, `A : E →L[ℝ] E`, a uniformly bounded
Marchaud map `K : E → Set E`, an essentially bounded `AEStronglyMeasurable` forcing `g` on `[a, b]`,
and an initial state `x₀ : E`, there exists a solution `γ` on `[a, b]` with `γ a = x₀` of
$\dot{\gamma}(t) \in A \gamma(t) + g(t) + K(\gamma(t))$. -/
theorem exists_isNonautDiffInclusionSolOn_affine_marchaud
    (A : E →L[ℝ] E) {K : E → Set E} (hK : IsMarchaudMap K)
    {R : ℝ} (hR : 0 ≤ R) (hK_bdd : ∀ x : E, ∀ w ∈ K x, ‖w‖ ≤ R)
    {a b : ℝ} (hab : a < b) {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖g t‖ ≤ Mg)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧
      IsNonautDiffInclusionSolOn (fun t x ↦ {y | ∃ w ∈ K x, y = A x + g t + w}) a b γ := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  have hg_int : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := Mg) (hs := measure_Icc_lt_top.ne)).mono' hg_meas hg_bdd
  let sel : E → E := fun x ↦ (hK.nonempty x).choose
  have hsel_mem : ∀ x, sel x ∈ K x := fun x ↦ (hK.nonempty x).choose_spec
  have hsel_norm : ∀ x, ‖sel x‖ ≤ R := fun x ↦ hK_bdd x (sel x) (hsel_mem x)
  let hstep (n : ℕ) : ℝ := (b - a) / ((n : ℝ) + 1)
  have hh_pos (n : ℕ) : 0 < hstep n := div_pos hba (by positivity)
  let tGrid (n k : ℕ) : ℝ := a + (k : ℝ) * hstep n
  let z (n : ℕ) : ℕ → E := Nat.rec x₀ fun k zk ↦
    zk + hstep n • (A zk + sel zk) + ∫ s in (tGrid n k)..(tGrid n (k + 1)), g s
  let Cstate : ℝ := (‖x₀‖ + (R + Mg) / (‖A‖ + 1)) * Real.exp ((‖A‖ + 1) * (b - a))
  have hz_bdd : ∀ n k, k ≤ n + 1 → ‖z n k‖ ≤ Cstate := fun n k hk ↦
    euler_grid_norm_bound A hR hMg hab hsel_norm hg_bdd x₀ n k hk
  let M : ℝ := ‖A‖ * Cstate + Mg + R
  have hM0 : 0 ≤ M := by positivity
  let Mnn : ℝ≥0 := ⟨M, hM0⟩
  let z_pw (n : ℕ) (s : ℝ) : E := z n (eulerIdx a b n s)
  let w_pw (n : ℕ) (s : ℝ) : E := sel (z_pw n s)
  let vn (n : ℕ) (s : ℝ) : E := A (z_pw n s) + g s + w_pw n s
  have hAz_int (n : ℕ) : IntervalIntegrable (fun s ↦ A (z_pw n s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := ‖A‖ * Cstate) (hs := measure_Icc_lt_top.ne)).mono'
        (((StronglyMeasurable.of_discrete (f := fun k ↦ A (z n k))).comp_measurable
          (measurable_eulerIdx a b n)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ (A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hz_bdd n _ ((eulerIdx_le a b n s).trans (Nat.le_succ n)))
            (norm_nonneg A)))
  have hw_int (n : ℕ) : IntervalIntegrable (w_pw n) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).mono'
        (((StronglyMeasurable.of_discrete (f := fun k ↦ sel (z n k))).comp_measurable
          (measurable_eulerIdx a b n)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ hsel_norm _)
  have hvn_int (n : ℕ) : IntervalIntegrable (vn n) volume a b :=
    ((hAz_int n).add hg_int).add (hw_int n)
  let γn (n : ℕ) (t : ℝ) : E := x₀ + ∫ s in a..t, vn n s
  have hγn_lip (n : ℕ) : LipschitzOnWith Mnn (γn n) (Set.Icc a b) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hvn_int n) (fun _ _ ↦ by simp [γn]) (by
      filter_upwards [hg_bdd] with s hs
      have h1 : ‖A (z_pw n s)‖ ≤ ‖A‖ * Cstate := (A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hz_bdd n _ ((eulerIdx_le a b n s).trans (Nat.le_succ n)))
          (norm_nonneg A))
      calc ‖vn n s‖ ≤ ‖A (z_pw n s) + g s‖ + ‖w_pw n s‖ := norm_add_le _ _
        _ ≤ ‖A (z_pw n s)‖ + ‖g s‖ + ‖w_pw n s‖ := by linarith [norm_add_le (A (z_pw n s)) (g s)]
        _ ≤ M := by dsimp only [M]; linarith [hsel_norm (z_pw n s)])
  have hγn_grid : ∀ n k, k ≤ n + 1 → γn n (tGrid n k) = z n k := fun n k hk ↦ by
    induction k with
    | zero => simp [γn, tGrid, z]
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hk1 : tGrid n k ≤ tGrid n (k + 1) := by
        dsimp only [tGrid]; push_cast; nlinarith [hh_pos n]
      have ha_k : a ≤ tGrid n k := (eulerGrid_mem_Icc hab (hkn.trans (Nat.le_succ n))).1
      have hsub1 : Set.uIcc a (tGrid n k) ⊆ Set.uIcc a b := by
        rw [uIcc_of_le ha_k, uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc_right (eulerGrid_mem_Icc hab (hkn.trans (Nat.le_succ n))).2
      have hsub2 : Set.uIcc (tGrid n k) (tGrid n (k + 1)) ⊆ Set.uIcc a b := by
        rw [uIcc_of_le hk1, uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc ha_k (eulerGrid_mem_Icc hab hk).2
      have hcongr : ∫ s in (tGrid n k)..(tGrid n (k + 1)), vn n s =
          ∫ s in (tGrid n k)..(tGrid n (k + 1)), ((A (z n k) + sel (z n k)) + g s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ tGrid n (k + 1) by simp [ae_iff, measure_singleton]]
          with s hsne hsmem
        rw [uIoc_of_le hk1] at hsmem
        have hidx := eulerIdx_eq_of_mem_Ico hab n k hkn hsmem.1.le (lt_of_le_of_ne hsmem.2 hsne)
        simp only [vn, z_pw, w_pw, hidx]; abel
      have hcell_eq : ∫ s in (tGrid n k)..(tGrid n (k + 1)), vn n s =
          hstep n • (A (z n k) + sel (z n k)) + ∫ s in (tGrid n k)..(tGrid n (k + 1)), g s := by
        rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const (hg_int.mono_set hsub2),
          intervalIntegral.integral_const,
          show tGrid n (k + 1) - tGrid n k = hstep n by dsimp only [tGrid]; push_cast; ring]
      have ih' := ih (hkn.trans (Nat.le_succ n))
      dsimp only [γn] at ih' ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hvn_int n).mono_set hsub1)
        ((hvn_int n).mono_set hsub2), ← add_assoc, ih', hcell_eq, ← add_assoc]
  have hmem_ball : ∀ n, ∀ t ∈ Set.Icc a b, γn n t ∈ closedBall x₀ (M * (b - a)) := fun n t ht ↦ by
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip n)) t ht a (left_mem_Icc.mpr hab.le)
    rw [show γn n a = x₀ by simp [γn]] at hdist
    refine mem_closedBall.mpr (hdist.trans (mul_le_mul_of_nonneg_left ?_ hM0))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  obtain ⟨φ, γ, hφ_mono, hγ_lip, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitz (isCompact_closedBall x₀ (M * (b - a)))
      hmem_ball hγn_lip
  have hγ_a : γ a = x₀ := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr hab.le))
    (by simpa only [show ∀ k, γn (φ k) a = x₀ from fun _ ↦ by simp [γn]] using tendsto_const_nhds)
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hab.le hγ_lip
  refine ⟨γ, hγ_a, v, hv_int, hrep, ?_⟩
  have hAγ_cont : ContinuousOn (fun s ↦ A (γ s)) (Set.Icc a b) :=
    A.continuous.comp_continuousOn hγ_lip.continuousOn
  have hAγ_int : IntervalIntegrable (fun s ↦ A (γ s)) volume a b := by
    rw [← uIcc_of_le hab.le] at hAγ_cont; exact hAγ_cont.intervalIntegrable
  have hstep_lim : Tendsto (fun k ↦ hstep (φ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    simpa only [hstep, div_eq_mul_inv, mul_zero] using hinv.const_mul (b - a)
  have hγn_diff : ∀ n s₁ s₂, s₁ ∈ Set.Icc a b → s₂ ∈ Set.Icc a b → s₁ ≤ s₂ →
      γn n s₂ - γn n s₁ = (∫ s in s₁..s₂, A (z_pw n s)) + (∫ s in s₁..s₂, g s) +
        ∫ s in s₁..s₂, w_pw n s := fun n s₁ s₂ hs₁ hs₂ h12 ↦ by
    have hsub1 : Set.uIcc a s₁ ⊆ Set.uIcc a b := by
      rw [uIcc_of_le hs₁.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hs₁.2
    have hsub2 : Set.uIcc s₁ s₂ ⊆ Set.uIcc a b := by
      rw [uIcc_of_le h12, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc hs₁.1 hs₂.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hvn_int n).mono_set hsub1) ((hvn_int n).mono_set hsub2)
    have h1 := intervalIntegral.integral_add
      (((hAz_int n).add hg_int).mono_set hsub2) ((hw_int n).mono_set hsub2)
    have h2 := intervalIntegral.integral_add ((hAz_int n).mono_set hsub2) (hg_int.mono_set hsub2)
    dsimp only [γn, vn]; rw [← hadj, add_sub_add_left_eq_sub, add_sub_cancel_left, h1, h2]
  have hgrid : ∀ n, ∀ s ∈ Set.Icc a b, dist (z_pw n s) (γn n s) ≤ M * hstep n := fun n s hs ↦ by
    have hk_le : eulerIdx a b n s ≤ n + 1 := (eulerIdx_le a b n s).trans (Nat.le_succ n)
    rw [show z_pw n s = γn n (tGrid n (eulerIdx a b n s)) from (hγn_grid n _ hk_le).symm, dist_comm]
    exact ((lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip n)) s hs _
      (eulerGrid_mem_Icc hab hk_le)).trans
      (mul_le_mul_of_nonneg_left (dist_eulerGrid_le hab n hs) hM0)
  have hae_neb : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t htb _
    exact htb
  have hae_A : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt (fun u ↦ ∫ s in a..u, A (γ s)) (A (γ t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hAγ_int.ae_hasDerivAt_integral] with t ht htmem
    exact ht (uIcc_of_le hab.le ▸ htmem) a left_mem_uIcc
  have hae_g : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt (fun u ↦ ∫ s in a..u, g s) (g t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hg_int.ae_hasDerivAt_integral] with t ht htmem
    exact ht (uIcc_of_le hab.le ▸ htmem) a left_mem_uIcc
  filter_upwards [hae_v, hae_A, hae_g, ae_restrict_mem measurableSet_Icc, hae_neb] with
    t ⟨hdt, _⟩ hdA hdg htmem htb
  exact ⟨v t - A (γ t) - g t, residual_mem_marchaud_of_euler_limit A hK hab hM0 rfl hg_int hAγ_int
    hAz_int hw_int hγn_diff (fun _ _ ↦ hsel_mem _) hgrid hstep_lim hunif hγ_lip htmem htb
    (((hdt.sub_const x₀).sub hdA).sub hdg), by abel⟩

/-- **Global Filippov existence for affine-plus-bounded-Marchaud non-autonomous inclusions.**
On any finite-dimensional real normed space `E`, given `A : E →L[ℝ] E`, a uniformly bounded
Marchaud map `K : E → Set E`, a locally essentially bounded `AEStronglyMeasurable` forcing `g` on
every `[t₀, T]` (`T > t₀`), and an initial state `x₀ : E`, there exists a global forward solution
`γ : ℝ → E` with `γ t₀ = x₀` of $\dot{\gamma}(t) \in A \gamma(t) + g(t) + K(\gamma(t))$ on
`[t₀, ∞)`. -/
theorem exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (A : E →L[ℝ] E) {K : E → Set E} (hK : IsMarchaudMap K)
    {R : ℝ} (hR : 0 ≤ R) (hK_bdd : ∀ x : E, ∀ w ∈ K x, ‖w‖ ≤ R)
    {t₀ : ℝ} {g : ℝ → E}
    (hg_meas : ∀ T > t₀, AEStronglyMeasurable g (volume.restrict (Set.Icc t₀ T)))
    (hg_bdd : ∀ T > t₀, ∃ Mg ≥ (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ‖g t‖ ≤ Mg)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧
      IsNonautDiffInclusionSolFrom (fun t x ↦ {y | ∃ w ∈ K x, y = A x + g t + w}) t₀ γ := by
  classical
  let F : ℝ → E → Set E := fun t x ↦ {y | ∃ w ∈ K x, y = A x + g t + w}
  have hex_unit : ∀ (k : ℕ) (y : E), ∃ σ : ℝ → E,
      σ (t₀ + k) = y ∧ IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) σ := fun k y ↦ by
    have hT : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    have hsub : Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ⊆ Set.Icc t₀ (t₀ + (k + 1 : ℕ)) :=
      Set.Icc_subset_Icc_left (by linarith)
    obtain ⟨Mg, hMg, hgb⟩ := hg_bdd (t₀ + (k + 1 : ℕ)) hT
    exact exists_isNonautDiffInclusionSolOn_affine_marchaud A hK hR hK_bdd
      (by push_cast; linarith) ((hg_meas _ hT).mono_measure (Measure.restrict_mono hsub le_rfl))
      hMg (ae_restrict_of_ae_restrict_of_subset hsub hgb) y
  let step : ℕ → (E × (ℝ → E)) := Nat.rec (x₀, (hex_unit 0 x₀).choose) fun k p ↦
    let yNext := p.2 (t₀ + (k + 1 : ℕ))
    (yNext, (hex_unit (k + 1) yNext).choose)
  let σ (k : ℕ) : ℝ → E := (step k).2
  have hσ_sol (k : ℕ) : IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) (σ k) := by
    cases k with
    | zero => exact (hex_unit 0 x₀).choose_spec.2
    | succ k => exact (hex_unit (k + 1) _).choose_spec.2
  have hσ_init_zero : σ 0 t₀ = x₀ := by
    change (hex_unit 0 x₀).choose t₀ = x₀
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 x₀).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) (t₀ + (k + 1 : ℕ)) = σ k (t₀ + (k + 1 : ℕ)) :=
    (hex_unit (k + 1) ((step k).2 (t₀ + (k + 1 : ℕ)))).choose_spec.1
  let γ : ℝ → E := fun t ↦ if t ≤ t₀ then x₀ else σ ⌊t - t₀⌋₊ t
  have hγ_t₀ : γ t₀ = x₀ := ite_eq_left le_rfl
  have hγ_nat : ∀ k : ℕ, γ (t₀ + (k + 1 : ℕ)) = σ (k + 1) (t₀ + (k + 1 : ℕ)) := fun k ↦ by
    have hgt : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hγ_on_cell : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) → γ t = σ k t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with
      | zero => simp [γ, hσ_init_zero]
      | succ k => exact hγ_nat k
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hγ_nat k, hσ_match k]
      · have hfl : ⌊t - t₀⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγ_N : ∀ N : ℕ, 0 < N → IsNonautDiffInclusionSolOn F t₀ (t₀ + N) γ := by
    intro N hN
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih =>
      cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := hσ_sol 0
        simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at hv hrep hae ⊢
        refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
        · rw [hγ_on_cell 0 (by simpa using ht), hγ_t₀, ← hσ_init_zero]; exact hrep t ht
        · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
          rwa [hγ_on_cell 0 (by simpa using htmem)]
      | succ N =>
        have hprev := ih (Nat.succ_pos N)
        have hnext : IsNonautDiffInclusionSolOn F (t₀ + (N + 1 : ℕ)) (t₀ + (N + 2 : ℕ)) γ := by
          obtain ⟨v, hv, hrep, hae⟩ := hσ_sol (N + 1)
          refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
          · rw [hγ_on_cell (N + 1) ht,
              hγ_on_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]
            exact hrep t ht
          · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
            rwa [hγ_on_cell (N + 1) htmem]
        simpa only [ite_self] using hprev.concat (by linarith) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith
    exact (hγ_N N hNpos).mono le_rfl hT.le (by linarith)
  have hcont : ContinuousOn γ (Set.Ici t₀) := fun t ht ↦
    ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
      (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
          fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  exact ⟨γ, hγ_t₀, hcont, hsol_all⟩

end FiniteDimExistence

end AffineMarchaudExistence

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative membership witnesses for `ODE.setValuedSgn` on `ℝ`. -/
theorem exists_mem_and_not_mem_setValuedSgn :
    ((1 : ℝ) ∈ setValuedSgn 2 ∧ (0 : ℝ) ∉ setValuedSgn 2) ∧
      ((1 / 2 : ℝ) ∈ setValuedSgn 0 ∧ (2 : ℝ) ∉ setValuedSgn 0) :=
  ⟨⟨by simp, by simp⟩, ⟨by simp; norm_num, by simp⟩⟩

/-- Positive and negative witnesses for `ODE.IsNonautDiffInclusionSolFrom` on `ℝ`: the zero curve
solves $\dot{\gamma}(t) \in \mathrm{sgn}(\gamma(t))$ from `0`, whereas `t ↦ 2 * t` does not. -/
theorem exists_isNonautDiffInclusionSolFrom_and_not :
    (∃ γ : ℝ → ℝ, IsNonautDiffInclusionSolFrom (fun _ x ↦ setValuedSgn x) 0 γ) ∧
      (∃ γ : ℝ → ℝ, ¬ IsNonautDiffInclusionSolFrom (fun _ x ↦ setValuedSgn x) 0 γ) := by
  refine ⟨⟨fun _ ↦ 0, continuousOn_const, fun T _ ↦
    ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp,
      Eventually.of_forall fun _ ↦ by simp⟩⟩, ⟨fun t ↦ 2 * t, fun hsol ↦ ?_⟩⟩
  have hae := hsol.ae_hasDerivAt_mem zero_le_one
  have : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 1)) h0
    simp [Real.volume_Icc] at h1⟩
  obtain ⟨t, _, hmem⟩ := hae.exists
  have hderiv : deriv (fun s : ℝ ↦ 2 * s) t = 2 := by
    have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).deriv
    simpa only [mul_one, id_eq] using h
  rw [hderiv, mem_setValuedSgn_iff] at hmem
  norm_num at hmem

/-- Active nontrivial witness for `ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud` on
`EuclideanSpace ℝ (Fin 2)` with linear damping, coordinatewise Filippov signum feedback, and
smooth oscillatory forcing. -/
theorem exists_isNonautDiffInclusionSolFrom_affine_marchaud_witness :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = WithLp.toLp 2 ![1, -1] ∧
      IsNonautDiffInclusionSolFrom
        (fun t x ↦ {y | ∃ w ∈ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ''
          euclideanSetValuedSgn x,
          y = (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x +
            WithLp.toLp 2 ![Real.sin t, Real.cos t] + w}) 0 γ := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let K : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ A '' euclideanSetValuedSgn x
  have hK : IsMarchaudMap K := isMarchaudMap_image_clm isMarchaudMap_euclideanSetValuedSgn A
  have hK_bdd : ∀ x, ∀ w ∈ K x, ‖w‖ ≤ Real.sqrt 2 := by
    rintro x _ ⟨η, hη, rfl⟩
    simpa [A] using norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.sin t, Real.cos t]
  have hg_cont : Continuous g :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_sin
      · exact Real.continuous_cos
  exact exists_isNonautDiffInclusionSolFrom_affine_marchaud A hK (Real.sqrt_nonneg 2) hK_bdd
    (fun _ _ ↦ hg_cont.aestronglyMeasurable)
    (fun _ _ ↦ ⟨Real.sqrt 2, Real.sqrt_nonneg 2, Eventually.of_forall fun t ↦ by
      refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t]⟩)
    (WithLp.toLp 2 ![1, -1])

end Witnesses

end ODE
