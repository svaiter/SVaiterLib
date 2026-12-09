/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/LimitingSubdiff.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/LimitingSubdiff.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Limiting Subdifferentials and the Subdifferential Kurdyka–Łojasiewicz Property

This module develops the Mordukhovich (limiting) subdifferential
`VariationalAnalysis.limitingSubdiff` of extended-real functionals on real normed spaces, its
calculus rules, and the subdifferential Kurdyka–Łojasiewicz (`KL`) inequality together with the
Bolte–Sabach–Teboulle uniformized KL lemma:

1. **Limiting subdifferential and graph closedness**: `limitingSubdiff`, Fréchet inclusion,
   extended-real finiteness guards, sequential graph closure (`mem_limitingSubdiff_of_tendsto`),
   and norm-closedness (`isClosed_limitingSubdiff`).
2. **Optimality and calculus rules**: unconstrained and local-minimum Fermat rules, exact `C¹`
   smooth perturbation invariance, smooth singleton collapse, binary and finite-product separable
   sum rules, linear-homeomorphism pullback exactness, and characteristic-indicator identification
   with Fréchet and limiting normal cones.
3. **Subdifferential Kurdyka–Łojasiewicz property**: `SatisfiesSubdiffKLOn`,
   `HasLocalSubdiffKLAt`, `IsSubdiffKLFun`, the uniformized KL lemma on compact constant-level sets
   (`exists_uniform_subdiffKL_of_isCompact`), linear-homeomorphism invariance, and `[Nontrivial]`
   positive and negative witnesses.

## Main declarations

- `VariationalAnalysis.limitingSubdiff`,
  `VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff`,
  `VariationalAnalysis.mem_limitingSubdiff_of_tendsto`,
  `VariationalAnalysis.isClosed_limitingSubdiff`.
- `VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin`,
  `VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn`,
  `VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt`,
  `VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt`,
  `VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt`.
- `VariationalAnalysis.mem_frechetSubdiff_add_prod`,
  `VariationalAnalysis.mem_limitingSubdiff_add_prod`,
  `VariationalAnalysis.mem_frechetSubdiff_sum_pi`,
  `VariationalAnalysis.mem_limitingSubdiff_sum_pi`,
  `VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv`,
  `VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv`,
  `VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone`,
  `VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone`.
- `VariationalAnalysis.SatisfiesSubdiffKLOn`, `VariationalAnalysis.HasLocalSubdiffKLAt`,
  `VariationalAnalysis.IsSubdiffKLFun`,
  `VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact`,
  `VariationalAnalysis.hasLocalSubdiffKLAt_comp_continuousLinearEquiv`,
  `VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace VariationalAnalysis

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / (k + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at hbc ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hbc (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 : dist (a k) (b k) < ε / 2 := by
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    refine (hab k).trans_le (le_trans ?_ hK₁.le); gcongr
  have h2 : dist (b k) c < ε / 2 := hK₂ k ((le_max_right _ _).trans hk)
  calc dist (a k) c ≤ dist (a k) (b k) + dist (b k) c := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-! ### Limiting Subdifferential and Graph Closedness -/

section LimitingSubdiffBasic

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Mordukhovich (limiting) subdifferential of `φ : E → EReal` at `x : E`, empty when
`φ x = ⊥` or `φ x = ⊤`, and otherwise consisting of all norm limits `η n → ξ` of Fréchet
subgradients `η n ∈ frechetSubdiff φ (u n)` along `u n → x` with `(φ (u n)).toReal → (φ x).toReal`.
-/
def limitingSubdiff (φ : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
    ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
      (∀ n, η n ∈ frechetSubdiff φ (u n)) ∧
        Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal) ∧
        Tendsto η atTop (𝓝 ξ)}

/-- Definitional unfolding of `VariationalAnalysis.limitingSubdiff`. -/
theorem limitingSubdiff_def (φ : E → EReal) (x : E) :
    limitingSubdiff φ x =
      {ξ | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
        ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
          (∀ n, η n ∈ frechetSubdiff φ (u n)) ∧
            Tendsto u atTop (𝓝 x) ∧
            Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal) ∧
            Tendsto η atTop (𝓝 ξ)} := rfl

/-- Membership characterization for `VariationalAnalysis.limitingSubdiff`. -/
@[simp, grind =]
theorem mem_limitingSubdiff_iff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff φ x ↔
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
        ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
          (∀ n, η n ∈ frechetSubdiff φ (u n)) ∧
            Tendsto u atTop (𝓝 x) ∧
            Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal) ∧
            Tendsto η atTop (𝓝 ξ) := Iff.rfl

/-- Every Fréchet subgradient of `φ` at `x` belongs to `limitingSubdiff φ x`. -/
theorem frechetSubdiff_subset_limitingSubdiff (φ : E → EReal) (x : E) :
    frechetSubdiff φ x ⊆ limitingSubdiff φ x :=
  fun ξ hξ ↦ ⟨hξ.1, hξ.2.1, fun _ ↦ x, fun _ ↦ ξ, fun _ ↦ hξ,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Where `φ x = ⊥`, `limitingSubdiff φ x` is empty. -/
theorem limitingSubdiff_eq_empty_of_eq_bot {φ : E → EReal} {x : E} (hx : φ x = ⊥) :
    limitingSubdiff φ x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx

/-- Where `φ x = ⊤`, `limitingSubdiff φ x` is empty. -/
theorem limitingSubdiff_eq_empty_of_eq_top {φ : E → EReal} {x : E} (hx : φ x = ⊤) :
    limitingSubdiff φ x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx

/-- Any point admitting a limiting subgradient satisfies `φ x ≠ ⊥`. -/
theorem ne_bot_of_mem_limitingSubdiff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff φ x) : φ x ≠ ⊥ := hξ.1

/-- Any point admitting a limiting subgradient satisfies `φ x ≠ ⊤`. -/
theorem ne_top_of_mem_limitingSubdiff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff φ x) : φ x ≠ ⊤ := hξ.2.1

/-- **Sequential graph closure (robustness) of `limitingSubdiff`**: if `φ x` is finite,
`u n → x`, `(φ (u n)).toReal → (φ x).toReal`, `η n ∈ limitingSubdiff φ (u n)`, and `η n → ξ`,
then `ξ ∈ limitingSubdiff φ x`. -/
theorem mem_limitingSubdiff_of_tendsto {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    {u : ℕ → E} {η : ℕ → E →L[ℝ] ℝ}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hmem : ∀ n, η n ∈ limitingSubdiff φ (u n))
    (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal))
    (hη : Tendsto η atTop (𝓝 ξ)) :
    ξ ∈ limitingSubdiff φ x := by
  have hex (k : ℕ) : ∃ y ζ, ζ ∈ frechetSubdiff φ y ∧
      dist y (u k) < (1 : ℝ) / (k + 1) ∧
      dist (φ y).toReal (φ (u k)).toReal < (1 : ℝ) / (k + 1) ∧
      dist ζ (η k) < (1 : ℝ) / (k + 1) := by
    rcases hmem k with ⟨_, _, v, ζ, hvζ, hv, hφv, hζ⟩
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hv (1 / (k + 1)) hk
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hφv (1 / (k + 1)) hk
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hζ (1 / (k + 1)) hk
    let N : ℕ := max N₁ (max N₂ N₃)
    exact ⟨v N, ζ N, hvζ N,
      hN₁ N (le_max_left _ _),
      hN₂ N ((le_max_left _ _).trans (le_max_right _ _)),
      hN₃ N ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose v ζ hmem' hv hφv hζ using hex
  exact ⟨hbot, htop, v, ζ, hmem',
    tendsto_of_dist_lt_one_div hv hu,
    tendsto_of_dist_lt_one_div hφv hval,
    tendsto_of_dist_lt_one_div hζ hη⟩

/-- At every point `x : E`, `limitingSubdiff φ x` is closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_limitingSubdiff (φ : E → EReal) (x : E) : IsClosed (limitingSubdiff φ x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro η ξ hη hlim
  exact mem_limitingSubdiff_of_tendsto (hη 0).1 (hη 0).2.1 hη
    tendsto_const_nhds tendsto_const_nhds hlim

/-! ### Fermat Optimality Rules -/

/-- Unconstrained local Fermat rule for the limiting subdifferential: at any local minimizer `x`
where `φ x` is finite, `0 ∈ limitingSubdiff φ x`. -/
theorem zero_mem_limitingSubdiff_of_isLocalMin {φ : E → EReal} {x : E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hmin : IsLocalMin φ x) :
    (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x :=
  frechetSubdiff_subset_limitingSubdiff φ x
    (zero_mem_frechetSubdiff_of_isLocalMin hbot htop hmin)

/-- Fermat rule on a neighborhood: if `x` minimizes `φ` on `S ∈ 𝓝 x` and `φ x` is finite, then
`0 ∈ limitingSubdiff φ x`. -/
theorem zero_mem_limitingSubdiff_of_isMinOn {φ : E → EReal} {S : Set E} {x : E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hS : S ∈ 𝓝 x) (hmin : IsMinOn φ S x) :
    (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x :=
  zero_mem_limitingSubdiff_of_isLocalMin hbot htop (hmin.isLocalMin hS)

/-! ### Block-Separable Product Rules, Linear Pullback, and Characteristic Indicators -/

/-- Binary separable product rule for `frechetSubdiff`: if `ξ₁ ∈ frechetSubdiff φ₁ x₁` and
`ξ₂ ∈ frechetSubdiff φ₂ x₂`, then `ξ₁ ∘ fst + ξ₂ ∘ snd ∈ frechetSubdiff (φ₁ ⊕ φ₂) (x₁, x₂)`. -/
theorem mem_frechetSubdiff_add_prod {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ₁ : E₁ → EReal} {φ₂ : E₂ → EReal} {x₁ : E₁} {x₂ : E₂}
    {ξ₁ : E₁ →L[ℝ] ℝ} {ξ₂ : E₂ →L[ℝ] ℝ}
    (h₁ : ξ₁ ∈ frechetSubdiff φ₁ x₁) (h₂ : ξ₂ ∈ frechetSubdiff φ₂ x₂) :
    ξ₁.comp (.fst ℝ E₁ E₂) + ξ₂.comp (.snd ℝ E₁ E₂) ∈
      frechetSubdiff (fun p : E₁ × E₂ ↦ φ₁ p.1 + φ₂ p.2) (x₁, x₂) := by
  have hsum_eq : φ₁ x₁ + φ₂ x₂ = (((φ₁ x₁).toReal + (φ₂ x₂).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal h₁.2.1 h₁.1, EReal.coe_toReal h₂.2.1 h₂.1]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hf₁ : ∀ᶠ p : E₁ × E₂ in 𝓝 (x₁, x₂),
      (((φ₁ x₁).toReal + ξ₁ (p.1 - x₁) - (ε / 2) * ‖p.1 - x₁‖ : ℝ) : EReal) ≤ φ₁ p.1 :=
    (continuous_fst.continuousAt (x := (x₁, x₂))).eventually (h₁.2.2 (ε / 2) hε2)
  have hf₂ : ∀ᶠ p : E₁ × E₂ in 𝓝 (x₁, x₂),
      (((φ₂ x₂).toReal + ξ₂ (p.2 - x₂) - (ε / 2) * ‖p.2 - x₂‖ : ℝ) : EReal) ≤ φ₂ p.2 :=
    (continuous_snd.continuousAt (x := (x₁, x₂))).eventually (h₂.2.2 (ε / 2) hε2)
  filter_upwards [hf₁, hf₂] with p hp₁ hp₂
  rw [hsum_eq, EReal.toReal_coe]
  have hle₁ : ‖p.1 - x₁‖ ≤ ‖p - (x₁, x₂)‖ := norm_fst_le (p - (x₁, x₂))
  have hle₂ : ‖p.2 - x₂‖ ≤ ‖p - (x₁, x₂)‖ := norm_snd_le (p - (x₁, x₂))
  have hreal : (φ₁ x₁).toReal + (φ₂ x₂).toReal +
      (ξ₁.comp (.fst ℝ E₁ E₂) + ξ₂.comp (.snd ℝ E₁ E₂)) (p - (x₁, x₂)) - ε * ‖p - (x₁, x₂)‖ ≤
      ((φ₁ x₁).toReal + ξ₁ (p.1 - x₁) - (ε / 2) * ‖p.1 - x₁‖) +
      ((φ₂ x₂).toReal + ξ₂ (p.2 - x₂) - (ε / 2) * ‖p.2 - x₂‖) := by
    change (φ₁ x₁).toReal + (φ₂ x₂).toReal + (ξ₁ (p.1 - x₁) + ξ₂ (p.2 - x₂)) -
        ε * ‖p - (x₁, x₂)‖ ≤ _
    nlinarith
  exact (EReal.coe_le_coe_iff.2 hreal).trans (by rw [EReal.coe_add]; exact add_le_add hp₁ hp₂)

/-- Binary separable product rule for `limitingSubdiff`: if `ξ₁ ∈ limitingSubdiff φ₁ x₁` and
`ξ₂ ∈ limitingSubdiff φ₂ x₂`, then `ξ₁ ∘ fst + ξ₂ ∘ snd ∈ limitingSubdiff (φ₁ ⊕ φ₂) (x₁, x₂)`. -/
theorem mem_limitingSubdiff_add_prod {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ₁ : E₁ → EReal} {φ₂ : E₂ → EReal} {x₁ : E₁} {x₂ : E₂}
    {ξ₁ : E₁ →L[ℝ] ℝ} {ξ₂ : E₂ →L[ℝ] ℝ}
    (h₁ : ξ₁ ∈ limitingSubdiff φ₁ x₁) (h₂ : ξ₂ ∈ limitingSubdiff φ₂ x₂) :
    ξ₁.comp (.fst ℝ E₁ E₂) + ξ₂.comp (.snd ℝ E₁ E₂) ∈
      limitingSubdiff (fun p : E₁ × E₂ ↦ φ₁ p.1 + φ₂ p.2) (x₁, x₂) := by
  rcases h₁ with ⟨hb₁, ht₁, u₁, η₁, hmem₁, hu₁, hval₁, hη₁⟩
  rcases h₂ with ⟨hb₂, ht₂, u₂, η₂, hmem₂, hu₂, hval₂, hη₂⟩
  have hsum_eq : φ₁ x₁ + φ₂ x₂ = (((φ₁ x₁).toReal + (φ₂ x₂).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal ht₁ hb₁, EReal.coe_toReal ht₂ hb₂]
  have hsum_n : ∀ n, (φ₁ (u₁ n) + φ₂ (u₂ n)).toReal = (φ₁ (u₁ n)).toReal + (φ₂ (u₂ n)).toReal := by
    intro n
    conv_lhs =>
      rw [← EReal.coe_toReal (hmem₁ n).2.1 (hmem₁ n).1,
        ← EReal.coe_toReal (hmem₂ n).2.1 (hmem₂ n).1, ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _,
    fun n ↦ (u₁ n, u₂ n),
    fun n ↦ (η₁ n).comp (.fst ℝ E₁ E₂) + (η₂ n).comp (.snd ℝ E₁ E₂),
    fun n ↦ mem_frechetSubdiff_add_prod (hmem₁ n) (hmem₂ n),
    hu₁.prodMk_nhds hu₂, ?_, ?_⟩
  · dsimp only
    rw [hsum_eq, EReal.toReal_coe]
    exact (hval₁.add hval₂).congr fun n ↦ (hsum_n n).symm
  · have hc₁ : Continuous (fun ζ : E₁ →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ ℝ).flip (.fst ℝ E₁ E₂)).continuous
    have hc₂ : Continuous (fun ζ : E₂ →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ ℝ).flip (.snd ℝ E₁ E₂)).continuous
    exact ((hc₁.tendsto ξ₁).comp hη₁).add ((hc₂.tendsto ξ₂).comp hη₂)

/-- Finite `Pi` separable sum rule for `frechetSubdiff`: if `ξ i ∈ frechetSubdiff (φ i) (x i)`
for all `i : ι`, then `∑ i, (ξ i).comp (.proj i) ∈ frechetSubdiff (fun y ↦ ∑ i, φ i (y i)) x`. -/
theorem mem_frechetSubdiff_sum_pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ∀ i, F i → EReal} {x : ∀ i, F i} {ξ : ∀ i, F i →L[ℝ] ℝ}
    (h : ∀ i, ξ i ∈ frechetSubdiff (φ i) (x i)) :
    (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) ∈
      frechetSubdiff (fun y : ∀ i, F i ↦ ∑ i : ι, φ i (y i)) x := by
  have hsum_eq : (∑ i : ι, φ i (x i)) = (((∑ i : ι, (φ i (x i)).toReal : ℝ) : EReal)) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (h i).2.1 (h i).1).symm
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 hne)
    have hε' : 0 < ε / (Fintype.card ι : ℝ) := div_pos hε hcard_pos
    have hfi : ∀ i ∈ (Finset.univ : Finset ι),
        ∀ᶠ y : ∀ j, F j in 𝓝 x,
          (((φ i (x i)).toReal + ξ i (y i - x i) -
            (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖ : ℝ) : EReal) ≤ φ i (y i) := fun i _ ↦
      ((continuous_apply i).continuousAt (x := x)).eventually ((h i).2.2 _ hε')
    filter_upwards [(Filter.eventually_all_finset Finset.univ).2 hfi] with y hy
    rw [hsum_eq, EReal.toReal_coe]
    have hbound : ∑ i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖ ≤ ε * ‖y - x‖ := by
      calc ∑ i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖
          ≤ ∑ _i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y - x‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) i) hε'.le
        _ = (Fintype.card ι : ℝ) * ((ε / (Fintype.card ι : ℝ)) * ‖y - x‖) := by
            simp [nsmul_eq_mul]
        _ = ε * ‖y - x‖ := by field_simp [hcard_pos.ne']
    have hreal : (∑ i : ι, (φ i (x i)).toReal) +
        (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) (y - x) -
        ε * ‖y - x‖ ≤
        ∑ i : ι, ((φ i (x i)).toReal + ξ i (y i - x i) -
          (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖) := by
      rw [sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hproj : ∑ i : ι, ((ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) (y - x) =
          ∑ i : ι, ξ i (y i - x i) := Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hproj]
      linarith
    exact (EReal.coe_le_coe_iff.2 hreal).trans
      (by rw [ereal_coe_finset_sum]; exact Finset.sum_le_sum fun i hi ↦ hy i hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    filter_upwards with y
    rw [hsum_eq, EReal.toReal_coe, hne]
    simp only [Finset.sum_empty, zero_apply, add_zero, zero_sub]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

/-- Finite `Pi` separable sum rule for `limitingSubdiff`: if `ξ i ∈ limitingSubdiff (φ i) (x i)`
for all `i : ι`, then `∑ i, (ξ i).comp (.proj i) ∈ limitingSubdiff (fun y ↦ ∑ i, φ i (y i)) x`. -/
theorem mem_limitingSubdiff_sum_pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ∀ i, F i → EReal} {x : ∀ i, F i} {ξ : ∀ i, F i →L[ℝ] ℝ}
    (h : ∀ i, ξ i ∈ limitingSubdiff (φ i) (x i)) :
    (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) ∈
      limitingSubdiff (fun y : ∀ i, F i ↦ ∑ i : ι, φ i (y i)) x := by
  have hex : ∀ i : ι, ∃ (u : ℕ → F i) (η : ℕ → F i →L[ℝ] ℝ),
      (∀ n, η n ∈ frechetSubdiff (φ i) (u n)) ∧
      Tendsto u atTop (𝓝 (x i)) ∧
      Tendsto (fun n ↦ (φ i (u n)).toReal) atTop (𝓝 (φ i (x i)).toReal) ∧
      Tendsto η atTop (𝓝 (ξ i)) := fun i ↦ (h i).2.2
  choose u η hmem hu hval hη using hex
  have hsum_eq : (∑ i : ι, φ i (x i)) = (((∑ i : ι, (φ i (x i)).toReal : ℝ) : EReal)) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (h i).2.1 (h i).1).symm
  have hsum_n : ∀ n, (∑ i : ι, φ i (u i n)).toReal = ∑ i : ι, (φ i (u i n)).toReal := fun n ↦ by
    have hfn : (∑ i : ι, φ i (u i n)) = (((∑ i : ι, (φ i (u i n)).toReal : ℝ) : EReal)) := by
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hmem i n).2.1 (hmem i n).1).symm
    rw [hfn, EReal.toReal_coe]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _,
    fun n i ↦ u i n,
    fun n ↦ ∑ i : ι, (η i n).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i),
    fun n ↦ mem_frechetSubdiff_sum_pi fun i ↦ hmem i n,
    tendsto_pi_nhds.2 hu, ?_, ?_⟩
  · dsimp only
    rw [hsum_eq, EReal.toReal_coe]
    exact (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hval i).congr fun n ↦ (hsum_n n).symm
  · refine tendsto_finset_sum_nhds Finset.univ fun i _ ↦ ?_
    have hc : Continuous (fun ζ : F i →L[ℝ] ℝ ↦
        ζ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) :=
      ((ContinuousLinearMap.compL ℝ (∀ j, F j) (F i) ℝ).flip
        (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)).continuous
    exact (hc.tendsto (ξ i)).comp (hη i)

private lemma mem_frechetSubdiff_comp_continuousLinearEquiv_of_mem {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A} {ζ : B →L[ℝ] ℝ}
    (hζ : ζ ∈ frechetSubdiff ψ (f a)) :
    ζ.comp (f : A →L[ℝ] B) ∈ frechetSubdiff (ψ ∘ f) a := by
  refine ⟨hζ.1, hζ.2.1, fun ε hε ↦ ?_⟩
  let C : ℝ := ‖(f : A →L[ℝ] B)‖ + 1
  have hC : 0 < C := by positivity
  have hev := (f.continuous.continuousAt (x := a)).eventually (hζ.2.2 (ε / C) (div_pos hε hC))
  filter_upwards [hev] with y hy
  refine le_trans ?_ hy
  dsimp only [Function.comp_apply]
  rw [EReal.coe_le_coe_iff]
  have hlin : (ζ.comp (f : A →L[ℝ] B)) (y - a) = ζ (f y - f a) := by
    change ζ (f (y - a)) = _; rw [map_sub]
  have hnorm : (ε / C) * ‖f y - f a‖ ≤ ε * ‖y - a‖ := by
    have h1 : ‖f y - f a‖ ≤ C * ‖y - a‖ := by
      rw [← map_sub]
      calc ‖f (y - a)‖ ≤ ‖(f : A →L[ℝ] B)‖ * ‖y - a‖ := (f : A →L[ℝ] B).le_opNorm _
        _ ≤ C * ‖y - a‖ := by dsimp [C]; gcongr; linarith
    calc (ε / C) * ‖f y - f a‖ ≤ (ε / C) * (C * ‖y - a‖) :=
          mul_le_mul_of_nonneg_left h1 (div_pos hε hC).le
      _ = ε * ‖y - a‖ := by field_simp [hC.ne']
  rw [hlin]
  linarith

/-- Exact pullback of `frechetSubdiff` under a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem mem_frechetSubdiff_comp_continuousLinearEquiv {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} {ξ : F →L[ℝ] ℝ} :
    ξ.comp (e : E →L[ℝ] F) ∈ frechetSubdiff (φ ∘ e) x ↔ ξ ∈ frechetSubdiff φ (e x) := by
  refine ⟨fun h ↦ ?_, mem_frechetSubdiff_comp_continuousLinearEquiv_of_mem e⟩
  have hback := mem_frechetSubdiff_comp_continuousLinearEquiv_of_mem (ψ := φ ∘ e) e.symm (a := e x)
    (ζ := ξ.comp (e : E →L[ℝ] F)) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  have hlin_eq : (ξ.comp (e : E →L[ℝ] F)).comp (e.symm : F →L[ℝ] E) = ξ := by ext y; simp
  rwa [hcomp_eq, hlin_eq] at hback

private lemma mem_limitingSubdiff_comp_continuousLinearEquiv_of_mem {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A} {ζ : B →L[ℝ] ℝ}
    (hζ : ζ ∈ limitingSubdiff ψ (f a)) :
    ζ.comp (f : A →L[ℝ] B) ∈ limitingSubdiff (ψ ∘ f) a := by
  rcases hζ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hc : Continuous (fun ω : B →L[ℝ] ℝ ↦ ω.comp (f : A →L[ℝ] B)) :=
    ((ContinuousLinearMap.compL ℝ A B ℝ).flip (f : A →L[ℝ] B)).continuous
  have huf : Tendsto (fun n ↦ f.symm (u n)) atTop (𝓝 a) := by
    simpa [Function.comp_def] using (f.symm.continuous.tendsto (f a)).comp hu
  refine ⟨hbot, htop, fun n ↦ f.symm (u n), fun n ↦ (η n).comp (f : A →L[ℝ] B),
    fun n ↦ (mem_frechetSubdiff_comp_continuousLinearEquiv f).2 (by simpa using hmem n),
    huf,
    by simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hval,
    (hc.tendsto ζ).comp hη⟩

/-- Exact pullback of `limitingSubdiff` under a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem mem_limitingSubdiff_comp_continuousLinearEquiv {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} {ξ : F →L[ℝ] ℝ} :
    ξ.comp (e : E →L[ℝ] F) ∈ limitingSubdiff (φ ∘ e) x ↔ ξ ∈ limitingSubdiff φ (e x) := by
  refine ⟨fun h ↦ ?_, mem_limitingSubdiff_comp_continuousLinearEquiv_of_mem e⟩
  have hback := mem_limitingSubdiff_comp_continuousLinearEquiv_of_mem (ψ := φ ∘ e) e.symm (a := e x)
    (ζ := ξ.comp (e : E →L[ℝ] F)) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  have hlin_eq : (ξ.comp (e : E →L[ℝ] F)).comp (e.symm : F →L[ℝ] E) = ξ := by ext y; simp
  rwa [hcomp_eq, hlin_eq] at hback

/-- Exact identification of the Fréchet subdifferential of `charIndicator S` with
`frechetNormalCone S`. -/
theorem mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone {S : Set E} {x : E}
    {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (charIndicator S) x ↔ ξ ∈ frechetNormalCone S x := by
  by_cases hx : x ∈ S
  · rw [mem_frechetSubdiff_iff, mem_frechetNormalCone_iff]
    simp only [charIndicator_of_mem hx, hx, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
      EReal.zero_ne_top, EReal.toReal_zero, zero_add, true_and]
    refine forall₂_congr fun ε _ ↦ ?_
    rw [eventually_nhdsWithin_iff]
    refine Filter.eventually_congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ S
    · simp only [charIndicator_of_mem hy, hy, true_implies]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
    · simp [hy]
  · simp [frechetSubdiff_of_eq_top (charIndicator_of_notMem hx), frechetNormalCone_of_notMem hx]

/-- Exact identification of the limiting subdifferential of `charIndicator S` at `x ∈ S` with
`limitingNormalCone S x`. -/
theorem mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone {S : Set E} {x : E}
    {ξ : E →L[ℝ] ℝ} (hx : x ∈ S) :
    ξ ∈ limitingSubdiff (charIndicator S) x ↔ ξ ∈ limitingNormalCone S x := by
  rw [mem_limitingSubdiff_iff, mem_limitingNormalCone_iff]
  simp only [charIndicator_of_mem hx, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
    EReal.zero_ne_top, EReal.toReal_zero, true_and]
  refine exists₂_congr fun u η ↦ ?_
  constructor
  · rintro ⟨hmem, hu, _, hη⟩
    exact ⟨fun n ↦ (mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone).1 (hmem n), hu, hη⟩
  · rintro ⟨hmem, hu, hη⟩
    refine ⟨fun n ↦ (mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone).2 (hmem n),
      hu, ?_, hη⟩
    exact tendsto_const_nhds.congr fun n ↦ by simp [charIndicator_of_mem (hmem n).1]

/-- For a closed set `S`, `limitingSubdiff (charIndicator S) x` agrees with
`limitingNormalCone S x` at every `x : E` (both being empty outside `S`). -/
theorem mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed {S : Set E} {x : E}
    {ξ : E →L[ℝ] ℝ} (hS : IsClosed S) :
    ξ ∈ limitingSubdiff (charIndicator S) x ↔ ξ ∈ limitingNormalCone S x := by
  by_cases hx : x ∈ S
  · exact mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx
  · refine ⟨fun h ↦ False.elim (h.2.1 (charIndicator_of_notMem hx)), fun h ↦
      False.elim (hx (mem_of_isClosed_of_nonempty_limitingNormalCone hS ⟨ξ, h⟩))⟩

end LimitingSubdiffBasic

/-! ### Smooth Perturbation Rules and Smooth Singleton Collapse -/

section SmoothRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ereal_add_coe_add_neg (a : EReal) (r : ℝ) :
    a + (r : EReal) + ((-r : ℝ) : EReal) = a := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma mem_limitingSubdiff_of_add_coe {φ : E → EReal} {g : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x)
    (h : ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x) :
    ξ - fderiv ℝ g x ∈ limitingSubdiff φ x := by
  rcases h with ⟨hbot_sum, htop_sum, u, η, hmem, hu, hval, hη⟩
  have hbot : φ x ≠ ⊥ := fun hx ↦ hbot_sum (by simp [hx])
  have htop : φ x ≠ ⊤ := fun hx ↦ htop_sum (by simp [hx])
  have hg_cont : ContinuousAt g x := hdiff.self_of_nhds.continuousAt
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hdiff)
  have hu' : Tendsto (fun n ↦ u (n + N)) atTop (𝓝 x) :=
    hu.comp (tendsto_add_atTop_nat N)
  have hη' : Tendsto (fun n ↦ η (n + N)) atTop (𝓝 ξ) :=
    hη.comp (tendsto_add_atTop_nat N)
  have hval' : Tendsto (fun n ↦ (φ (u (n + N)) + (g (u (n + N)) : EReal)).toReal)
      atTop (𝓝 (φ x + (g x : EReal)).toReal) :=
    hval.comp (tendsto_add_atTop_nat N)
  have hmem' : ∀ n, η (n + N) - fderiv ℝ g (u (n + N)) ∈ frechetSubdiff φ (u (n + N)) := fun n ↦
    (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hN (n + N) (Nat.le_add_left N n)).hasFDerivAt).1 (hmem (n + N))
  have htoReal_x : (φ x + (g x : EReal)).toReal = (φ x).toReal + g x := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  have htoReal_n : ∀ n, (φ (u (n + N)) + (g (u (n + N)) : EReal)).toReal =
      (φ (u (n + N))).toReal + g (u (n + N)) := fun n ↦ by
    have hbn := (hmem' n).1
    have htn := (hmem' n).2.1
    conv_lhs => rw [← EReal.coe_toReal htn hbn, ← EReal.coe_add, EReal.toReal_coe]
  have hφ_lim : Tendsto (fun n ↦ (φ (u (n + N))).toReal) atTop (𝓝 (φ x).toReal) := by
    have hsub := hval'.sub (hg_cont.tendsto.comp hu')
    rw [htoReal_x, add_sub_cancel_right] at hsub
    exact hsub.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [htoReal_n n, add_sub_cancel_right]
  refine ⟨hbot, htop, fun n ↦ u (n + N), fun n ↦ η (n + N) - fderiv ℝ g (u (n + N)),
    hmem', hu', hφ_lim, hη'.sub (hcont.tendsto.comp hu')⟩

/-- Exact smooth perturbation invariance of `limitingSubdiff` under local differentiability and
continuity of `fderiv ℝ g` at `x`. -/
theorem mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv {φ : E → EReal} {g : E → ℝ} {x : E}
    {ξ : E →L[ℝ] ℝ} (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x ↔
      ξ - fderiv ℝ g x ∈ limitingSubdiff φ x := by
  refine ⟨mem_limitingSubdiff_of_add_coe hdiff hcont, fun h ↦ ?_⟩
  have hneg_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ -g z) y :=
    hdiff.mono fun y hy ↦ hy.neg
  have hneg_fderiv : fderiv ℝ (fun z ↦ -g z) = fun z ↦ -fderiv ℝ g z := by
    ext z v; exact congrArg (· v) (fderiv_fun_neg (𝕜 := ℝ) (f := g) (x := z))
  have hneg_cont : ContinuousAt (fderiv ℝ (fun z ↦ -g z)) x := by
    rw [hneg_fderiv]; exact hcont.neg
  have hfun : (fun y ↦ (φ y + (g y : EReal)) + ((-g y : ℝ) : EReal)) = φ := by
    ext y; exact ereal_add_coe_add_neg (φ y) (g y)
  have hsub : (ξ - fderiv ℝ g x) - fderiv ℝ (fun z ↦ -g z) x = ξ := by
    rw [hneg_fderiv, sub_neg_eq_add, sub_add_cancel]
  have h' : ξ - fderiv ℝ g x ∈
      limitingSubdiff (fun y ↦ (fun z ↦ φ z + (g z : EReal)) y + ((-g y : ℝ) : EReal)) x := by
    rwa [hfun]
  have hres := mem_limitingSubdiff_of_add_coe hneg_diff hneg_cont h'
  rwa [hsub] at hres

/-- Exact smooth perturbation invariance of `limitingSubdiff` with an explicit Fréchet derivative
`HasFDerivAt g g' x`. -/
theorem mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt {φ : E → EReal} {g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {x : E} {ξ : E →L[ℝ] ℝ}
    (hg : HasFDerivAt g g' x)
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x ↔ ξ - g' ∈ limitingSubdiff φ x := by
  rw [← hg.fderiv]
  exact mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv hdiff hcont

/-- Exact smooth perturbation invariance of `limitingSubdiff` for a `C¹` function `g` at `x`. -/
theorem mem_limitingSubdiff_add_coe_iff_of_contDiffAt {φ : E → EReal} {g : E → ℝ} {x : E}
    {ξ : E →L[ℝ] ℝ} (hg : ContDiffAt ℝ 1 g x) :
    ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x ↔
      ξ - fderiv ℝ g x ∈ limitingSubdiff φ x :=
  mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv
    (hg.eventually (by decide) |>.mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    (hg.continuousAt_fderiv one_ne_zero)

/-- Smooth singleton collapse: if `g : E → ℝ` is `C¹` at `x`, then
`limitingSubdiff (fun y ↦ (g y : EReal)) x = {fderiv ℝ g x}`. -/
theorem limitingSubdiff_coe_eq_singleton_of_contDiffAt {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 1 g x) :
    limitingSubdiff (fun y ↦ (g y : EReal)) x = {fderiv ℝ g x} := by
  ext ξ
  have hfun : (fun y ↦ (g y : EReal)) =
      fun y ↦ charIndicator (Set.univ : Set E) y + (g y : EReal) := by
    ext y; simp
  rw [hfun, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hg,
    mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone (Set.mem_univ x),
    limitingNormalCone_eq_singleton_zero_of_isOpen isOpen_univ (Set.mem_univ x),
    Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]

end SmoothRules

/-! ### Subdifferential Kurdyka–Łojasiewicz Property -/

section SubdiffKL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real functional `φ : E → EReal` satisfies the *subdifferential Kurdyka–Łojasiewicz
inequality* on `U ⊆ E` at critical level `c_star` over `(c_star, c_star + η)` with concave
desingularizing function `ψ` if `TauCeti.IsDesingularizingOn η ψ` holds and every `x ∈ U` with
finite energy `(φ x).toReal ∈ Set.Ioo c_star (c_star + η)` satisfies
`1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖` for every `ξ ∈ limitingSubdiff φ x`. -/
def SatisfiesSubdiffKLOn (φ : E → EReal) (U : Set E) (c_star η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  TauCeti.IsDesingularizingOn η ψ ∧
    ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
      ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖

/-- Definitional unfolding of `VariationalAnalysis.SatisfiesSubdiffKLOn`. -/
theorem satisfiesSubdiffKLOn_def (φ : E → EReal) (U : Set E) (c_star η : ℝ) (ψ : ℝ → ℝ) :
    SatisfiesSubdiffKLOn φ U c_star η ψ =
      (TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
          ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖) := rfl

/-- Simplification equivalence for `VariationalAnalysis.SatisfiesSubdiffKLOn`. -/
@[simp, grind =]
theorem satisfiesSubdiffKLOn_iff {φ : E → EReal} {U : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ} :
    SatisfiesSubdiffKLOn φ U c_star η ψ ↔
      TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo c_star (c_star + η) →
          ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ ((φ x).toReal - c_star) * ‖ξ‖ := Iff.rfl

/-- Subset monotonicity of `SatisfiesSubdiffKLOn`. -/
theorem SatisfiesSubdiffKLOn.mono_set {φ : E → EReal} {U V : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesSubdiffKLOn φ U c_star η ψ) (hVU : V ⊆ U) :
    SatisfiesSubdiffKLOn φ V c_star η ψ :=
  ⟨h.1, fun x hx ↦ h.2 x (hVU hx)⟩

/-- Horizon restriction of `SatisfiesSubdiffKLOn` to `0 < η' ≤ η`. -/
theorem SatisfiesSubdiffKLOn.mono_eta {φ : E → EReal} {U : Set E} {c_star η η' : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesSubdiffKLOn φ U c_star η ψ) (hη' : 0 < η') (hle : η' ≤ η) :
    SatisfiesSubdiffKLOn φ U c_star η' ψ :=
  ⟨h.1.mono hη' hle, fun x hx hbot htop hmem ↦
    h.2 x hx hbot htop ⟨hmem.1, by linarith [hmem.2]⟩⟩

/-- An extended-real functional `φ : E → EReal` satisfies the *local subdifferential
Kurdyka–Łojasiewicz property at `x₀`* if `φ x₀` is finite and there exist a neighborhood
`U ∈ 𝓝 x₀`, a horizon `η > 0`, and a desingularizing function `ψ` such that
`SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ`. -/
def HasLocalSubdiffKLAt (φ : E → EReal) (x₀ : E) : Prop :=
  φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ

/-- Definitional unfolding of `VariationalAnalysis.HasLocalSubdiffKLAt`. -/
theorem hasLocalSubdiffKLAt_def (φ : E → EReal) (x₀ : E) :
    HasLocalSubdiffKLAt φ x₀ =
      (φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ) := rfl

/-- Simplification equivalence for `VariationalAnalysis.HasLocalSubdiffKLAt`. -/
@[simp, grind =]
theorem hasLocalSubdiffKLAt_iff {φ : E → EReal} {x₀ : E} :
    HasLocalSubdiffKLAt φ x₀ ↔
      φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ := Iff.rfl

/-- An extended-real functional `φ : E → EReal` is a *subdifferential Kurdyka–Łojasiewicz
function* if it satisfies `HasLocalSubdiffKLAt φ x` at every point `x` with nonempty
`limitingSubdiff φ x`. -/
def IsSubdiffKLFun (φ : E → EReal) : Prop :=
  ∀ x, (limitingSubdiff φ x).Nonempty → HasLocalSubdiffKLAt φ x

/-- Definitional unfolding of `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_def (φ : E → EReal) :
    IsSubdiffKLFun φ = (∀ x, (limitingSubdiff φ x).Nonempty → HasLocalSubdiffKLAt φ x) := rfl

/-- Simplification equivalence for `VariationalAnalysis.IsSubdiffKLFun`. -/
@[simp, grind =]
theorem isSubdiffKLFun_iff {φ : E → EReal} :
    IsSubdiffKLFun φ ↔ ∀ x, (limitingSubdiff φ x).Nonempty → HasLocalSubdiffKLAt φ x := Iff.rfl

private lemma isDesingularizingOn_const_mul {η c : ℝ} {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsDesingularizingOn η ψ) (hc : 0 < c) :
    TauCeti.IsDesingularizingOn η (fun r ↦ c * ψ r) := by
  refine ⟨hψ.eta_pos, by simp [hψ.map_zero], continuousOn_const.mul hψ.continuousOn,
    hψ.concaveOn.smul hc.le, fun r hr ↦ ?_⟩
  have hd : HasDerivAt (fun t ↦ c * ψ t) (c * deriv ψ r) r :=
    (hψ.differentiableAt hr).hasDerivAt.const_mul c
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos hc (hψ.deriv_pos hr)⟩

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {ψ : ι → ℝ → ℝ} (h : ∀ i ∈ s, ContinuousOn (ψ i) S) :
    ContinuousOn (fun r ↦ ∑ i ∈ s, ψ i r) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun r _ ↦ by simp [Finset.sum_insert ha]

private lemma concaveOn_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (hS : Convex ℝ S) {ψ : ι → ℝ → ℝ} (h : ∀ i ∈ s, ConcaveOn ℝ S (ψ i)) :
    ConcaveOn ℝ S (fun r ↦ ∑ i ∈ s, ψ i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hS
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun r _ ↦ by simp [Finset.sum_insert ha]

private lemma isDesingularizingOn_finset_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} {ψ : ι → ℝ → ℝ} (hη : 0 < η)
    (hψ : ∀ i ∈ s, TauCeti.IsDesingularizingOn η (ψ i)) :
    TauCeti.IsDesingularizingOn η (fun r ↦ ∑ i ∈ s, ψ i r) := by
  refine ⟨hη, Finset.sum_eq_zero fun i hi ↦ (hψ i hi).map_zero,
    continuousOn_finset_sum_real s fun i hi ↦ (hψ i hi).continuousOn,
    concaveOn_finset_sum_real s (convex_Ico 0 η) fun i hi ↦ (hψ i hi).concaveOn, fun r hr ↦ ?_⟩
  have hderiv : HasDerivAt (fun t ↦ ∑ i ∈ s, ψ i t) (∑ i ∈ s, deriv (ψ i) r) r :=
    HasDerivAt.fun_sum fun i hi ↦ ((hψ i hi).differentiableAt hr).hasDerivAt
  exact ⟨hderiv.differentiableAt,
    hderiv.deriv.symm ▸ Finset.sum_pos (fun i hi ↦ (hψ i hi).deriv_pos hr) hs⟩

/-- **Uniformized Kurdyka–Łojasiewicz Lemma** (Bolte–Sabach–Teboulle 2014, Lemma 6): if `Ω` is a
nonempty compact subset of `E` on which `φ` takes the constant finite value `c_star` and
`HasLocalSubdiffKLAt φ x` holds at every `x ∈ Ω`, then there exist `ε > 0`, `η > 0`, and a single
concave desingularizing function `ψ` such that `SatisfiesSubdiffKLOn` holds on the `ε`-tubular
neighborhood `{x | Metric.infDist x Ω < ε}`. -/
theorem exists_uniform_subdiffKL_of_isCompact {φ : E → EReal} {Ω : Set E} {c_star : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, φ x = (c_star : EReal))
    (hkl : ∀ x ∈ Ω, HasLocalSubdiffKLAt φ x) :
    ∃ ε > (0 : ℝ), ∃ η ψ,
      SatisfiesSubdiffKLOn φ {x : E | Metric.infDist x Ω < ε} c_star η ψ := by
  have hex : ∀ x : Ω, ∃ (r η : ℝ) (ψ : ℝ → ℝ),
      0 < r ∧ SatisfiesSubdiffKLOn φ (Metric.ball x.1 r) c_star η ψ := by
    intro x
    obtain ⟨_, _, U, hU, η, ψ, hsat⟩ := hkl x.1 x.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    have htr : (φ x.1).toReal = c_star := by rw [hconst x.1 x.2, EReal.toReal_coe]
    rw [htr] at hsat
    exact ⟨r, η, ψ, hr, hsat.mono_set hball⟩
  choose r η ψ hr_pos hsat using hex
  have hcover : Ω ⊆ ⋃ x : Ω, Metric.ball x.1 (r x / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.1 (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw)
    exact ⟨x, hx⟩
  let ε : ℝ := s.inf' hs_ne fun x ↦ r x / 2
  let η₀ : ℝ := s.inf' hs_ne fun x ↦ η x
  let ψ₀ : ℝ → ℝ := fun t ↦ ∑ x ∈ s, ψ x t
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr_pos x)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ (hsat x).1.eta_pos
  have hdes : TauCeti.IsDesingularizingOn η₀ ψ₀ :=
    isDesingularizingOn_finset_sum hs_ne hη₀_pos fun x hx ↦
      (hsat x).1.mono hη₀_pos (Finset.inf'_le (f := fun z ↦ η z) hx)
  refine ⟨ε, hε_pos, η₀, ψ₀, hdes, fun y hy hbot htop hval ξ hξ ↦ ?_⟩
  obtain ⟨w, hwΩ, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs_cover hwΩ)
  have hyx : y ∈ Metric.ball x.1 (r x) := by
    rw [Metric.mem_ball] at hwx ⊢
    have hε_le : ε ≤ r x / 2 := Finset.inf'_le (f := fun z ↦ r z / 2) hxs
    have htri : dist y x.1 ≤ dist y w + dist w x.1 := dist_triangle y w x.1
    linarith
  have hη_le : η₀ ≤ η x := Finset.inf'_le (f := fun z ↦ η z) hxs
  have hval_x : (φ y).toReal ∈ Set.Ioo c_star (c_star + η x) :=
    ⟨hval.1, by linarith [hval.2]⟩
  have h1 := (hsat x).2 y hyx hbot htop hval_x ξ hξ
  set t : ℝ := (φ y).toReal - c_star
  have ht : t ∈ Set.Ioo 0 η₀ := ⟨sub_pos.2 hval.1, by linarith [hval.2]⟩
  have hderiv_eq : deriv ψ₀ t = ∑ z ∈ s, deriv (ψ z) t :=
    (HasDerivAt.fun_sum fun z hz ↦
      (((hsat z).1.mono hη₀_pos
        (Finset.inf'_le (f := fun u ↦ η u) hz)).differentiableAt ht).hasDerivAt).deriv
  have hderiv_le : deriv (ψ x) t ≤ deriv ψ₀ t := by
    rw [hderiv_eq]
    exact Finset.single_le_sum (fun z hz ↦
      (((hsat z).1.mono hη₀_pos (Finset.inf'_le (f := fun u ↦ η u) hz)).deriv_pos ht).le) hxs
  exact h1.trans (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg ξ))

private lemma hasLocalSubdiffKLAt_comp_continuousLinearEquiv_of {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A}
    (h : HasLocalSubdiffKLAt ψ (f a)) :
    HasLocalSubdiffKLAt (ψ ∘ f) a := by
  rcases h with ⟨hbot, htop, U, hU, η, χ, hdes, hkl⟩
  let C : ℝ := ‖(f.symm : B →L[ℝ] A)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨hbot, htop, f ⁻¹' U, (f.continuous.continuousAt (x := a)).preimage_mem_nhds hU,
    η, fun r ↦ C * χ r, isDesingularizingOn_const_mul hdes hC_pos,
    fun y hy hybot hytop hyval ζ hζ ↦ ?_⟩
  dsimp only [Function.comp_apply] at hybot hytop hyval
  set ξ : B →L[ℝ] ℝ := ζ.comp (f.symm : B →L[ℝ] A)
  have hξ_comp : ξ.comp (f : A →L[ℝ] B) = ζ := by ext v; simp [ξ]
  have hξ_mem : ξ ∈ limitingSubdiff ψ (f y) :=
    (mem_limitingSubdiff_comp_continuousLinearEquiv f).1 (by rwa [hξ_comp])
  have h1 := hkl (f y) hy hybot hytop hyval ξ hξ_mem
  have hnorm : ‖ξ‖ ≤ C * ‖ζ‖ := by
    calc ‖ξ‖ ≤ ‖ζ‖ * ‖(f.symm : B →L[ℝ] A)‖ := ζ.opNorm_comp_le (f.symm : B →L[ℝ] A)
      _ = ‖(f.symm : B →L[ℝ] A)‖ * ‖ζ‖ := mul_comm _ _
      _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg ζ)
  have hr : (ψ (f y)).toReal - (ψ (f a)).toReal ∈ Set.Ioo 0 η :=
    ⟨sub_pos.2 hyval.1, by linarith [hyval.2]⟩
  have hderiv : deriv (fun r ↦ C * χ r) ((ψ (f y)).toReal - (ψ (f a)).toReal) =
      C * deriv χ ((ψ (f y)).toReal - (ψ (f a)).toReal) :=
    ((hdes.differentiableAt hr).hasDerivAt.const_mul C).deriv
  dsimp only [Function.comp_apply]
  rw [hderiv, mul_comm C, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left hnorm (hdes.deriv_pos hr).le)

/-- Linear-homeomorphism invariance of `HasLocalSubdiffKLAt`. -/
theorem hasLocalSubdiffKLAt_comp_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} :
    HasLocalSubdiffKLAt (φ ∘ e) x ↔ HasLocalSubdiffKLAt φ (e x) := by
  refine ⟨fun h ↦ ?_, hasLocalSubdiffKLAt_comp_continuousLinearEquiv_of e⟩
  have hback := hasLocalSubdiffKLAt_comp_continuousLinearEquiv_of (ψ := φ ∘ e) e.symm (a := e x)
    (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  rwa [hcomp_eq] at hback

/-- Linear-homeomorphism invariance of `IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_comp_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) :
    IsSubdiffKLFun (φ ∘ e) ↔ IsSubdiffKLFun φ := by
  constructor
  · intro h y ⟨ξ, hξ⟩
    have hne : (limitingSubdiff (φ ∘ e) (e.symm y)).Nonempty :=
      ⟨ξ.comp (e : E →L[ℝ] F),
        (mem_limitingSubdiff_comp_continuousLinearEquiv e).2 (by simpa using hξ)⟩
    have hloc := h (e.symm y) hne
    simpa using (hasLocalSubdiffKLAt_comp_continuousLinearEquiv e).1 hloc
  · intro h x ⟨ζ, hζ⟩
    have hξ : ζ.comp (e.symm : F →L[ℝ] E) ∈ limitingSubdiff φ (e x) :=
      (mem_limitingSubdiff_comp_continuousLinearEquiv e).1 (by
        have hcomp : (ζ.comp (e.symm : F →L[ℝ] E)).comp (e : E →L[ℝ] F) = ζ := by ext v; simp
        rwa [hcomp])
    exact (hasLocalSubdiffKLAt_comp_continuousLinearEquiv e).2 (h (e x) ⟨_, hξ⟩)

end SubdiffKL

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- `[Nontrivial]` witness for `limitingSubdiff`: the identity functional `x ↦ x` on `ℝ` has
nonzero limiting subgradient `ContinuousLinearMap.id ℝ ℝ` at `0`. -/
theorem exists_nontrivial_limitingSubdiff :
    ∃ (φ : ℝ → EReal) (x : ℝ) (ξ : ℝ →L[ℝ] ℝ),
      ξ ∈ limitingSubdiff φ x ∧ ξ ≠ 0 := by
  refine ⟨fun t ↦ (t : EReal), 0, ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · have heq := limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (g := fun t : ℝ ↦ t) (x := (0 : ℝ)) contDiffAt_id
    rw [heq, Set.mem_singleton_iff, fderiv_fun_id]
  · intro h
    have h1 := congrArg (· (1 : ℝ)) h
    norm_num at h1

/-- `[Nontrivial]` positive witness for `HasLocalSubdiffKLAt` and `IsSubdiffKLFun`: the linear
functional `t ↦ (t : EReal)` on `ℝ` satisfies `IsSubdiffKLFun`. -/
theorem exists_nontrivial_isSubdiffKLFun :
    ∃ φ : ℝ → EReal, IsSubdiffKLFun φ ∧ ∃ x, (limitingSubdiff φ x).Nonempty := by
  refine ⟨fun t ↦ (t : EReal), fun x _ ↦ ?_, 0, ContinuousLinearMap.id ℝ ℝ, ?_⟩
  · refine ⟨EReal.coe_ne_bot x, EReal.coe_ne_top x, Set.univ, Filter.univ_mem,
      1, TauCeti.lojasiewiczProfile 1 0,
      TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos ⟨le_rfl, zero_lt_one⟩,
      fun y _ _ _ hyval ξ hξ ↦ ?_⟩
    have hξeq : ξ = ContinuousLinearMap.id ℝ ℝ := by
      have heq := limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (g := fun t : ℝ ↦ t) (x := y) contDiffAt_id
      rw [heq, Set.mem_singleton_iff, fderiv_fun_id] at hξ
      exact hξ
    rw [hξeq, ContinuousLinearMap.norm_id,
      TauCeti.deriv_lojasiewiczProfile zero_lt_one (sub_pos.2 hyval.1)]
    simp
  · have heq := limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (g := fun t : ℝ ↦ t) (x := (0 : ℝ)) contDiffAt_id
    rw [heq, Set.mem_singleton_iff, fderiv_fun_id]

/-- `[Nontrivial]` negative witness for `HasLocalSubdiffKLAt` and `IsSubdiffKLFun`: a function
with isolated local minima converging to `0` at values `(n + 1)⁻¹ → 0` fails
`HasLocalSubdiffKLAt` at `0` (and hence fails `IsSubdiffKLFun`). -/
theorem exists_nontrivial_not_isSubdiffKLFun :
    ∃ φ : ℝ → EReal,
      (limitingSubdiff φ 0).Nonempty ∧ ¬ HasLocalSubdiffKLAt φ 0 ∧ ¬ IsSubdiffKLFun φ := by
  classical
  let φ : ℝ → EReal := fun x ↦
    if x = 0 then 0
    else if ∃ n : ℕ, x = ((n : ℝ) + 1)⁻¹ then (x : EReal)
    else ⊤
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_nonneg : ∀ y : ℝ, (0 : EReal) ≤ φ y := by
    intro y
    by_cases hy0 : y = 0
    · simp [φ, hy0]
    · by_cases hyn : ∃ n : ℕ, y = ((n : ℝ) + 1)⁻¹
      · rcases hyn with ⟨n, rfl⟩
        have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
        simpa [φ, hy0] using EReal.coe_nonneg.2 hpos
      · simp [φ, hy0, hyn]
  have h0_mem : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ 0 :=
    zero_mem_limitingSubdiff_of_isLocalMin (by simp [hφ0]) (by simp [hφ0])
      (Eventually.of_forall fun y ↦ by rw [hφ0]; exact hφ_nonneg y)
  have hnot_loc : ¬ HasLocalSubdiffKLAt φ 0 := by
    rintro ⟨_, _, U, hU, η, ψ, hdes, hkl⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hr hdes.eta_pos)
    let xn : ℝ := ((n : ℝ) + 1)⁻¹
    have hxn_pos : 0 < xn := by dsimp [xn]; positivity
    have hxn_ne0 : xn ≠ 0 := hxn_pos.ne'
    have hxn_lt : xn < min r η := by simpa [xn, one_div] using hn
    have hφxn : φ xn = (xn : EReal) := by
      have hex : ∃ m : ℕ, xn = ((m : ℝ) + 1)⁻¹ := ⟨n, rfl⟩
      simp [φ, hxn_ne0, hex]
    have hxn_U : xn ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxn_pos]
      exact hxn_lt.trans_le (min_le_left _ _))
    have hxn_min : IsLocalMin φ xn := by
      let δ : ℝ := (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      refine Metric.eventually_nhds_iff.2 ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
      by_cases hyx : y = xn
      · rw [hyx]
      · have hy0 : y ≠ 0 := by
          intro h0
          rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hxn_pos] at hy
          have hle : δ ≤ xn := by
            dsimp [δ, xn]
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        have hyn : ¬ ∃ m : ℕ, y = ((m : ℝ) + 1)⁻¹ := by
          rintro ⟨m, rfl⟩
          have hmn : m ≠ n := fun h ↦ hyx (by simp [xn, h])
          rw [Real.dist_eq] at hy
          have hgap : δ ≤ |((m : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹| := by
            rcases lt_or_gt_of_ne hmn with hlt | hgt
            · have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
              have hdiff : ((n : ℝ) + 1)⁻¹ < ((m : ℝ) + 1)⁻¹ :=
                inv_strictAnti₀ (by positivity) (by linarith)
              rw [abs_of_pos (sub_pos.2 hdiff)]
              have hcalc : ((m : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹ =
                  (((n : ℝ) + 1) - ((m : ℝ) + 1)) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
                field_simp
              rw [hcalc]
              have hnum : (1 : ℝ) ≤ ((n : ℝ) + 1) - ((m : ℝ) + 1) := by linarith
              have hden : ((m : ℝ) + 1) * ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
                nlinarith
              calc δ = 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by simp [δ]
                _ ≤ 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) :=
                    one_div_le_one_div_of_le (by positivity) hden
                _ ≤ (((n : ℝ) + 1) - ((m : ℝ) + 1)) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
                    gcongr
            · have hn1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
              have hdiff : ((m : ℝ) + 1)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
                inv_strictAnti₀ (by positivity) (by linarith)
              rw [abs_of_neg (sub_neg.2 hdiff), neg_sub]
              have hcalc : ((n : ℝ) + 1)⁻¹ - ((m : ℝ) + 1)⁻¹ =
                  (((m : ℝ) + 1) - ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by
                field_simp
              rw [hcalc]
              have hsub_ge : (1 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by linarith
              rw [show δ = 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) by simp [δ],
                div_le_div_iff₀ (by positivity) (by positivity)]
              have hquad : (m : ℝ) + 1 ≤
                  ((m : ℝ) + 1 - ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 2)) := by
                nlinarith
              have hmul := mul_le_mul_of_nonneg_left hquad
                (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
              linarith
          linarith
        have hφy : φ y = ⊤ := by simp [φ, hy0, hyn]
        rw [hφy]
        exact le_top
    have h0_xn : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ xn :=
      zero_mem_limitingSubdiff_of_isLocalMin (by rw [hφxn]; exact EReal.coe_ne_bot _)
        (by rw [hφxn]; exact EReal.coe_ne_top _) hxn_min
    have hval_xn : (φ xn).toReal ∈ Set.Ioo (φ 0).toReal ((φ 0).toReal + η) := by
      rw [hφxn, hφ0, EReal.toReal_coe, EReal.toReal_zero, zero_add]
      exact ⟨hxn_pos, hxn_lt.trans_le (min_le_right _ _)⟩
    have h1 := hkl xn hxn_U (by rw [hφxn]; exact EReal.coe_ne_bot _)
      (by rw [hφxn]; exact EReal.coe_ne_top _) hval_xn 0 h0_xn
    norm_num at h1
  exact ⟨φ, ⟨0, h0_mem⟩, hnot_loc, fun hfun ↦ hnot_loc (hfun 0 ⟨0, h0_mem⟩)⟩

end Witnesses

end VariationalAnalysis
