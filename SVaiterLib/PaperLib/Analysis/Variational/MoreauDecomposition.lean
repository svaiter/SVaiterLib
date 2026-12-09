/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/Variational/MoreauDecomposition.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/Variational/MoreauDecomposition.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Hilbert Proximal Operators, Moreau–Yosida Smoothness, and Moreau Decomposition

Specializing infimal convolution on a real Hilbert space `H` to `z ↦ ‖z‖ ^ 2 / (2 * τ)` (`τ > 0`)
connects `TauCeti.moreauYosida` and `TauCeti.moreauYosidaResolvent` with `TauCeti.subdifferential`
and `TauCeti.fenchelConjugate` for the inner-product pairing `innerₗ H`. On any complete real inner
product space `H`, the parallelogram identity forces minimizing sequences of the quadratically
penalized functional to be norm-Cauchy without local compactness assumptions.

## Main declarations

* `TauCeti.IsProper`: properness predicate `(∀ x, φ x ≠ ⊥) ∧ ∃ x₀, φ x₀ ≠ ⊤` for `φ : E → EReal`.
* `TauCeti.moreauEnvelope` and `TauCeti.proximalMap`: real Moreau–Yosida envelope
  `(moreauYosida φ τ x).toReal` and Hilbert proximal operator `prox_{τ φ} : H → H`.
* `TauCeti.existsUnique_mem_moreauYosidaResolvent`: global existence and uniqueness in
  `moreauYosidaResolvent φ τ x` on a Hilbert space.
* `TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential`,
  `TauCeti.apply_add_add_le_apply_add_of_mem_moreauYosidaResolvent`, and
  `TauCeti.moreauEnvelope_add_div_le_toReal_add_div`: subdifferential resolvent characterization
  and strong quadratic minimality inequalities.
* `TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le`, `TauCeti.norm_proximalMap_sub_sq_le_inner`,
  `TauCeti.lipschitzWith_proximalMap`, `TauCeti.lipschitzWith_id_sub_proximalMap`,
  `TauCeti.proximalMap_eq_self_iff_zero_mem_subdifferential`, and
  `TauCeti.proximalMap_eq_self_iff_isMinOn`: firm nonexpansiveness and fixed-point optimality.
* `TauCeti.moreauEnvelope_sub_sandwich`, `TauCeti.convexOn_moreauEnvelope`,
  `TauCeti.hasGradientAt_moreauEnvelope`, `TauCeti.differentiable_moreauEnvelope`, and
  `TauCeti.lipschitzWith_smul_sub_proximalMap`: quadratic sandwich, convexity, and Fréchet
  differentiability of `moreauEnvelope φ τ` with `τ⁻¹`-Lipschitz gradient.
* `TauCeti.isProper_fenchelConjugate_innerₗ`,
  `TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate`, and
  `TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate`: Moreau's primal–dual decomposition.
* `TauCeti.isProper_half_norm_sq`, `TauCeti.lowerSemicontinuous_half_norm_sq`, and
  `TauCeti.convex_epigraph_half_norm_sq`: properness, lower semicontinuity, and epigraph convexity
  of the quadratic energy `y ↦ ‖y‖ ^ 2 / 2`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace TauCeti

/-! ### Proper extended-real functionals -/

section IsProper

variable {E : Type*}

/-- An extended-real functional `φ : E → EReal` is *proper* if it never takes the value `⊥` and is
finite (not `⊤`) at least at one point of `E`. -/
def IsProper (φ : E → EReal) : Prop := (∀ x, φ x ≠ ⊥) ∧ ∃ x₀, φ x₀ ≠ ⊤

/-- The defining condition for properness of an extended-real functional. -/
theorem isProper_def (φ : E → EReal) : IsProper φ ↔ (∀ x, φ x ≠ ⊥) ∧ ∃ x₀, φ x₀ ≠ ⊤ := (Iff.rfl)

/-- Simp characterization of `IsProper φ` as avoiding `⊥` everywhere and `⊤` somewhere. -/
@[simp, grind =]
theorem isProper_iff {φ : E → EReal} : IsProper φ ↔ (∀ x, φ x ≠ ⊥) ∧ ∃ x₀, φ x₀ ≠ ⊤ := (Iff.rfl)

/-- A proper functional never takes the value `⊥`. -/
theorem IsProper.ne_bot {φ : E → EReal} (hφ : IsProper φ) (x : E) : φ x ≠ ⊥ := hφ.1 x

/-- A proper functional is different from `⊤` at some point. -/
theorem IsProper.exists_ne_top {φ : E → EReal} (hφ : IsProper φ) : ∃ x₀, φ x₀ ≠ ⊤ := hφ.2

/-- A proper functional takes a finite real value at some point. -/
theorem IsProper.exists_eq_coe {φ : E → EReal} (hφ : IsProper φ) : ∃ (x₀ : E) (r : ℝ), φ x₀ = r :=
  let ⟨x₀, hx₀⟩ := hφ.2; ⟨x₀, (φ x₀).toReal, (EReal.coe_toReal hx₀ (hφ.1 x₀)).symm⟩

/-- Every real-valued function on a nonempty type, coerced into `EReal`, is proper. -/
theorem isProper_coe [Nonempty E] (f : E → ℝ) : IsProper (fun x ↦ (f x : EReal)) :=
  ⟨fun x ↦ EReal.coe_ne_bot (f x), let ⟨x₀⟩ := ‹Nonempty E›; ⟨x₀, EReal.coe_ne_top (f x₀)⟩⟩

/-- Extending a real-valued function by `⊤` outside a nonempty set `s` yields a proper
functional. -/
theorem isProper_ite {s : Set E} [DecidablePred (· ∈ s)] (hs : s.Nonempty) (f : E → ℝ) :
    IsProper (fun x ↦ if x ∈ s then (f x : EReal) else ⊤) :=
  let ⟨x₀, hx₀⟩ := hs; ⟨fun x ↦ ite_ne_bot x, x₀, by simp [hx₀]⟩

/-- The constant `⊤` functional is never proper. -/
theorem not_isProper_top : ¬ IsProper (⊤ : E → EReal) := by simp

/-- On a nonempty type, the constant `⊥` functional is not proper. -/
theorem not_isProper_bot [Nonempty E] : ¬ IsProper (⊥ : E → EReal) :=
  let ⟨x₀⟩ := ‹Nonempty E›; fun h ↦ h.1 x₀ rfl

/-- Zero lies in `subdifferential B φ x` for proper `φ` iff `∀ z, φ x ≤ φ z`. -/
theorem zero_mem_subdifferential_iff_forall_le {F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal} (hφ : IsProper φ)
    (x : E) : (0 : F) ∈ subdifferential B φ x ↔ ∀ z, φ x ≤ φ z := by
  rw [mem_subdifferential_iff]
  simp only [map_zero, EReal.coe_zero, add_zero]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hφ.1 x, let ⟨x₀, hx₀⟩ := hφ.2; ne_top_of_le_ne_top hx₀ (h x₀), h⟩⟩

/-- Zero lies in `subdifferential B φ x` for proper `φ` iff `IsMinOn φ univ x` holds. -/
theorem zero_mem_subdifferential_iff_isMinOn {F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal} (hφ : IsProper φ)
    (x : E) : (0 : F) ∈ subdifferential B φ x ↔ IsMinOn φ univ x := by
  rw [zero_mem_subdifferential_iff_forall_le B hφ x, isMinOn_univ_iff]

end IsProper

/-! ### Real Moreau–Yosida envelope and proximal operator -/

section EnvelopeAndProximalDefs

variable {H : Type*} [NormedAddCommGroup H] {φ : H → EReal} {τ : ℝ≥0}

/-- The real-valued *Moreau–Yosida envelope* `e_τ φ (x) = (moreauYosida φ τ x).toReal` of an
extended-real functional `φ : H → EReal` with parameter `τ : ℝ≥0`. -/
def moreauEnvelope (φ : H → EReal) (τ : ℝ≥0) (x : H) : ℝ := (moreauYosida φ τ x).toReal

/-- The defining formula of the real Moreau–Yosida envelope. -/
theorem moreauEnvelope_def (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    moreauEnvelope φ τ x = (moreauYosida φ τ x).toReal := (rfl)

/-- The *proximal operator* `prox_{τ φ} (x)` of `φ : H → EReal` with parameter `τ : ℝ≥0`, choosing
an element of `moreauYosidaResolvent φ τ x` when nonempty and returning `x` otherwise. -/
def proximalMap (φ : H → EReal) (τ : ℝ≥0) (x : H) : H := by
  classical exact if h : (moreauYosidaResolvent φ τ x).Nonempty then h.some else x

/-- The defining `dite` formula of `proximalMap`. -/
theorem proximalMap_def (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    proximalMap φ τ x = @dite H (moreauYosidaResolvent φ τ x).Nonempty (Classical.propDecidable _)
      (fun h ↦ h.some) (fun _ ↦ x) := (rfl)

/-- Whenever `moreauYosidaResolvent φ τ x` is nonempty, `proximalMap φ τ x` belongs to it. -/
theorem proximalMap_mem_of_nonempty {x : H} (h : (moreauYosidaResolvent φ τ x).Nonempty) :
    proximalMap φ τ x ∈ moreauYosidaResolvent φ τ x := by
  rw [proximalMap_def]; simp only [h, ↓reduceDIte]; exact h.some_mem

/-- For any proper functional `φ` and positive step `0 < τ`, `moreauYosida φ τ x` is never `⊤`. -/
theorem moreauYosida_ne_top_of_isProper (hφ : IsProper φ) (hτ : 0 < τ) (x : H) :
    moreauYosida φ τ x ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hφ.2
  refine ne_top_of_le_ne_top ?_ (moreauYosida_le φ τ (edist_ne_top x x₀))
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)

/-- The quadratic energy `y ↦ ‖y‖ ^ 2 / 2` on any normed additive commutative group is proper. -/
theorem isProper_half_norm_sq : IsProper (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) :=
  isProper_coe (fun y : H ↦ ‖y‖ ^ 2 / 2)

/-- The quadratic energy `y ↦ ‖y‖ ^ 2 / 2` is lower semicontinuous. -/
theorem lowerSemicontinuous_half_norm_sq :
    LowerSemicontinuous (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp ((continuous_norm.pow 2).div_const 2)).lowerSemicontinuous

end EnvelopeAndProximalDefs

/-! ### Subdifferential characterization and strong quadratic minimality -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {τ : ℝ≥0}

/-- Explicit real Moreau–Yosida envelope of the quadratic energy `y ↦ ‖y‖ ^ 2 / 2`. -/
@[simp, grind =]
theorem moreauEnvelope_half_norm_sq (τ : ℝ≥0) (x : H) :
    moreauEnvelope (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ x = ‖x‖ ^ 2 / (2 * (1 + (τ : ℝ))) := by
  rw [moreauEnvelope_def, moreauYosida_half_norm_sq, EReal.toReal_coe]

/-- Explicit proximal operator of the quadratic energy `y ↦ ‖y‖ ^ 2 / 2`. -/
@[simp, grind =]
theorem proximalMap_half_norm_sq (τ : ℝ≥0) (x : H) :
    proximalMap (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ x = (1 + (τ : ℝ))⁻¹ • x := by
  have hne : (moreauYosidaResolvent (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ x).Nonempty := by
    rw [moreauYosidaResolvent_half_norm_sq]; exact singleton_nonempty _
  have hmem := proximalMap_mem_of_nonempty hne
  rwa [moreauYosidaResolvent_half_norm_sq, mem_singleton_iff] at hmem

private lemma norm_sub_midpoint_sq (x y₁ y₂ : H) :
    ‖x - ((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂)‖ ^ 2 =
      ‖x - y₁‖ ^ 2 / 2 + ‖x - y₂‖ ^ 2 / 2 - ‖y₁ - y₂‖ ^ 2 / 4 := by
  have hmid : x - ((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂) = (2⁻¹ : ℝ) • ((x - y₁) + (x - y₂)) := by
    rw [smul_add, smul_sub, smul_sub]
    conv_lhs => rw [show x = (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • x by rw [← add_smul]; norm_num]
    abel
  rw [hmid, show y₁ - y₂ = (x - y₂) - (x - y₁) by abel, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real (x - y₁) (x - y₂),
    norm_sub_sq_real (x - y₂) (x - y₁), real_inner_comm (x - y₂) (x - y₁)]
  ring

private lemma norm_sub_smul_sub_sq (x p z : H) (t : ℝ) :
    ‖x - ((1 - t) • p + t • z)‖ ^ 2 =
      ‖x - p‖ ^ 2 - 2 * t * ⟪z - p, x - p⟫ + t ^ 2 * ‖z - p‖ ^ 2 := by
  rw [show x - ((1 - t) • p + t • z) = (x - p) - t • (z - p) by module, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm (x - p) (z - p), norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

/-- If `(τ : ℝ)⁻¹ • (x - p)` is a subgradient of `φ` at `p` for `0 < τ`, then `p` satisfies the
strong quadratic minimality inequality against every `z : H`. -/
theorem apply_add_add_le_apply_add_of_mem_subdifferential {x p : H} (hτ : 0 < τ)
    (hp : ((τ : ℝ)⁻¹ • (x - p)) ∈ subdifferential (innerₗ H) φ p) (z : H) :
    φ p + ((‖x - p‖ ^ 2 / (2 * τ) : ℝ) : EReal) + ((‖z - p‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      φ z + ((‖x - z‖ ^ 2 / (2 * τ) : ℝ) : EReal) := by
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · rw [hz, EReal.top_add_coe]; exact le_top
  have hp_bot := ne_bot_of_mem_subdifferential (innerₗ H) hp
  have hp_top := ne_top_of_mem_subdifferential (innerₗ H) hp
  have hz_bot := apply_ne_bot_of_mem_subdifferential (innerₗ H) hp z
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp hz
  rw [innerₗ_apply_apply, real_inner_smul_right] at hsub
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hid : ‖x - z‖ ^ 2 / (2 * (τ : ℝ)) =
      ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) - (τ : ℝ)⁻¹ * ⟪z - p, x - p⟫ + ‖z - p‖ ^ 2 / (2 * (τ : ℝ)) := by
    have h1 := norm_sub_smul_sub_sq x p z 1
    simp only [sub_self, zero_smul, zero_add, one_smul, mul_one, one_pow] at h1
    rw [h1]; field_simp
  rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hz hz_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Subdifferential characterization of the Moreau–Yosida resolvent.** For proper `φ` with convex
real epigraph on a real inner product space `H` and `0 < τ`,
`p ∈ moreauYosidaResolvent φ τ x ↔ (τ : ℝ)⁻¹ • (x - p) ∈ subdifferential (innerₗ H) φ p`. -/
theorem mem_moreauYosidaResolvent_iff_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hτ : 0 < τ) {x p : H} :
    p ∈ moreauYosidaResolvent φ τ x ↔
      ((τ : ℝ)⁻¹ • (x - p)) ∈ subdifferential (innerₗ H) φ p := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  constructor
  · intro hp
    have hp_top :=
      apply_ne_top_of_mem_moreauYosidaResolvent hp (moreauYosida_ne_top_of_isProper hφ hτ x)
    refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ.1 hp_top).2 fun z hz ↦ ?_
    rw [innerₗ_apply_apply, real_inner_smul_right]
    by_contra! hgt
    set δ := (φ p).toReal + (τ : ℝ)⁻¹ * ⟪z - p, x - p⟫ - (φ z).toReal
    have hδ : 0 < δ := sub_pos.2 hgt
    set C := ‖z - p‖ ^ 2 / (2 * (τ : ℝ))
    have hC : 0 ≤ C := by positivity
    set t := min (2⁻¹ : ℝ) (δ / (2 * (C + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
    set w := (1 - t) • p + t • z
    have hw_epi := le_coe_of_convex_epigraph hconv hp_top hz h1t ht_pos.le (by ring)
    have hmin := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hp w
    simp only [dist_eq_norm] at hmin
    have hchain : (((φ p).toReal + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        (((1 - t) * (φ p).toReal + t * (φ z).toReal +
          ‖x - w‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_toReal hp_top (hφ.1 p)]
      exact hmin.trans (by rw [EReal.coe_add]; exact add_le_add_left hw_epi _)
    rw [EReal.coe_le_coe_iff] at hchain
    have hnorm : ‖x - w‖ ^ 2 / (2 * (τ : ℝ)) =
        ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) - t * ((τ : ℝ)⁻¹ * ⟪z - p, x - p⟫) + t ^ 2 * C := by
      simp only [w, C]; rw [norm_sub_smul_sub_sq x p z t]; field_simp
    have hδ_le : δ ≤ t * C := le_of_mul_le_mul_left (by simp only [δ]; linarith) ht_pos
    have ht_bound : t * (2 * (C + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  · intro hp
    rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm] using
      (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))).trans
        (apply_add_add_le_apply_add_of_mem_subdifferential hτ hp z)

/-- **Strong quadratic minimality of the Moreau–Yosida resolvent.** For proper `φ` with convex real
epigraph on a real inner product space `H`, `0 < τ`, and `p ∈ moreauYosidaResolvent φ τ x`,
`φ p + ‖x - p‖ ^ 2 / (2 * τ) + ‖z - p‖ ^ 2 / (2 * τ) ≤ φ z + ‖x - z‖ ^ 2 / (2 * τ)`. -/
theorem apply_add_add_le_apply_add_of_mem_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hτ : 0 < τ)
    {x p : H} (hp : p ∈ moreauYosidaResolvent φ τ x) (z : H) :
    φ p + ((‖x - p‖ ^ 2 / (2 * τ) : ℝ) : EReal) + ((‖z - p‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      φ z + ((‖x - z‖ ^ 2 / (2 * τ) : ℝ) : EReal) :=
  apply_add_add_le_apply_add_of_mem_subdifferential hτ
    ((mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ).1 hp) z

private lemma norm_sub_sq_le_four_mul_of_ne_top (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hτ : 0 < τ)
    {x : H} (hbot : moreauYosida φ τ x ≠ ⊥) {y₁ y₂ : H} (hy₁ : φ y₁ ≠ ⊤) (hy₂ : φ y₂ ≠ ⊤) :
    ‖y₁ - y₂‖ ^ 2 ≤
      4 * (τ : ℝ) * (((φ y₁).toReal + ‖x - y₁‖ ^ 2 / (2 * τ) - moreauEnvelope φ τ x) +
        ((φ y₂).toReal + ‖x - y₂‖ ^ 2 / (2 * τ) - moreauEnvelope φ τ x)) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have htop := moreauYosida_ne_top_of_isProper hφ hτ x
  set m := (2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂
  have hm_epi := le_coe_of_convex_epigraph hconv hy₁ hy₂ (a := 2⁻¹) (b := 2⁻¹)
    (by positivity) (by positivity) (by norm_num)
  have hm_le := moreauYosida_le φ τ (edist_ne_top x m)
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← EReal.coe_toReal htop hbot] at hm_le
  have hchain : ((moreauEnvelope φ τ x : ℝ) : EReal) ≤
      ((2⁻¹ * (φ y₁).toReal + 2⁻¹ * (φ y₂).toReal + ‖x - m‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    rw [moreauEnvelope_def]
    exact hm_le.trans (by rw [EReal.coe_add]; exact add_le_add_left hm_epi _)
  rw [EReal.coe_le_coe_iff] at hchain
  have hpar : 8 * (τ : ℝ) *
      (2⁻¹ * (φ y₁).toReal + 2⁻¹ * (φ y₂).toReal + ‖x - m‖ ^ 2 / (2 * (τ : ℝ))) =
      8 * (τ : ℝ) * moreauEnvelope φ τ x +
        4 * (τ : ℝ) * (((φ y₁).toReal + ‖x - y₁‖ ^ 2 / (2 * (τ : ℝ)) - moreauEnvelope φ τ x) +
          ((φ y₂).toReal + ‖x - y₂‖ ^ 2 / (2 * (τ : ℝ)) - moreauEnvelope φ τ x)) -
        ‖y₁ - y₂‖ ^ 2 := by
    simp only [m]; rw [norm_sub_midpoint_sq x y₁ y₂]; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hchain (by positivity : (0 : ℝ) ≤ 8 * τ)]

/-- On a real inner product space, `moreauYosidaResolvent φ τ x` contains at most one point when `φ`
is proper with convex real epigraph and `0 < τ`. -/
theorem subsingleton_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hτ : 0 < τ) (x : H) :
    (moreauYosidaResolvent φ τ x).Subsingleton := by
  intro p hp q hq
  have htop := moreauYosida_ne_top_of_isProper hφ hτ x
  have hp_eq := (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp).2
  have hbot : moreauYosida φ τ x ≠ ⊥ := by
    rw [← hp_eq]
    exact fun h ↦ (EReal.add_eq_bot_iff.1 h).elim (hφ.1 p) (EReal.coe_ennreal_ne_bot _)
  have hreal {z : H} (hz : z ∈ moreauYosidaResolvent φ τ x) :
      (φ z).toReal + ‖x - z‖ ^ 2 / (2 * τ) = moreauEnvelope φ τ x := by
    have hz_eq := (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hz).2
    have hz_top := apply_ne_top_of_mem_moreauYosidaResolvent hz htop
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← EReal.coe_toReal hz_top (hφ.1 z),
      ← EReal.coe_add, ← EReal.coe_toReal htop hbot, EReal.coe_eq_coe_iff] at hz_eq
    exact hz_eq
  have hsq := norm_sub_sq_le_four_mul_of_ne_top hφ hconv hτ hbot
    (apply_ne_top_of_mem_moreauYosidaResolvent hp htop)
    (apply_ne_top_of_mem_moreauYosidaResolvent hq htop)
  rw [hreal hp, hreal hq, sub_self, add_zero, mul_zero] at hsq
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (p - q)])
    (norm_nonneg _)))

end InnerProductSpace

/-! ### Hilbert proximal existence, uniqueness, and firm nonexpansiveness -/

section HilbertProximal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- On a Hilbert space `H`, for proper lower semicontinuous `φ` with convex real epigraph and
`0 < τ`, `moreauYosida φ τ x` is bounded below (never `⊥`). -/
theorem moreauYosida_ne_bot_of_isProper (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : moreauYosida φ τ x ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hφ.2
  have ht : (((φ x₀).toReal - 1 : ℝ) : EReal) < φ x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hφ.1 x₀))
  obtain ⟨ℓ, c, hle, -⟩ := exists_affine_le_of_lt hconv hlsc hφ.1 ht
  set v₀ := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hv₀ (y : H) : ℓ y = ⟪v₀, y⟫ := (InnerProductSpace.toDual_symm_apply).symm
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  suffices (((⟪v₀, x⟫ - (τ : ℝ) / 2 * ‖v₀‖ ^ 2 + c : ℝ)) : EReal) ≤ moreauYosida φ τ x from
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) this
  refine le_moreauYosida_iff.2 fun y _ ↦ ?_
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
  refine le_trans ?_ (add_le_add_left (hle y) _)
  rw [hv₀ y, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsq : ⟪v₀, y⟫ + c + ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) =
      ‖(y - x) + (τ : ℝ) • v₀‖ ^ 2 / (2 * (τ : ℝ)) +
        (⟪v₀, x⟫ - (τ : ℝ) / 2 * ‖v₀‖ ^ 2 + c) := by
    rw [norm_sub_rev x y, norm_add_sq_real, real_inner_smul_right, inner_sub_left,
      real_inner_comm x v₀, real_inner_comm y v₀, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp; ring
  linarith [(by positivity : 0 ≤ ‖(y - x) + (τ : ℝ) • v₀‖ ^ 2 / (2 * (τ : ℝ)))]

/-- When `φ` is proper, lower semicontinuous, and has convex real epigraph on a Hilbert space `H`
with `0 < τ`, `moreauEnvelope φ τ x` coerces back to `moreauYosida φ τ x`. -/
theorem coe_moreauEnvelope_eq_moreauYosida (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : ((moreauEnvelope φ τ x : ℝ) : EReal) = moreauYosida φ τ x := by
  rw [moreauEnvelope_def]
  exact EReal.coe_toReal (moreauYosida_ne_top_of_isProper hφ hτ x)
    (moreauYosida_ne_bot_of_isProper hφ hconv hlsc hτ x)

/-- **Hilbert proximal existence and uniqueness.** On a complete real inner product space `H`, if
`φ : H → EReal` is proper, lower semicontinuous, and has convex real epigraph, and `0 < τ`, then
for every `x : H` there exists a unique `p : H` in `moreauYosidaResolvent φ τ x`. -/
theorem existsUnique_mem_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : ∃! p : H, p ∈ moreauYosidaResolvent φ τ x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hbot := moreauYosida_ne_bot_of_isProper hφ hconv hlsc hτ x
  have hM := coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ x
  set M := moreauEnvelope φ τ x
  have hseq : ∀ n : ℕ, ∃ y : H,
      φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) < ((M + 1 / (n + 1) : ℝ) : EReal) := fun n ↦ by
    have hlt : moreauYosida φ τ x < ((M + 1 / (n + 1) : ℝ) : EReal) := by
      rw [← hM, EReal.coe_lt_coe_iff]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
    simpa only [moreauYosida_eq_iInf, iInf_lt_iff] using hlt
  choose y hy using hseq
  have hy_top (n : ℕ) : φ (y n) ≠ ⊤ := fun htop ↦ by
    have := hy n
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at this
    exact not_top_lt this
  have hy_real (n : ℕ) : (φ (y n)).toReal + ‖x - y n‖ ^ 2 / (2 * τ) - M ≤ 1 / (n + 1) := by
    have hn := (hy n).le
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
      ← EReal.coe_toReal (hy_top n) (hφ.1 (y n)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hn
    linarith
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (τ : ℝ) / ε ^ 2)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : (1 : ℝ) / (m + 1) ≤ 1 / (N + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn' : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hsq := norm_sub_sq_le_four_mul_of_ne_top hφ hconv hτ hbot (hy_top m) (hy_top n)
    have htwo : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
    have hsum : ((φ (y m)).toReal + ‖x - y m‖ ^ 2 / (2 * τ) - M) +
        ((φ (y n)).toReal + ‖x - y n‖ ^ 2 / (2 * τ) - M) ≤ 2 / (N + 1) := by
      linarith [hy_real m, hy_real n, hm', hn', htwo]
    have hbound : ‖y m - y n‖ ^ 2 ≤ 8 * (τ : ℝ) / (N + 1) := by
      linarith [hsq.trans (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * τ)),
        show 4 * (τ : ℝ) * (2 / ((N : ℝ) + 1)) = 8 * (τ : ℝ) / (N + 1) by ring]
    have hlt_sq : 8 * (τ : ℝ) / (N + 1) < ε ^ 2 := by
      have hN' : 8 * (τ : ℝ) < N * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).1 hN
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      nlinarith [sq_pos_of_pos hε]
    rw [dist_eq_norm]; nlinarith [norm_nonneg (y m - y n)]
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_mem : p ∈ moreauYosidaResolvent φ τ x := by
    refine mem_moreauYosidaResolvent_iff_eq_moreauYosida.2
      ⟨edist_ne_top x p, le_antisymm ?_ (moreauYosida_le φ τ (edist_ne_top x p))⟩
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← hM]
    by_contra! hgt
    obtain ⟨r, hMr, hrp⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    set q := r - ‖x - p‖ ^ 2 / (2 * (τ : ℝ))
    have hqp : (q : EReal) < φ p := by
      rcases eq_or_ne (φ p) ⊤ with hpt | hpt
      · exact hpt ▸ EReal.coe_lt_top q
      · rw [← EReal.coe_toReal hpt (hφ.1 p), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hrp
        rw [← EReal.coe_toReal hpt (hφ.1 p), EReal.coe_lt_coe_iff]; simp only [q]; linarith
    have hev_φ : ∀ᶠ n in atTop, (q : EReal) < φ (y n) :=
      hp_lim.eventually ((hlsc.isOpen_preimage (q : EReal)).mem_nhds hqp)
    have hpen_lim : Tendsto (fun n ↦ q + ‖x - y n‖ ^ 2 / (2 * (τ : ℝ))) atTop (𝓝 r) := by
      rw [show r = q + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) by simp [q]]
      exact tendsto_const_nhds.add
        ((((continuous_const.sub continuous_id).norm.pow 2).div_const _).continuousAt.tendsto.comp
          hp_lim)
    have hM_lim : Tendsto (fun n : ℕ ↦ M + 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev_le : ∀ᶠ n in atTop,
        q + ‖x - y n‖ ^ 2 / (2 * (τ : ℝ)) ≤ M + 1 / ((n : ℝ) + 1) :=
      hev_φ.mono fun n hn ↦ by
        rw [← EReal.coe_toReal (hy_top n) (hφ.1 (y n)), EReal.coe_lt_coe_iff] at hn
        linarith [hy_real n]
    exact not_le_of_gt (EReal.coe_lt_coe_iff.1 hMr)
      (le_of_tendsto_of_tendsto hpen_lim hM_lim hev_le)
  exact ⟨p, hp_mem, fun q hq ↦ subsingleton_moreauYosidaResolvent hφ hconv hτ x hq hp_mem⟩

/-- Under the Hilbert proximal hypotheses, `proximalMap φ τ x ∈ moreauYosidaResolvent φ τ x`. -/
theorem proximalMap_mem_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : proximalMap φ τ x ∈ moreauYosidaResolvent φ τ x :=
  proximalMap_mem_of_nonempty (existsUnique_mem_moreauYosidaResolvent hφ hconv hlsc hτ x).exists

/-- Under the Hilbert proximal hypotheses, `p = proximalMap φ τ x` iff
`p ∈ moreauYosidaResolvent φ τ x`. -/
theorem eq_proximalMap_iff_mem_moreauYosidaResolvent (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    {x p : H} : p = proximalMap φ τ x ↔ p ∈ moreauYosidaResolvent φ τ x :=
  ⟨fun h ↦ h ▸ proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x,
    fun hp ↦ subsingleton_moreauYosidaResolvent hφ hconv hτ x hp
      (proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)⟩

/-- Under the Hilbert proximal hypotheses, `moreauYosidaResolvent φ τ x = {proximalMap φ τ x}`. -/
theorem moreauYosidaResolvent_eq_singleton_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : moreauYosidaResolvent φ τ x = {proximalMap φ τ x} := by
  ext p; rw [mem_singleton_iff, eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ]

/-- Under the Hilbert proximal hypotheses, `φ` is finite (not `⊤`) at `proximalMap φ τ x`. -/
theorem apply_proximalMap_ne_top (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) : φ (proximalMap φ τ x) ≠ ⊤ :=
  apply_ne_top_of_mem_moreauYosidaResolvent
    (proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)
    (moreauYosida_ne_top_of_isProper hφ hτ x)

/-- Attainment formula for `moreauEnvelope`:
`moreauEnvelope φ τ x = (φ (proximalMap φ τ x)).toReal + ‖x - proximalMap φ τ x‖ ^ 2 / (2 * τ)`. -/
theorem moreauEnvelope_eq_toReal_add_div (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : moreauEnvelope φ τ x =
      (φ (proximalMap φ τ x)).toReal + ‖x - proximalMap φ τ x‖ ^ 2 / (2 * τ) := by
  have hp := (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)).2
  have hp_top := apply_proximalMap_ne_top hφ hconv hlsc hτ x
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← EReal.coe_toReal hp_top (hφ.1 _),
    ← EReal.coe_add, ← coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ x,
    EReal.coe_eq_coe_iff] at hp
  exact hp.symm

/-- Extended-real strong quadratic minimality inequality at `proximalMap φ τ x`. -/
theorem apply_proximalMap_add_add_le_apply_add (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x z : H) :
    φ (proximalMap φ τ x) + ((‖x - proximalMap φ τ x‖ ^ 2 / (2 * τ) : ℝ) : EReal) +
        ((‖z - proximalMap φ τ x‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      φ z + ((‖x - z‖ ^ 2 / (2 * τ) : ℝ) : EReal) :=
  apply_add_add_le_apply_add_of_mem_moreauYosidaResolvent hφ hconv hτ
    (proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x) z

/-- Real-valued strong quadratic minimality inequality: for every `z : H` with `φ z ≠ ⊤`,
`moreauEnvelope φ τ x + ‖z - proximalMap φ τ x‖ ^ 2 / (2 * τ) ≤
  (φ z).toReal + ‖x - z‖ ^ 2 / (2 * τ)`. -/
theorem moreauEnvelope_add_div_le_toReal_add_div (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) {z : H} (hz : φ z ≠ ⊤) :
    moreauEnvelope φ τ x + ‖z - proximalMap φ τ x‖ ^ 2 / (2 * τ) ≤
      (φ z).toReal + ‖x - z‖ ^ 2 / (2 * τ) := by
  have h := apply_proximalMap_add_add_le_apply_add hφ hconv hlsc hτ x z
  have hp_top := apply_proximalMap_ne_top hφ hconv hlsc hτ x
  rw [← EReal.coe_toReal hp_top (hφ.1 _), ← EReal.coe_toReal hz (hφ.1 z),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x] at h
  exact h

/-- Upper bound for `moreauEnvelope φ τ x` at any point `z` in the effective domain `φ z ≠ ⊤`. -/
theorem moreauEnvelope_le_toReal_add_div (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) {z : H} (hz : φ z ≠ ⊤) :
    moreauEnvelope φ τ x ≤ (φ z).toReal + ‖x - z‖ ^ 2 / (2 * τ) :=
  (le_add_of_nonneg_right (by positivity)).trans
    (moreauEnvelope_add_div_le_toReal_add_div hφ hconv hlsc hτ x hz)

/-- The Yosida step `(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` belongs to
`subdifferential (innerₗ H) φ (proximalMap φ τ x)`. -/
theorem smul_sub_proximalMap_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : ((τ : ℝ)⁻¹ • (x - proximalMap φ τ x)) ∈
      subdifferential (innerₗ H) φ (proximalMap φ τ x) :=
  (mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ).1
    (proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)

private lemma inner_proximalMap_sub_nonneg (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x y : H) :
    0 ≤ ⟪proximalMap φ τ x - proximalMap φ τ y,
      (x - proximalMap φ τ x) - (y - proximalMap φ τ y)⟫ := by
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ y)
    (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x)
  simp only [innerₗ_apply_apply, real_inner_smul_right] at hmono
  have hle := le_of_mul_le_mul_left hmono (inv_pos.2 (NNReal.coe_pos.2 hτ))
  rw [inner_sub_right]; linarith

/-- **Firm nonexpansiveness of `proximalMap` (inner-product form).** For all `x y : H`,
`‖proximalMap φ τ x - proximalMap φ τ y‖ ^ 2 ≤ ⟪proximalMap φ τ x - proximalMap φ τ y, x - y⟫`. -/
theorem norm_proximalMap_sub_sq_le_inner (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x y : H) :
    ‖proximalMap φ τ x - proximalMap φ τ y‖ ^ 2 ≤
      ⟪proximalMap φ τ x - proximalMap φ τ y, x - y⟫ := by
  have h0 := inner_proximalMap_sub_nonneg hφ hconv hlsc hτ x y
  rw [show x - y = (proximalMap φ τ x - proximalMap φ τ y) +
      ((x - proximalMap φ τ x) - (y - proximalMap φ τ y)) by abel,
    inner_add_right, real_inner_self_eq_norm_sq]
  linarith

/-- **Firm nonexpansiveness of `id - proximalMap` (inner-product form).** For all `x y : H`,
`‖(x - proximalMap φ τ x) - (y - proximalMap φ τ y)‖ ^ 2 ≤
  ⟪(x - proximalMap φ τ x) - (y - proximalMap φ τ y), x - y⟫`. -/
theorem norm_sub_proximalMap_sub_sq_le_inner (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x y : H) :
    ‖(x - proximalMap φ τ x) - (y - proximalMap φ τ y)‖ ^ 2 ≤
      ⟪(x - proximalMap φ τ x) - (y - proximalMap φ τ y), x - y⟫ := by
  have h0 := inner_proximalMap_sub_nonneg hφ hconv hlsc hτ x y
  rw [show x - y = (proximalMap φ τ x - proximalMap φ τ y) +
      ((x - proximalMap φ τ x) - (y - proximalMap φ τ y)) by abel, inner_add_right,
    real_inner_comm (proximalMap φ τ x - proximalMap φ τ y)
      (x - proximalMap φ τ x - (y - proximalMap φ τ y)),
    real_inner_self_eq_norm_sq]
  linarith

/-- **Joint firm nonexpansiveness inequality.** For all `x y : H`,
`‖proximalMap φ τ x - proximalMap φ τ y‖ ^ 2 +
  ‖(x - proximalMap φ τ x) - (y - proximalMap φ τ y)‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem norm_proximalMap_sub_sq_add_norm_sub_sq_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x y : H) :
    ‖proximalMap φ τ x - proximalMap φ τ y‖ ^ 2 +
        ‖(x - proximalMap φ τ x) - (y - proximalMap φ τ y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  have h0 := inner_proximalMap_sub_nonneg hφ hconv hlsc hτ x y
  rw [show x - y = (proximalMap φ τ x - proximalMap φ τ y) +
      ((x - proximalMap φ τ x) - (y - proximalMap φ τ y)) by abel, norm_add_sq_real]
  linarith

/-- The proximal operator `proximalMap φ τ` is `1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith_proximalMap (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) : LipschitzWith 1 (proximalMap φ τ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h := norm_proximalMap_sub_sq_add_norm_sub_sq_le hφ hconv hlsc hτ x y
  exact (abs_le_of_sq_le_sq'
    (by nlinarith [sq_nonneg ‖(x - proximalMap φ τ x) - (y - proximalMap φ τ y)‖])
    (norm_nonneg _)).2

/-- The complement `x ↦ x - proximalMap φ τ x` is `1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith_id_sub_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    LipschitzWith 1 (fun x ↦ x - proximalMap φ τ x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h := norm_proximalMap_sub_sq_add_norm_sub_sq_le hφ hconv hlsc hτ x y
  exact (abs_le_of_sq_le_sq'
    (by nlinarith [sq_nonneg ‖proximalMap φ τ x - proximalMap φ τ y‖])
    (norm_nonneg _)).2

/-- Fixed-point subdifferential characterization: `proximalMap φ τ x = x` iff
`0 ∈ subdifferential (innerₗ H) φ x`. -/
theorem proximalMap_eq_self_iff_zero_mem_subdifferential (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : proximalMap φ τ x = x ↔ (0 : H) ∈ subdifferential (innerₗ H) φ x := by
  rw [eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ, sub_self, smul_zero]

/-- Fixed-point optimality characterization: `proximalMap φ τ x = x` iff `IsMinOn φ univ x`. -/
theorem proximalMap_eq_self_iff_isMinOn (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : proximalMap φ τ x = x ↔ IsMinOn φ univ x := by
  rw [proximalMap_eq_self_iff_zero_mem_subdifferential hφ hconv hlsc hτ x,
    zero_mem_subdifferential_iff_isMinOn (innerₗ H) hφ x]

/-- Fixed-point pointwise optimality characterization: `proximalMap φ τ x = x` iff
`∀ z, φ x ≤ φ z`. -/
theorem proximalMap_eq_self_iff_forall_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : proximalMap φ τ x = x ↔ ∀ z, φ x ≤ φ z := by
  rw [proximalMap_eq_self_iff_isMinOn hφ hconv hlsc hτ x, isMinOn_univ_iff]

/-! ### Moreau–Yosida smoothness and Moreau's primal–dual decomposition -/

/-- Lower quadratic bound for the first-order Taylor remainder of `moreauEnvelope φ τ`. -/
theorem div_norm_sub_proximalMap_sq_le_moreauEnvelope_sub (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x₀ h : H) :
    ‖(x₀ - proximalMap φ τ x₀) - (x₀ + h - proximalMap φ τ (x₀ + h))‖ ^ 2 / (2 * τ) ≤
      moreauEnvelope φ τ (x₀ + h) - moreauEnvelope φ τ x₀ -
        ⟪(τ : ℝ)⁻¹ • (x₀ - proximalMap φ τ x₀), h⟫ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set a := x₀ - proximalMap φ τ x₀
  set b := x₀ + h - proximalMap φ τ (x₀ + h)
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x₀)
    (apply_proximalMap_ne_top hφ hconv hlsc hτ (x₀ + h))
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  have he₀ := moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x₀
  have he₁ := moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ (x₀ + h)
  have hp_diff : proximalMap φ τ (x₀ + h) - proximalMap φ τ x₀ - h = a - b := by
    simp only [a, b]; abel
  have hinner : ⟪(τ : ℝ)⁻¹ • a, proximalMap φ τ (x₀ + h) - proximalMap φ τ x₀⟫ -
      ⟪(τ : ℝ)⁻¹ • a, h⟫ = (τ : ℝ)⁻¹ * (‖a‖ ^ 2 - ⟪a, b⟫) := by
    rw [← inner_sub_right, hp_diff, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
  have hsq : ‖a - b‖ ^ 2 / (2 * (τ : ℝ)) =
      (τ : ℝ)⁻¹ * (‖a‖ ^ 2 - ⟪a, b⟫) + ‖b‖ ^ 2 / (2 * (τ : ℝ)) - ‖a‖ ^ 2 / (2 * (τ : ℝ)) := by
    rw [norm_sub_sq_real]; field_simp; ring
  simp only [a, b] at he₀ he₁ hsub hinner hsq ⊢
  linarith

/-- Upper quadratic bound for the first-order Taylor remainder of `moreauEnvelope φ τ`. -/
theorem moreauEnvelope_sub_le_div_norm_sq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x₀ h : H) :
    moreauEnvelope φ τ (x₀ + h) - moreauEnvelope φ τ x₀ -
        ⟪(τ : ℝ)⁻¹ • (x₀ - proximalMap φ τ x₀), h⟫ ≤
      ‖h‖ ^ 2 / (2 * τ) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have he₀ := moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x₀
  have he₁ := moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ (x₀ + h)
    (apply_proximalMap_ne_top hφ hconv hlsc hτ x₀)
  set a := x₀ - proximalMap φ τ x₀
  have hadd : x₀ + h - proximalMap φ τ x₀ = a + h := by simp only [a]; abel
  have hexp : ‖a + h‖ ^ 2 / (2 * (τ : ℝ)) - ‖a‖ ^ 2 / (2 * (τ : ℝ)) =
      ⟪(τ : ℝ)⁻¹ • a, h⟫ + ‖h‖ ^ 2 / (2 * (τ : ℝ)) := by
    rw [norm_add_sq_real, real_inner_smul_left]; field_simp; ring
  rw [hadd] at he₁
  simp only [a] at he₀ hexp ⊢
  linarith

/-- **Quadratic sandwich inequality for the Moreau–Yosida envelope.** For all `x₀ h : H`,
`0 ≤ ‖(x₀ - P x₀) - (x₀ + h - P (x₀ + h))‖ ^ 2 / (2 * τ) ≤
  moreauEnvelope φ τ (x₀ + h) - moreauEnvelope φ τ x₀ - ⟪(τ : ℝ)⁻¹ • (x₀ - P x₀), h⟫ ≤
  ‖h‖ ^ 2 / (2 * τ)`. -/
theorem moreauEnvelope_sub_sandwich (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x₀ h : H) :
    0 ≤ ‖(x₀ - proximalMap φ τ x₀) - (x₀ + h - proximalMap φ τ (x₀ + h))‖ ^ 2 / (2 * τ) ∧
      ‖(x₀ - proximalMap φ τ x₀) - (x₀ + h - proximalMap φ τ (x₀ + h))‖ ^ 2 / (2 * τ) ≤
        moreauEnvelope φ τ (x₀ + h) - moreauEnvelope φ τ x₀ -
          ⟪(τ : ℝ)⁻¹ • (x₀ - proximalMap φ τ x₀), h⟫ ∧
      moreauEnvelope φ τ (x₀ + h) - moreauEnvelope φ τ x₀ -
          ⟪(τ : ℝ)⁻¹ • (x₀ - proximalMap φ τ x₀), h⟫ ≤
        ‖h‖ ^ 2 / (2 * τ) :=
  ⟨by positivity, div_norm_sub_proximalMap_sq_le_moreauEnvelope_sub hφ hconv hlsc hτ x₀ h,
    moreauEnvelope_sub_le_div_norm_sq hφ hconv hlsc hτ x₀ h⟩

/-- The real Moreau–Yosida envelope `moreauEnvelope φ τ` is convex on `H`. -/
theorem convexOn_moreauEnvelope (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) : ConvexOn ℝ univ (moreauEnvelope φ τ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := a • x + b • y
  have hx := (moreauEnvelope_sub_sandwich hφ hconv hlsc hτ z (x - z)).1.trans
    (moreauEnvelope_sub_sandwich hφ hconv hlsc hτ z (x - z)).2.1
  have hy := (moreauEnvelope_sub_sandwich hφ hconv hlsc hτ z (y - z)).1.trans
    (moreauEnvelope_sub_sandwich hφ hconv hlsc hτ z (y - z)).2.1
  rw [add_sub_cancel] at hx hy
  set g := (τ : ℝ)⁻¹ • (z - proximalMap φ τ z)
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    simp only [z]
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hinner : a * ⟪g, x - z⟫ + b * ⟪g, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hsum : a * moreauEnvelope φ τ z + b * moreauEnvelope φ τ z = moreauEnvelope φ τ z := by
    rw [← add_mul, hab, one_mul]
  nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]

/-- **Fréchet differentiability of the Moreau–Yosida envelope.** For every `x : H`,
`moreauEnvelope φ τ` has Fréchet gradient `(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` at `x`. -/
theorem hasGradientAt_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : HasGradientAt (moreauEnvelope φ τ) ((τ : ℝ)⁻¹ • (x - proximalMap φ τ x)) x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) (by positivity : 0 < 2 * (τ : ℝ) * c)] with h hh
  have hh_norm : ‖h‖ ≤ 2 * (τ : ℝ) * c := by
    simpa [dist_zero_right] using (Metric.mem_ball.1 hh).le
  have hsand := moreauEnvelope_sub_sandwich hφ hconv hlsc hτ x h
  rw [Real.norm_eq_abs, abs_of_nonneg (hsand.1.trans hsand.2.1)]
  calc moreauEnvelope φ τ (x + h) - moreauEnvelope φ τ x -
          ⟪(τ : ℝ)⁻¹ • (x - proximalMap φ τ x), h⟫
      ≤ ‖h‖ ^ 2 / (2 * (τ : ℝ)) := hsand.2.2
    _ = (‖h‖ / (2 * (τ : ℝ))) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by gcongr; rwa [div_le_iff₀ (by positivity), mul_comm]

/-- Formula for the Hilbert gradient `∇ (moreauEnvelope φ τ) x`. -/
theorem gradient_moreauEnvelope (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) (x : H) :
    ∇ (moreauEnvelope φ τ) x = (τ : ℝ)⁻¹ • (x - proximalMap φ τ x) :=
  (hasGradientAt_moreauEnvelope hφ hconv hlsc hτ x).gradient

/-- The real Moreau–Yosida envelope `moreauEnvelope φ τ` is globally Fréchet differentiable. -/
theorem differentiable_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    Differentiable ℝ (moreauEnvelope φ τ) :=
  fun x ↦ (hasGradientAt_moreauEnvelope hφ hconv hlsc hτ x).differentiableAt

/-- The Yosida approximation `x ↦ (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` is `τ⁻¹`-Lipschitz. -/
theorem lipschitzWith_smul_sub_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    LipschitzWith τ⁻¹ (fun x ↦ (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)) := by
  have hlip := lipschitzWith_id_sub_proximalMap hφ hconv hlsc hτ
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxy := hlip.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hxy
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), NNReal.coe_inv,
    dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

/-- The gradient `∇ (moreauEnvelope φ τ)` is `τ⁻¹`-Lipschitz on `H`. -/
theorem lipschitzWith_gradient_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    LipschitzWith τ⁻¹ (∇ (moreauEnvelope φ τ)) := by
  have h := lipschitzWith_smul_sub_proximalMap hφ hconv hlsc hτ
  rwa [← funext (gradient_moreauEnvelope hφ hconv hlsc hτ)] at h

/-- **Properness of the Hilbert Legendre–Fenchel conjugate.** If `φ : H → EReal` is proper, lower
semicontinuous, and has convex real epigraph on a Hilbert space `H`, then its conjugate
`fenchelConjugate (innerₗ H) φ` is also proper. -/
theorem isProper_fenchelConjugate_innerₗ (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    IsProper (fenchelConjugate (innerₗ H) φ) := by
  obtain ⟨x₀, hx₀⟩ := hφ.2
  refine ⟨fun y ↦ fenchelConjugate_ne_bot (innerₗ H) hx₀ y, ?_⟩
  have ht : (((φ x₀).toReal - 1 : ℝ) : EReal) < φ x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hφ.1 x₀))
  obtain ⟨ℓ, c, hle, -⟩ := exists_affine_le_of_lt hconv hlsc hφ.1 ht
  set v₀ := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hv₀ (x : H) : ⟪v₀, x⟫ = ℓ x := InnerProductSpace.toDual_symm_apply
  refine ⟨v₀, ne_top_of_le_ne_top (EReal.coe_ne_top (-c)) (fenchelConjugate_le (innerₗ H) ?_)⟩
  intro x
  rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add, innerₗ_apply_apply,
    real_inner_comm v₀ x, hv₀ x]
  exact hle x

/-- Dual proximal identification: for `0 < τ`,
`proximalMap (fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) =
  (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)`. -/
theorem proximalMap_fenchelConjugate_inv_smul (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) :
    proximalMap (fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) =
      (τ : ℝ)⁻¹ • (x - proximalMap φ τ x) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  have hφ_conj := isProper_fenchelConjugate_innerₗ hφ hconv hlsc
  have hconv_conj := convex_epigraph_fenchelConjugate (innerₗ H) φ
  have hlsc_conj := lowerSemicontinuous_fenchelConjugate_innerₗ φ
  have hτ_inv : 0 < τ⁻¹ := inv_pos.2 hτ
  set p := proximalMap φ τ x
  set q := (τ : ℝ)⁻¹ • (x - p)
  have hp_sub : p ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) φ) q := by
    simpa only [flip_innerₗ] using mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ H) (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x)
  have hp_eq : ((τ⁻¹ : ℝ≥0) : ℝ)⁻¹ • ((τ : ℝ)⁻¹ • x - q) = p := by
    simp only [q, NNReal.coe_inv, inv_inv, ← smul_sub, sub_sub_cancel]
    exact smul_inv_smul₀ hτ_ne p
  rw [eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent hφ_conj hconv_conj hlsc_conj hτ_inv,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hφ_conj hconv_conj hτ_inv, hp_eq]
  exact hp_sub

/-- **Moreau's proximal decomposition.** On a Hilbert space `H`, for proper lower semicontinuous
`φ` with convex real epigraph and `0 < τ`,
`x = proximalMap φ τ x + (τ : ℝ) • proximalMap (fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x)`.
-/
theorem eq_proximalMap_add_smul_proximalMap_fenchelConjugate (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) : x = proximalMap φ τ x +
      (τ : ℝ) • proximalMap (fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) := by
  rw [proximalMap_fenchelConjugate_inv_smul hφ hconv hlsc hτ x,
    smul_inv_smul₀ (NNReal.coe_pos.2 hτ).ne']
  abel

/-- **Moreau's proximal decomposition at `τ = 1`.** For every `x : H`,
`proximalMap φ 1 x + proximalMap (fenchelConjugate (innerₗ H) φ) 1 x = x`. -/
theorem proximalMap_add_proximalMap_fenchelConjugate_one (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (x : H) :
    proximalMap φ 1 x + proximalMap (fenchelConjugate (innerₗ H) φ) 1 x = x := by
  have h := eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφ hconv hlsc zero_lt_one x
  simpa using h.symm

/-- **Moreau's envelope decomposition.** On a Hilbert space `H`, for proper lower semicontinuous
`φ` with convex real epigraph and `0 < τ`,
`moreauEnvelope φ τ x + moreauEnvelope (fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) =
  ‖x‖ ^ 2 / (2 * τ)`. -/
theorem moreauEnvelope_add_moreauEnvelope_fenchelConjugate (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
    (x : H) :
    moreauEnvelope φ τ x +
        moreauEnvelope (fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) =
      ‖x‖ ^ 2 / (2 * τ) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hτ_ne : (τ : ℝ) ≠ 0 := hτ'.ne'
  have hφ_conj := isProper_fenchelConjugate_innerₗ hφ hconv hlsc
  have hconv_conj := convex_epigraph_fenchelConjugate (innerₗ H) φ
  have hlsc_conj := lowerSemicontinuous_fenchelConjugate_innerₗ φ
  rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x,
    moreauEnvelope_eq_toReal_add_div hφ_conj hconv_conj hlsc_conj (inv_pos.2 hτ) ((τ : ℝ)⁻¹ • x),
    proximalMap_fenchelConjugate_inv_smul hφ hconv hlsc hτ x]
  set p := proximalMap φ τ x
  set q := (τ : ℝ)⁻¹ • (x - p)
  have hfy : (φ p).toReal + (fenchelConjugate (innerₗ H) φ q).toReal = ⟪p, q⟫ := by
    simpa only [innerₗ_apply_apply] using
      toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H)
        (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x)
  have hnorm₁ : ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) = (τ : ℝ) / 2 * ‖q‖ ^ 2 := by
    rw [show x - p = (τ : ℝ) • q from (smul_inv_smul₀ hτ_ne (x - p)).symm, norm_smul,
      Real.norm_of_nonneg hτ'.le, mul_pow]; field_simp
  have hnorm₂ : ‖(τ : ℝ)⁻¹ • x - q‖ ^ 2 / (2 * (τ⁻¹ : ℝ≥0)) = ‖p‖ ^ 2 / (2 * (τ : ℝ)) := by
    rw [show (τ : ℝ)⁻¹ • x - q = (τ : ℝ)⁻¹ • p by simp only [q, ← smul_sub, sub_sub_cancel],
      NNReal.coe_inv, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; field_simp
  have hnorm_x : ‖x‖ ^ 2 / (2 * (τ : ℝ)) =
      ⟪p, q⟫ + (τ : ℝ) / 2 * ‖q‖ ^ 2 + ‖p‖ ^ 2 / (2 * (τ : ℝ)) := by
    rw [show x = p + (τ : ℝ) • q by simp only [q, smul_inv_smul₀ hτ_ne, add_sub_cancel],
      norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hτ'.le, mul_pow]
    field_simp; ring
  linarith

/-- **Moreau's envelope decomposition at `τ = 1`.** For every `x : H`,
`moreauEnvelope φ 1 x + moreauEnvelope (fenchelConjugate (innerₗ H) φ) 1 x = ‖x‖ ^ 2 / 2`. -/
theorem moreauEnvelope_add_moreauEnvelope_fenchelConjugate_one (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (x : H) :
    moreauEnvelope φ 1 x + moreauEnvelope (fenchelConjugate (innerₗ H) φ) 1 x = ‖x‖ ^ 2 / 2 := by
  simpa using moreauEnvelope_add_moreauEnvelope_fenchelConjugate hφ hconv hlsc zero_lt_one x

end HilbertProximal

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic energy `y ↦ ‖y‖ ^ 2 / 2` has convex real epigraph. -/
theorem convex_epigraph_half_norm_sq :
    Convex ℝ {p : H × ℝ | ((‖p.1‖ ^ 2 / 2 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have htri : ‖a • p₁.1 + b • p₂.1‖ ≤ a * ‖p₁.1‖ + b * ‖p₂.1‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 - (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 =
      a * b * (‖p₁.1‖ - ‖p₂.1‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖p₁.1‖ ^ 2), ← mul_one (b * ‖p₂.1‖ ^ 2), ← hab]
    ring
  have hconv_sq : (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 ≤ a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖p₁.1‖ - ‖p₂.1‖), mul_nonneg ha hb]
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- Non-tautology witness for `IsProper` on a nontrivial real inner product space: there exist a
proper convex lower semicontinuous functional and two distinct improper functionals (`⊤` and
`⊥`). -/
theorem exists_isProper_and_not_isProper [Nontrivial H] :
    (∃ φ : H → EReal, IsProper φ ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ) ∧
    (∃ ψ₁ ψ₂ : H → EReal, ψ₁ ≠ ψ₂ ∧ ¬ IsProper ψ₁ ∧ ¬ IsProper ψ₂) :=
  ⟨⟨fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal), isProper_half_norm_sq,
    convex_epigraph_half_norm_sq, lowerSemicontinuous_half_norm_sq⟩,
    ⟨⊤, ⊥, fun h ↦ by have h0 := congrFun h 0; simp at h0, not_isProper_top, not_isProper_bot⟩⟩

/-- Active non-vacuity witness on any nontrivial Hilbert space `H`: for every `0 < τ`, there exist
a proper lower semicontinuous functional `φ : H → EReal` with convex real epigraph and a nonzero
point `x : H` such that `proximalMap φ τ x` strictly contracts `x` (`proximalMap φ τ x ≠ x` and
`proximalMap φ τ x ≠ 0`), `0 < moreauEnvelope φ τ x`, and `moreauEnvelope φ τ` has Fréchet
gradient `(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` at `x`. -/
theorem exists_nontrivial_proximalMap_contraction [CompleteSpace H] [Nontrivial H] {τ : ℝ≥0}
    (hτ : 0 < τ) :
    ∃ (φ : H → EReal) (x : H),
      IsProper φ ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
        proximalMap φ τ x ≠ x ∧ proximalMap φ τ x ≠ 0 ∧ 0 < moreauEnvelope φ τ x ∧
        HasGradientAt (moreauEnvelope φ τ) ((τ : ℝ)⁻¹ • (x - proximalMap φ τ x)) x := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  refine ⟨fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal), x, isProper_half_norm_sq,
    convex_epigraph_half_norm_sq, lowerSemicontinuous_half_norm_sq, ?_, ?_, ?_,
    hasGradientAt_moreauEnvelope isProper_half_norm_sq convex_epigraph_half_norm_sq
      lowerSemicontinuous_half_norm_sq hτ x⟩
  · rw [proximalMap_half_norm_sq]
    intro heq
    have h1 : (1 + (τ : ℝ))⁻¹ = 1 := by
      by_contra hne
      have hsmul : ((1 + (τ : ℝ))⁻¹ - 1) • x = 0 := by rw [sub_smul, one_smul, heq, sub_self]
      exact hx ((smul_eq_zero.1 hsmul).resolve_left (sub_ne_zero.2 hne))
    linarith [inv_eq_one.1 h1]
  · rw [proximalMap_half_norm_sq]
    exact smul_ne_zero (inv_ne_zero (by positivity)) hx
  · rw [moreauEnvelope_half_norm_sq]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    positivity

end Witnesses

end TauCeti

end

end
