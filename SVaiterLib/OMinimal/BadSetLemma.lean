import Mathlib
import SVaiterLib.OMinimal.BadSetAux

/-!
# The Whitney (a) bad-set lemma

For definable `C¹` submanifolds `X`, `Y` of `ℝⁿ` with `∅ ≠ Y ⊆ cl X \ X`, the set of points of `Y` where
`(X, Y)` is not Whitney-(a) regular is definable of dimension `< dim Y` (`whitneyBadSetLemma`:
`WhitneyBadSetLemma S` holds for every o-minimal structure `S`).

## Proof

Definability is `isDefinableEuclidean_whitneyBad`. For the dimension, suppose that the bad set `B` has
dimension `d = dim Y`. A cell decomposition gives a `C¹` cell `C ⊆ B` of dimension `d`, with a definable
`C¹` parametrisation `Φ : V → C` (`V ⊆ ℝ^d` open) which is a section of a linear map. Since `dim Y = d`,
`T_{Φ w} Y = range DΦ(w)` (`tangentSpace_eq_range`). A countable cover of `V` by definable sets and the
fact that definable sets with empty interior are null give a fixed direction `a`, a constant `c₀ > 0` and
an open definable `W ⊆ V` such that, for `w ∈ W`, `Φ w` is a limit of points `u ∈ X` with
`dist (DΦ(w) a, T_u X) ≥ c₀`. Definable choice gives a definable `φ(w, t) ∈ X` with
`‖φ(w, t) - Φ w‖ < t` and `dist (DΦ(w) a, T_{φ(w, t)} X) ≥ c₀`. Then `φ` is differentiable off a set `F`
with empty interior; by the frontier inequality the `w` with `(w, 0) ∈ cl F` form a null set. For the other
`w ∈ W`, the derivative `Γ(w, t)` along `a` of `g = φ - Φ` has norm `≥ c₀` for small `t > 0` (because the
derivative of `φ` along `a` is tangent to `X`), hence by o-minimality (in `t`) some coordinate of `Γ` has a
constant sign and is `≥ c₁ > 0` for small `t`. A second countable cover gives an open set where this holds
uniformly, which contradicts `g → 0` as `t → 0` by the mean value theorem (`false_of_wing`).

This is the argument of the bad-set lemma for Whitney (a) in o-minimal geometry (Kurdyka–Raby; Loi,
*Verdier and strict Thom stratifications in o-minimal structures*, 1998; van den Dries–Miller, *Geometric
categories and o-minimal structures*, 4.8), written with a definable "wing" `φ`.
-/

open Set Filter Topology Metric MeasureTheory
open Real.OMinimalStructure
open SVaiterLib.Conservative hiding graphOn

namespace SVaiterLib.OMinimal

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Helpers -/

theorem hasDerivAt_line {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : (Fin d → ℝ) → F} {w : Fin d → ℝ} (hΦ : DifferentiableAt ℝ Φ w) (a : Fin d → ℝ) :
    HasDerivAt (fun r : ℝ ↦ Φ (w + r • a)) (fderiv ℝ Φ w a) 0 := by
  have hl : HasDerivAt (fun r : ℝ ↦ w + r • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ w) (w + (0 : ℝ) • a) := by simpa using hΦ.hasFDerivAt
  exact hΦ'.comp_hasDerivAt (0 : ℝ) hl

section Snoc

variable {S : Real.OMinimalStructure}

theorem defMap_snoc {d : ℕ} {β : Type} {P : (β → ℝ) → (Fin d → ℝ)} {R : (β → ℝ) → ℝ}
    (hP : DefMap S P) (hR : DefFun S R) :
    DefMap S (fun y ↦ (Fin.snoc (α := fun _ ↦ ℝ) (P y) (R y) : Fin (d + 1) → ℝ)) := by
  intro b
  induction b using Fin.lastCases with
  | last => exact hR.congr fun y ↦ by simp
  | cast i => exact (hP i).congr fun y ↦ by simp

theorem snoc_add_smul_snoc {d : ℕ} (w a : Fin d → ℝ) (t r : ℝ) :
    (Fin.snoc (α := fun _ ↦ ℝ) w t : Fin (d + 1) → ℝ) + r • (Fin.snoc (α := fun _ ↦ ℝ) a 0) =
      Fin.snoc (α := fun _ ↦ ℝ) (w + r • a) t := by
  ext b
  induction b using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem norm_snoc_sub_snoc_le {d : ℕ} (w : Fin d → ℝ) (t s : ℝ) :
    ‖(Fin.snoc (α := fun _ ↦ ℝ) w t : Fin (d + 1) → ℝ) - Fin.snoc (α := fun _ ↦ ℝ) w s‖ ≤ |t - s| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun b ↦ ?_
  induction b using Fin.lastCases with
  | last => simp [Real.norm_eq_abs]
  | cast i => simp

end Snoc

/-! ### Tangent spaces of a parametrised piece of `Y` -/

/-- If a differentiable `Φ : V → Y` (`V ⊆ ℝ^d` open) is a section of a linear map `ℓ` and `dim Y ≤ d`,
then `T_{Φ w} Y = range DΦ(w)`. -/
theorem tangentSpace_eq_range {S : Real.OMinimalStructure} {n d : ℕ} {Y : Set (𝔼 n)}
    (hY : IsSubmanifold 1 Y) (hYd : S.IsDefinableEuclidean Y) {V : Set (Fin d → ℝ)} (hVo : IsOpen V)
    {Φ : (Fin d → ℝ) → 𝔼 n} (hΦ : ∀ w ∈ V, DifferentiableAt ℝ Φ w) (hΦY : ∀ w ∈ V, Φ w ∈ Y)
    {ℓ : (𝔼 n) →L[ℝ] (Fin d → ℝ)} (hℓ : ∀ w ∈ V, ℓ (Φ w) = w) (hdim : dimE Y ≤ d) {w : Fin d → ℝ}
    (hw : w ∈ V) :
    tangentSpace Y (Φ w) = LinearMap.range (fderiv ℝ Φ w : (Fin d → ℝ) →ₗ[ℝ] 𝔼 n) := by
  -- `range DΦ(w) ≤ T_{Φ w} Y`
  have hle : LinearMap.range (fderiv ℝ Φ w : (Fin d → ℝ) →ₗ[ℝ] 𝔼 n) ≤ tangentSpace Y (Φ w) := by
    rintro _ ⟨a, rfl⟩
    have hd := hasDerivAt_line (hΦ w hw) a
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (w + r • a) ∈ Y := by
      have hc : Continuous fun r : ℝ ↦ w + r • a := continuous_const.add (continuous_id.smul continuous_const)
      have : (fun r : ℝ ↦ w + r • a) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
        hc.continuousAt.preimage_mem_nhds (by simpa using hVo.mem_nhds hw)
      filter_upwards [this] with r hr using hΦY _ hr
    have := mem_tangentConeAt_of_hasDerivAt hd hev
    simp only [zero_smul, add_zero] at this
    exact tangentConeAt_subset_tangentSpace _ _ this
  -- `ℓ ∘ DΦ(w) = id`, so `DΦ(w)` is injective
  have hinj : Function.Injective (fderiv ℝ Φ w) := by
    have h1 : HasFDerivAt (fun v ↦ ℓ (Φ v)) (ℓ.comp (fderiv ℝ Φ w)) w :=
      ℓ.hasFDerivAt.comp w (hΦ w hw).hasFDerivAt
    have h2 : HasFDerivAt (fun v ↦ ℓ (Φ v)) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) w :=
      (hasFDerivAt_id w).congr_of_eventuallyEq
        (Filter.mem_of_superset (hVo.mem_nhds hw) fun v hv ↦ hℓ v hv)
    have h3 := h1.unique h2
    intro a b hab
    have ha : ℓ (fderiv ℝ Φ w a) = a := by
      simpa using congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ L a) h3
    have hb : ℓ (fderiv ℝ Φ w b) = b := by
      simpa using congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ L b) h3
    rw [← ha, ← hb, hab]
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ Φ w : (Fin d → ℝ) →ₗ[ℝ] 𝔼 n)) = d := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have hT : (Module.finrank ℝ (tangentSpace Y (Φ w)) : WithBot ℕ) ≤ d :=
    (finrank_tangentSpace_le_dimE hY hYd (hΦY w hw)).trans hdim
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hrank]; exact_mod_cast hT)).symm

/-! ### The wing argument -/

section Wing

variable {S : Real.OMinimalStructure}

/-- Definable choice of a point of `X` near `Φ w` in a bad direction: the "wing" `φ`. -/
theorem exists_wing {n d : ℕ} {X : Set (𝔼 n)} (hX : IsSubmanifold 1 X)
    (hXd : S.IsDefinableEuclidean X) {W : Set (Fin d → ℝ)} (hWd : S.IsDefinable W)
    {Ψ : (Fin d → ℝ) → (Fin n → ℝ)} (hΨ : DefMap S Ψ) {Ξ : (Fin d → ℝ) → (Fin n → ℝ)}
    (hΞ : DefMap S Ξ) {c₀ : ℝ}
    (hbad : ∀ w ∈ W, ∀ ε : ℝ, 0 < ε → ∃ u ∈ X, ‖u - WithLp.toLp 2 (Ψ w)‖ < ε ∧
      c₀ ≤ ‖WithLp.toLp 2 (Ξ w) - tangentProj X u (WithLp.toLp 2 (Ξ w))‖) :
    ∃ φ : (Fin (d + 1) → ℝ) → (Fin n → ℝ), DefMap S φ ∧ ∀ w ∈ W, ∀ t : ℝ, 0 < t →
      WithLp.toLp 2 (φ (Fin.snoc w t)) ∈ X ∧
      ‖WithLp.toLp 2 (φ (Fin.snoc w t)) - WithLp.toLp 2 (Ψ w)‖ < t ∧
      c₀ ≤ ‖WithLp.toLp 2 (Ξ w) -
        tangentProj X (WithLp.toLp 2 (φ (Fin.snoc w t))) (WithLp.toLp 2 (Ξ w))‖ := by
  have hXd' : IsDefinableIn S X := hXd
  have hI : DefMap S (fun z : Fin (d + 1) ⊕ Fin n → ℝ ↦ Fin.init (z ∘ Sum.inl)) :=
    fun i ↦ DefFun.proj (Sum.inl i.castSucc)
  have hR : DefSet S {z : Fin (d + 1) ⊕ Fin n → ℝ |
      (Fin.init (z ∘ Sum.inl) ∈ W ∧ 0 < (z ∘ Sum.inl) (Fin.last d)) →
      (WithLp.toLp 2 (z ∘ Sum.inr) ∈ X ∧
        ‖WithLp.toLp 2 (z ∘ Sum.inr) - WithLp.toLp 2 (Ψ (Fin.init (z ∘ Sum.inl)))‖ <
          (z ∘ Sum.inl) (Fin.last d) ∧
        c₀ ≤ ‖WithLp.toLp 2 (Ξ (Fin.init (z ∘ Sum.inl))) - tangentProj X (WithLp.toLp 2 (z ∘ Sum.inr))
          (WithLp.toLp 2 (Ξ (Fin.init (z ∘ Sum.inl))))‖)} := by
    refine defSet_imp (defSet_and ((defSet_iff_isDefinable.mpr hWd).preimage hI)
      (DefSet.lt_fun (DefFun.const 0) (DefFun.proj (Sum.inl (Fin.last d))))) ?_
    refine defSet_and (hXd'.defSet (DefMap.var Sum.inr)) (defSet_and (DefSet.lt_fun ?_
      (DefFun.proj (Sum.inl (Fin.last d)))) (DefSet.le_fun (DefFun.const c₀) ?_))
    · exact (defFun_norm ((DefMap.var Sum.inr).sub (hΨ.comp hI))).congr fun z ↦ by simp
    · exact (defFun_norm ((hΞ.comp hI).sub
        (defMap_tangentProj hX hXd' (DefMap.var Sum.inr) (hΞ.comp hI)))).congr fun z ↦ by simp
  obtain ⟨φ, hφdef, hφ⟩ := exists_defMap_skolem hR
  refine ⟨φ, hφdef, fun w hw t ht ↦ ?_⟩
  obtain ⟨u, huX, hu1, hu2⟩ := hbad w hw t ht
  have h := hφ (Fin.snoc w t) ⟨u.ofLp, by
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, Fin.init_snoc, Fin.snoc_last,
      WithLp.toLp_ofLp]
    exact fun _ ↦ ⟨huX, hu1, hu2⟩⟩
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, Fin.init_snoc,
    Fin.snoc_last] at h
  exact h ⟨hw, ht⟩

/-- The sign attached to a boolean. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgnB (b : Bool) : |sgnB b| ≤ 1 := by cases b <;> simp [sgnB]

theorem le_sgnB_mul_of_le_abs {c x : ℝ} (h : c ≤ |x|) : ∃ b, c ≤ sgnB b * x := by
  rcases le_abs'.mp h with h | h
  · exact ⟨false, by simp [sgnB]; linarith⟩
  · exact ⟨true, by simp [sgnB, h]⟩

/-- **Core of the bad-set lemma.** Let `Φ = toLp ∘ Ψ` be definable and differentiable on an open
`V ⊇ W`, `W` open, nonempty and definable, and let `a` be a direction such that every `Φ w`, `w ∈ W`, is a
limit of points `u ∈ X` with `dist (DΦ(w) a, T_u X) ≥ c₀ > 0`. This is impossible. -/
theorem false_of_dirBad {n d : ℕ} {X : Set (𝔼 n)} (hX : IsSubmanifold 1 X)
    (hXd : S.IsDefinableEuclidean X) {W : Set (Fin d → ℝ)} (hWo : IsOpen W) (hWne : W.Nonempty)
    (hWd : S.IsDefinable W) {Ψ : (Fin d → ℝ) → (Fin n → ℝ)} (hΨ : DefMap S Ψ)
    (hΨd : ∀ w ∈ W, DifferentiableAt ℝ (fun v ↦ (WithLp.toLp 2 (Ψ v) : 𝔼 n)) w)
    {a : Fin d → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbad : ∀ w ∈ W, ∀ ε : ℝ, 0 < ε → ∃ u ∈ X, ‖u - WithLp.toLp 2 (Ψ w)‖ < ε ∧
      c₀ ≤ ‖fderiv ℝ (fun v ↦ (WithLp.toLp 2 (Ψ v) : 𝔼 n)) w a -
        tangentProj X u (fderiv ℝ (fun v ↦ (WithLp.toLp 2 (Ψ v) : 𝔼 n)) w a)‖) : False := by
  classical
  set Φ : (Fin d → ℝ) → 𝔼 n := fun v ↦ WithLp.toLp 2 (Ψ v) with hΦdef
  -- the derivative `w ↦ DΦ(w) a` on `W`, as a definable map
  have hFΦ : DefMap S (fun z : Fin d ⊕ Fin 1 → ℝ ↦ (Φ (z ∘ Sum.inl + z (Sum.inr 0) • a)).ofLp) :=
    fun b ↦ (hΨ.comp ((DefMap.var Sum.inl).add (DefMap.smul (DefFun.proj (Sum.inr 0))
      (DefMap.const a))) b).congr fun z ↦ by simp [Φ]
  have hΞ := defMap_deriv_ite hFΦ (defSet_iff_isDefinable.mpr hWd)
    (fun w hw ↦ (hasDerivAt_line (hΨd w hw) a).differentiableAt)
  set Ξ : (Fin d → ℝ) → (Fin n → ℝ) := fun w ↦
    (if w ∈ W then deriv (fun r : ℝ ↦ Φ (w + r • a)) 0 else 0 : 𝔼 n).ofLp with hΞdef
  have hΞW : ∀ w ∈ W, WithLp.toLp 2 (Ξ w) = fderiv ℝ Φ w a := fun w hw ↦ by
    simp only [Ξ, hw, ite_true, WithLp.toLp_ofLp]
    exact (hasDerivAt_line (hΨd w hw) a).deriv
  -- the wing
  obtain ⟨φ, hφdef, hφ⟩ := exists_wing (Ξ := Ξ) (c₀ := c₀) hX hXd hWd hΨ hΞ fun w hw ε hε ↦ by
    rw [hΞW w hw]; exact hbad w hw ε hε
  -- generic differentiability of `φ`
  obtain ⟨G, hGo, hGd, hGint, hGdiff⟩ := exists_open_differentiableAt hφdef
  have hφ' : ∀ z ∈ G, DifferentiableAt ℝ (fun x ↦ (WithLp.toLp 2 (φ x) : 𝔼 n)) z := fun z hz ↦
    (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp z (hGdiff z hz)
  have hinit : DefMap S (fun z : Fin (d + 1) → ℝ ↦ Fin.init z) := fun i ↦ DefFun.proj i.castSucc
  set P : Set (Fin (d + 1) → ℝ) := {z | Fin.init z ∈ W ∧ 0 < z (Fin.last d)} with hPdef
  have hPd : DefSet S P :=
    defSet_and ((defSet_iff_isDefinable.mpr hWd).preimage hinit)
      (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _))
  set F' := Gᶜ ∩ P with hF'def
  have hF'd : S.IsDefinable F' := hGd.compl.inter (defSet_iff_isDefinable.mp hPd)
  have hF'dim : dim F' ≤ d := by
    have h1 : dim F' < ((d + 1 : ℕ) : WithBot ℕ) :=
      dim_lt_ambient_iff.mpr (eq_empty_of_subset_empty ((interior_mono inter_subset_left).trans hGint.subset))
    exact dim_le_coe_iff.mpr (dim_lt_coe_iff.mp h1)
  -- the parameters `w` with `(w, 0) ∈ cl F'` form a null set
  set Bad0 : Set (Fin d → ℝ) := {w | (Fin.snoc (α := fun _ ↦ ℝ) w 0 : Fin (d + 1) → ℝ) ∈ closure F'}
  have hBad0d : S.IsDefinable Bad0 :=
    defSet_iff_isDefinable.mp ((defSet_iff_isDefinable.mpr hF'd.closure).preimage
      (defMap_snoc DefMap.id (DefFun.const 0)))
  have hBad0dim : dim Bad0 < d := by
    rcases F'.eq_empty_or_nonempty with h | h
    · have : Bad0 = ∅ := by simp [Bad0, h]
      rw [this, dim_empty]
      exact WithBot.bot_lt_coe d
    · have hcd : S.IsDefinable (closure F' \ F') := hF'd.closure.sdiff hF'd
      have hsub : Bad0 ⊆ Fin.init '' (closure F' \ F') := fun w hw ↦
        ⟨Fin.snoc w 0, ⟨hw, fun h' ↦ lt_irrefl (0 : ℝ) (by simpa using h'.2.2)⟩, Fin.init_snoc _ _⟩
      have hmap : S.IsDefinableMap (closure F' \ F') Fin.init :=
        ⟨hcd, fun i ↦ (IsDefinableFun.proj (IsDefinable.univ S _) i.castSucc).mono hcd
          (subset_univ _)⟩
      calc dim Bad0 ≤ dim (Fin.init '' (closure F' \ F')) := dim_mono hsub
        _ ≤ dim (closure F' \ F') := dim_image_le hmap
        _ < dim F' := dim_closure_diff_lt hF'd h
        _ ≤ d := hF'dim
  have hvol : volume (W \ Bad0) ≠ 0 := by
    rw [measure_sdiff_null ((dim_lt_ambient_iff_volume hBad0d).mp hBad0dim)]
    exact hWo.measure_ne_zero volume hWne
  -- the derivative `Γ` along `a` of `g = φ - Φ`
  set â : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) a 0
  set Ω : Set (Fin (d + 1) → ℝ) := G ∩ P with hΩdef
  set Fg : (Fin (d + 1) → ℝ) → ℝ → 𝔼 n := fun z r ↦
    WithLp.toLp 2 (φ (z + r • â)) - Φ (Fin.init z + r • a) with hFgdef
  have hFgd : ∀ z ∈ Ω, HasDerivAt (Fg z)
      (fderiv ℝ (fun x ↦ (WithLp.toLp 2 (φ x) : 𝔼 n)) z â - fderiv ℝ Φ (Fin.init z) a) 0 := by
    intro z hz
    have h1 := hasDerivAt_line (hφ' z hz.1) â
    have h2 := hasDerivAt_line (hΨd _ hz.2.1) a
    exact h1.sub h2
  have hFgdef' : DefMap S (fun y : Fin (d + 1) ⊕ Fin 1 → ℝ ↦
      (Fg (y ∘ Sum.inl) (y (Sum.inr 0))).ofLp) := by
    have h1 := hφdef.comp ((DefMap.var (S := S) (Sum.inl : Fin (d + 1) → Fin (d + 1) ⊕ Fin 1)).add
      (DefMap.smul (DefFun.proj (Sum.inr (0 : Fin 1))) (DefMap.const â)))
    have h2 := hΨ.comp ((DefMap.var (S := S)
      ((Sum.inl : Fin (d + 1) → Fin (d + 1) ⊕ Fin 1) ∘ Fin.castSucc)).add
      (DefMap.smul (DefFun.proj (Sum.inr (0 : Fin 1))) (DefMap.const a)))
    exact fun b ↦ ((h1.sub h2) b).congr fun y ↦ by simp [Fg, Φ, Function.comp_def]; rfl
  obtain ⟨Γ, hΓ, hΓΩ⟩ : ∃ Γ : (Fin (d + 1) → ℝ) → (Fin n → ℝ), DefMap S Γ ∧ ∀ z ∈ Ω,
      WithLp.toLp 2 (Γ z) =
        fderiv ℝ (fun x ↦ (WithLp.toLp 2 (φ x) : 𝔼 n)) z â - fderiv ℝ Φ (Fin.init z) a :=
    ⟨_, defMap_deriv_ite (Ω := Ω) hFgdef' (defSet_and (defSet_iff_isDefinable.mpr hGd) hPd)
      fun z hz ↦ (hFgd z hz).differentiableAt, fun z hz ↦ by
        simp only [hz, ite_true, WithLp.toLp_ofLp]
        exact (hFgd z hz).deriv⟩
  have hsnocΩ : ∀ w ∈ W, ∀ t : ℝ, 0 < t → Fin.snoc (α := fun _ ↦ ℝ) w t ∈ G →
      (Fin.snoc (α := fun _ ↦ ℝ) w t : Fin (d + 1) → ℝ) ∈ Ω := fun w hw t ht hG ↦
    ⟨hG, by simpa using hw, by simpa using ht⟩
  -- key estimate: `‖Γ (w, t)‖ ≥ c₀`, because the derivative of `φ` along `a` is tangent to `X`
  have hkey : ∀ w ∈ W, ∀ t : ℝ, 0 < t → Fin.snoc (α := fun _ ↦ ℝ) w t ∈ G →
      c₀ ≤ ‖(WithLp.toLp 2 (Γ (Fin.snoc w t)) : 𝔼 n)‖ := by
    intro w hw t ht hG
    rw [hΓΩ _ (hsnocΩ w hw t ht hG), Fin.init_snoc, ← hΞW w hw]
    have hδ : fderiv ℝ (fun x ↦ (WithLp.toLp 2 (φ x) : 𝔼 n)) (Fin.snoc w t) â ∈
        tangentSpace X (WithLp.toLp 2 (φ (Fin.snoc w t))) := by
      have hd := hasDerivAt_line (hφ' _ hG) â
      have hev : ∀ᶠ r in 𝓝 (0 : ℝ),
          (WithLp.toLp 2 (φ ((Fin.snoc w t : Fin (d + 1) → ℝ) + r • â)) : 𝔼 n) ∈ X := by
        have hc : Continuous fun r : ℝ ↦ w + r • a :=
          continuous_const.add (continuous_id.smul continuous_const)
        have : (fun r : ℝ ↦ w + r • a) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
          hc.continuousAt.preimage_mem_nhds (by simpa using hWo.mem_nhds hw)
        filter_upwards [this] with r hr
        rw [snoc_add_smul_snoc]
        exact (hφ _ hr t ht).1
      have := mem_tangentConeAt_of_hasDerivAt hd hev
      simp only [zero_smul, add_zero] at this
      exact tangentConeAt_subset_tangentSpace _ _ this
    have h1 := (hφ w hw t ht).2.2
    rw [tangentProj_of_mem (hφ w hw t ht).1] at h1
    calc c₀ ≤ _ := h1
      _ ≤ _ := norm_sub_starProjection_le _ _ hδ
      _ = _ := norm_sub_rev _ _
  -- second cover: a coordinate of `Γ` has a constant sign for small `t`, uniformly on an open set
  set c₁ := c₀ / (n + 1) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set A' : Fin n × Bool × ℕ → Set (Fin d → ℝ) := fun i ↦ {w | w ∈ W ∧ ∀ t : ℝ, 0 < t →
    t < 1 / ((i.2.2 : ℝ) + 1) → Fin.snoc (α := fun _ ↦ ℝ) w t ∈ G ∧
      c₁ ≤ sgnB i.2.1 * Γ (Fin.snoc w t) i.1} with hA'def
  have hA'd : ∀ i, S.IsDefinable (A' i) := by
    rintro ⟨k, b, m⟩
    have hs := defMap_snoc (S := S) (DefMap.var (Sum.inl : Fin d → Fin d ⊕ Fin 1))
      (DefFun.proj (Sum.inr (0 : Fin 1)))
    refine defSet_iff_isDefinable.mp (defSet_and (defSet_iff_isDefinable.mpr hWd)
      (defSet_forall_real (defSet_imp (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _))
        (defSet_imp (DefSet.lt_fun (DefFun.proj _) (DefFun.const _))
          (defSet_and ((defSet_iff_isDefinable.mpr hGd).preimage hs)
            (DefSet.le_fun (DefFun.const _) ((DefFun.const _).mul ((hΓ k).comp hs))))))))
  have hcov : W \ Bad0 ⊆ ⋃ i, A' i := by
    rintro w ⟨hw, hwB⟩
    have hρ : ∃ ρ > 0, ∀ t : ℝ, 0 < t → t < ρ → Fin.snoc (α := fun _ ↦ ℝ) w t ∈ G := by
      have hwB' : ¬ ∀ ε > 0, ∃ b ∈ F', dist (Fin.snoc (α := fun _ ↦ ℝ) w 0 : Fin (d + 1) → ℝ) b < ε :=
        fun h ↦ hwB (Metric.mem_closure_iff.mpr h)
      push Not at hwB'
      obtain ⟨ρ, hρ, hρF⟩ := hwB'
      refine ⟨ρ, hρ, fun t ht0 htρ ↦ ?_⟩
      by_contra hG
      have hF : (Fin.snoc (α := fun _ ↦ ℝ) w t : Fin (d + 1) → ℝ) ∈ F' :=
        ⟨hG, by simpa using hw, by simpa using ht0⟩
      have h1 := hρF _ hF
      have h2 := norm_snoc_sub_snoc_le w 0 t
      rw [← dist_eq_norm, zero_sub, abs_neg, abs_of_pos ht0] at h2
      linarith
    obtain ⟨ρ, hρ, hρG⟩ := hρ
    set Aset : Fin n × Bool → Set ℝ := fun i ↦ {t | c₁ ≤ sgnB i.2 * Γ (Fin.snoc w t) i.1}
    have hAset : ∀ i, DefSet₁ S (Aset i) := fun i ↦
      DefSet.le_fun (DefFun.const _) ((DefFun.const _).mul
        ((hΓ i.1).comp (defMap_snoc (DefMap.const w) (DefFun.proj (0 : Fin 1)))))
    have hcovA : Ioo 0 ρ ⊆ ⋃ i, Aset i := by
      rintro t ⟨ht0, htρ⟩
      have h1 := hkey w hw t ht0 (hρG t ht0 htρ)
      obtain ⟨k, hk⟩ := exists_le_abs_apply hc₀ h1
      obtain ⟨b, hb⟩ := le_sgnB_mul_of_le_abs hk
      exact mem_iUnion.mpr ⟨(k, b), by simpa [Aset] using hb⟩
    obtain ⟨⟨k, b⟩, τ', hτ', hsub⟩ := exists_germ_subset hAset hρ hcovA
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hρ hτ')
    refine mem_iUnion.mpr ⟨(k, b, m), hw, fun t ht0 htm ↦ ⟨hρG t ht0 ?_, hsub ⟨ht0, ?_⟩⟩⟩
    · exact htm.trans (hm.trans_le (min_le_left _ _))
    · exact htm.trans (hm.trans_le (min_le_right _ _))
  obtain ⟨⟨k, b, m⟩, hne⟩ := exists_interior_nonempty_of_cover hvol hA'd hcov
  -- the mean value contradiction
  refine false_of_wing (W := interior (A' (k, b, m))) isOpen_interior hne (a := a)
    (g := fun w t ↦ WithLp.toLp 2 (φ (Fin.snoc w t)) - Φ w) (k := k) (σ := sgnB b) (c := c₁)
    (τ := 1 / ((m : ℝ) + 1)) hc₁0 (by positivity) (abs_sgnB b) ?_ ?_
  · intro w hw t ht0 htm
    obtain ⟨hwW, hwA⟩ := interior_subset hw
    obtain ⟨hG, hle⟩ := hwA t ht0 htm
    have hzΩ := hsnocΩ w hwW t ht0 hG
    refine ⟨sgnB b * Γ (Fin.snoc w t) k, hle, ?_⟩
    have hd := hFgd _ hzΩ
    rw [← hΓΩ _ hzΩ] at hd
    have hd' : HasDerivAt (fun r ↦ (Fg (Fin.snoc w t) r) k) (Γ (Fin.snoc w t) k) 0 := by
      have := (EuclideanSpace.proj k : (𝔼 n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
      exact this
    refine (hd'.const_mul (sgnB b)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    simp only [Fg, â, snoc_add_smul_snoc, Fin.init_snoc]
  · intro w hw t ht
    exact (hφ w (interior_subset hw).1 t ht).2.1.le

end Wing

/-! ### A bad cell of full dimension is impossible -/

section Cell

variable {S : Real.OMinimalStructure}

/-- A `C¹` cell `C` of dimension `≥ dim Y` cannot consist of Whitney-(a) bad points. -/
theorem false_of_isSmoothCell_subset_whitneyBad {n : ℕ} {X Y : Set (𝔼 n)} (hX : IsSubmanifold 1 X)
    (hXd : S.IsDefinableEuclidean X) (hY : IsSubmanifold 1 Y) (hYd : S.IsDefinableEuclidean Y)
    {τ : CellType n} {C : Set (Fin n → ℝ)} (hC : S.IsSmoothCell 1 τ C)
    (hCB : ∀ x ∈ C, WithLp.toLp 2 x ∈ whitneyBad X Y) (hdim : dimE Y ≤ τ.dim) : False := by
  classical
  have hXd' : IsDefinableIn S X := hXd
  obtain ⟨hVo, Ψ₀, hΨdef, hΨcd, hΨin, -⟩ := hC.exists_param
  set V := τ.openProj '' C with hVdef
  have hVne : V.Nonempty := hC.nonempty.image _
  have hVd : S.IsDefinable V := hΨdef.1
  set Ψ : (Fin τ.dim → ℝ) → (Fin n → ℝ) := fun w ↦ if w ∈ V then Ψ₀ w else 0 with hΨ_def
  have hΨ : DefMap S Ψ := fun i ↦ (defFun_extend (hΨdef.2 i)).congr fun w ↦ by
    by_cases hw : w ∈ V <;> simp [Ψ, hw]
  set Φ : (Fin τ.dim → ℝ) → 𝔼 n := fun v ↦ WithLp.toLp 2 (Ψ v) with hΦdef
  have hΦV : ∀ w ∈ V, Φ w = WithLp.toLp 2 (Ψ₀ w) := fun w hw ↦ by simp [Φ, Ψ, hw]
  have hΦd : ∀ w ∈ V, DifferentiableAt ℝ Φ w := by
    intro w hw
    have h1 : DifferentiableAt ℝ Ψ₀ w :=
      (hΨcd.differentiableOn (by norm_num)).differentiableAt (hVo.mem_nhds hw)
    have h2 : DifferentiableAt ℝ (fun v ↦ (WithLp.toLp 2 (Ψ₀ v) : 𝔼 n)) w :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp w h1
    exact h2.congr_of_eventuallyEq
      (Filter.mem_of_superset (hVo.mem_nhds hw) fun v hv ↦ hΦV v hv)
  have hΦB : ∀ w ∈ V, Φ w ∈ whitneyBad X Y := fun w hw ↦ by
    rw [hΦV w hw]; exact hCB _ (hΨin w hw).1
  have hΦY : ∀ w ∈ V, Φ w ∈ Y := fun w hw ↦ (hΦB w hw).1
  have hℓ : ∀ w ∈ V, cellProjL τ (Φ w) = w := fun w hw ↦ by
    rw [hΦV w hw, cellProjL_apply]; exact (hΨin w hw).2
  have hT := fun w (hw : w ∈ V) ↦ tangentSpace_eq_range hY hYd hVo hΦd hΦY hℓ hdim hw
  -- the derivatives `w ↦ DΦ(w) a` are definable
  have hΞex : ∀ a : Fin τ.dim → ℝ, ∃ Ξ : (Fin τ.dim → ℝ) → (Fin n → ℝ), DefMap S Ξ ∧
      ∀ w ∈ V, WithLp.toLp 2 (Ξ w) = fderiv ℝ Φ w a := by
    intro a
    have hF : DefMap S (fun z : Fin τ.dim ⊕ Fin 1 → ℝ ↦
        (Φ (z ∘ Sum.inl + z (Sum.inr 0) • a)).ofLp) :=
      fun b ↦ (hΨ.comp ((DefMap.var Sum.inl).add (DefMap.smul (DefFun.proj (Sum.inr 0))
        (DefMap.const a))) b).congr fun z ↦ by simp [Φ]
    exact ⟨_, defMap_deriv_ite (Ω := V) hF (defSet_iff_isDefinable.mpr hVd)
      (fun w hw ↦ (hasDerivAt_line (hΦd w hw) a).differentiableAt), fun w hw ↦ by
        simp only [hw, ite_true, WithLp.toLp_ofLp]
        exact (hasDerivAt_line (hΦd w hw) a).deriv⟩
  choose Ξ hΞd hΞV using hΞex
  -- first cover: a rational direction and a rational gap
  set A : (Fin τ.dim → ℚ) × ℕ → Set (Fin τ.dim → ℝ) := fun i ↦ {w | w ∈ V ∧ ∀ ε : ℝ, 0 < ε →
    ∃ u : 𝔼 n, u ∈ X ∧ ‖u - Φ w‖ < ε ∧ 1 / ((i.2 : ℝ) + 1) ≤
      ‖WithLp.toLp 2 (Ξ (fun j ↦ (i.1 j : ℝ)) w) -
        tangentProj X u (WithLp.toLp 2 (Ξ (fun j ↦ (i.1 j : ℝ)) w))‖} with hAdef
  have hAd : ∀ i, S.IsDefinable (A i) := by
    rintro ⟨q, m⟩
    have hΞq := hΞd (fun j ↦ (q j : ℝ))
    refine defSet_iff_isDefinable.mp (defSet_and (defSet_iff_isDefinable.mpr hVd) ?_)
    refine defSet_forall_real (defSet_imp (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
    refine defSet_exists_vec (defSet_and (hXd'.defSet (DefMap.var Sum.inr)) ?_)
    refine defSet_and (DefSet.lt_fun ?_ (DefFun.proj _)) (DefSet.le_fun (DefFun.const _) ?_)
    · exact (defFun_norm ((DefMap.var Sum.inr).sub
        (hΨ.comp (DefMap.var (Sum.inl ∘ Sum.inl))))).congr fun z ↦ by
          simp [Φ, Function.comp_def]
    · have h1 := hΞq.comp (DefMap.var (S := S)
        (Sum.inl ∘ Sum.inl : Fin τ.dim → (Fin τ.dim ⊕ Fin 1) ⊕ Fin n))
      exact (defFun_norm (h1.sub (defMap_tangentProj hX hXd' (DefMap.var Sum.inr) h1))).congr
        fun z ↦ by simp [Function.comp_def]
  have hcov : V ⊆ ⋃ i, A i := by
    intro w hw
    obtain ⟨-, v, ⟨-, hv⟩, η, hη, hvu⟩ := (mem_whitneyBad_iff _).mp (hΦB w hw)
    rw [hT w hw] at hv
    obtain ⟨a', rfl⟩ := hv
    set L := fderiv ℝ Φ w
    set δ := η / (3 * (‖L‖ + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hq : ∀ j, ∃ q : ℚ, |(q : ℝ) - a' j| < δ := fun j ↦ by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show a' j - δ < a' j + δ by linarith)
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq
    have hqa : ‖(fun j ↦ (q j : ℝ)) - a'‖ ≤ δ :=
      (pi_norm_le_iff_of_nonneg hδ.le).mpr fun j ↦ by
        simpa [Real.norm_eq_abs] using (hq j).le
    have hLq : ‖L (fun j ↦ (q j : ℝ)) - L a'‖ ≤ η / 3 := by
      rw [← map_sub]
      calc ‖L ((fun j ↦ (q j : ℝ)) - a')‖ ≤ ‖L‖ * ‖(fun j ↦ (q j : ℝ)) - a'‖ := L.le_opNorm _
        _ ≤ ‖L‖ * δ := mul_le_mul_of_nonneg_left hqa (norm_nonneg _)
        _ ≤ η / 3 := by
          rw [hδdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg L]
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 3 by positivity)
    refine mem_iUnion.mpr ⟨(q, m), hw, fun ε hε ↦ ?_⟩
    obtain ⟨u, hu, hud, hun⟩ := hvu ε hε
    refine ⟨u, hu, hud, ?_⟩
    rw [hΞV _ w hw, tangentProj_of_mem hu]
    rw [tangentProj_of_mem hu] at hun
    have h1 := norm_sub_starProjection_sub_le (tangentSpace X u) (L (fun j ↦ (q j : ℝ))) (L a')
    rw [norm_sub_rev] at hLq
    simp only [ContinuousLinearMap.coe_coe] at hun ⊢
    linarith
  obtain ⟨⟨q, m⟩, hne⟩ := exists_interior_nonempty_of_cover (hVo.measure_ne_zero volume hVne) hAd hcov
  refine false_of_dirBad hX hXd isOpen_interior hne (hAd _).interior hΨ
    (fun w hw ↦ hΦd w (interior_subset hw).1) (a := fun j ↦ (q j : ℝ))
    (c₀ := 1 / ((m : ℝ) + 1)) (by positivity) fun w hw ε hε ↦ ?_
  obtain ⟨hwV, h⟩ := interior_subset hw
  obtain ⟨u, hu, h1, h2⟩ := h ε hε
  rw [hΞV _ w hwV] at h2
  exact ⟨u, hu, h1, h2⟩

end Cell

/-! ### The bad-set lemma -/

/-- **Dimension of the Whitney (a) bad set**: for definable `C¹` submanifolds `X`, `Y ≠ ∅` of `ℝⁿ`, the set
of points of `Y` where `(X, Y)` is not Whitney-(a) regular has dimension `< dim Y`. (No frontier condition
`Y ⊆ cl X \ X` is needed: away from `cl X` the condition is empty.) -/
theorem dimE_whitneyBad_lt {S : Real.OMinimalStructure} {n : ℕ} {X Y : Set (𝔼 n)}
    (hXd : S.IsDefinableEuclidean X) (hYd : S.IsDefinableEuclidean Y) (hX : IsSubmanifold 1 X)
    (hY : IsSubmanifold 1 Y) (hYne : Y.Nonempty) : dimE (whitneyBad X Y) < dimE Y := by
  classical
  have hBd := isDefinableEuclidean_whitneyBad hXd hYd hX hY
  by_contra hge
  have hBeq : dimE (whitneyBad X Y) = dimE Y :=
    le_antisymm (dimE_mono fun y hy ↦ hy.1) (not_lt.mp hge)
  set B' : Set (Fin n → ℝ) := {x | WithLp.toLp 2 x ∈ whitneyBad X Y} with hB'def
  have hB'd : S.IsDefinable B' := hBd
  obtain ⟨𝒟, ⟨hcell, -, hcov⟩, hadapt⟩ :=
    exists_cellPartition_smooth (D := S) (k := 1) (by norm_num) {B'} (by simpa using hB'd)
  have hcovB : B' = ⋃ C ∈ 𝒟.filter (· ⊆ B'), C :=
    eq_biUnion_cells_of_adapted hcov fun C hC ↦ hadapt C hC B' (Finset.mem_singleton_self _)
  have hsup : dimE Y = (𝒟.filter (· ⊆ B')).sup fun C ↦ dim C := by
    rw [← hBeq]
    show dim B' = _
    conv_lhs => rw [hcovB]
    exact dim_biUnion_finset _ fun C hC ↦ (hcell C (Finset.mem_filter.mp hC).1).choose_spec.isDefinable
  have hne : (𝒟.filter (· ⊆ B')).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sup_empty] at hsup
    exact hYne.ne_empty (dimE_eq_bot_iff.mp hsup)
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_sup _ hne fun C ↦ dim C
  obtain ⟨τ, hτ⟩ := hcell C (Finset.mem_filter.mp hC).1
  refine false_of_isSmoothCell_subset_whitneyBad hX hXd hY hYd hτ
    (fun x hx ↦ (Finset.mem_filter.mp hC).2 hx) ?_
  rw [hsup, hCeq, dim_isSmoothCell le_rfl hτ]

/-- **Whitney (a) bad-set lemma** (Kurdyka–Raby, Loi; van den Dries–Miller, *Geometric categories and
o-minimal structures*, 4.8), for every o-minimal structure: for definable `C¹` submanifolds `X`, `Y` of
`ℝⁿ` with `∅ ≠ Y ⊆ cl X \ X`, the set of points of `Y` where `(X, Y)` is not Whitney-(a) regular is
definable of dimension `< dim Y`. -/
theorem whitneyBadSetLemma (S : Real.OMinimalStructure) : WhitneyBadSetLemma S :=
  fun _ _ _ hXd hYd hX hY _ hYne ↦
    ⟨isDefinableEuclidean_whitneyBad hXd hYd hX hY, dimE_whitneyBad_lt hXd hYd hX hY hYne⟩

end SVaiterLib.OMinimal
