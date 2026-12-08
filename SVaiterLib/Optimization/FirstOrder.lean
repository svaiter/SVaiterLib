import SVaiterLib.Optimization.Sign

/-!
# First-order optimality conditions for `½ xᵀQx − bᵀx + λ‖Bx‖₁` on a subspace

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

For `Q` positive semidefinite, `λ ≥ 0` and a
submodule `V`, a point `x ∈ V` minimizes `F x = ½ xᵀQx − b ⬝ᵥ x + λ ‖B x‖₁` over `V` iff there is a subgradient
`u` of `‖·‖₁` at `B x` (`‖u‖∞ ≤ 1`, `u = sign (B x)` on the support of `B x`) with
`Q x − b + λ Bᵀ u ⊥ V` (`isMinOn_iff_exists_subgrad`).

## Proof route

* "⇐": exact expansion of `F (x + h) − F x` (`quadL1_add_sub`) and the `ℓ¹` subgradient inequality
  (`SVaiterLib.Optimization.Sign`).
* "⇒": (1) one-sided directional derivative: the quadratic bound `abs_add_le_sign` gives
  `0 ≤ F (x + t h) − F x ≤ t L(h) + t² K(h)` for `t ∈ (0, 1]`, hence `L(h) ≥ 0` on `V`
  (`directional_nonneg`), with `L(h) = (Qx − b) ⬝ᵥ h + λ (sign(Bx) ⬝ᵥ Bh + ∑_{(Bx)_i = 0} |(Bh)_i|)`.
  (2) Instead of a Hahn–Banach separation, a projection argument in finite
  dimension (`exists_box_of_nonneg`): minimize the continuous function `w ↦ ‖c + λ Bᵀ w‖₂²` over the compact
  convex box `{‖w‖∞ ≤ 1, w = 0 off P}`; the variational inequality at a minimizer `w*` and the hypothesis
  applied to `−r`, `r = c + λ Bᵀ w*`, give `r ⬝ᵥ r ≤ 0`. The subspace `V` is handled by writing it as the range
  of a matrix `M` (`exists_matrix_range`) and applying (2) to `Mᵀ c`, `B M`.

-/

open scoped Matrix
open Matrix

namespace SVaiterLib

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The objective `F x = ½ xᵀQx − b ⬝ᵥ x + λ ‖B x‖₁`. -/
noncomputable def quadL1 (Q : Matrix ι ι ℝ) (b : ι → ℝ) (B : Matrix κ ι ℝ) (lam : ℝ) (x : ι → ℝ) : ℝ :=
  1 / 2 * (x ⬝ᵥ Q *ᵥ x) - b ⬝ᵥ x + lam * l1 (B *ᵥ x)

/-! ### Elementary lemmas -/

section Elementary

/-- If `0 ≤ t a + t² b` for all `t ∈ (0, 1]`, then `0 ≤ a`. -/
theorem nonneg_of_forall_mul_add_sq {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * a + t ^ 2 * b) :
    0 ≤ a := by
  by_contra ha'
  have ha : a < 0 := not_le.1 ha'
  set t := -a / (-a + |b| + 1) with ht
  have hden : 0 < -a + |b| + 1 := by linarith [abs_nonneg b]
  have htpos : 0 < t := div_pos (by linarith) hden
  have htle : t ≤ 1 := by rw [div_le_one hden]; linarith [abs_nonneg b]
  have key : t * |b| < -a := by
    rw [ht, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [abs_nonneg b]
  have h1 := h t htpos htle
  have h2 : t ^ 2 * b ≤ t * (t * |b|) := by
    rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg t)
  nlinarith

/-- `(Mᵀ v) ⬝ᵥ z = v ⬝ᵥ (M z)`. -/
theorem transpose_mulVec_dotProduct (M : Matrix κ ι ℝ) (v : κ → ℝ) (z : ι → ℝ) :
    (Mᵀ *ᵥ v) ⬝ᵥ z = v ⬝ᵥ (M *ᵥ z) := by
  rw [mulVec_transpose, dotProduct_mulVec]

/-- Every submodule of `ι → ℝ` is the range of a square matrix. -/
theorem exists_matrix_range (V : Submodule ℝ (ι → ℝ)) :
    ∃ M : Matrix ι ι ℝ, (∀ z, M *ᵥ z ∈ V) ∧ ∀ h ∈ V, ∃ z, M *ᵥ z = h := by
  classical
  obtain ⟨W, hW⟩ := exists_isCompl V
  refine ⟨LinearMap.toMatrix' (V.subtype ∘ₗ V.projectionOnto W hW), fun z => ?_, fun h hh => ⟨h, ?_⟩⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (V.projectionOnto W hW z).2
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_left hW ⟨h, hh⟩]
    rfl

/-- The quadratic part for a symmetric `Q`: `(x+h)ᵀQ(x+h) = xᵀQx + 2 (Qx) ⬝ᵥ h + hᵀQh`. -/
theorem dotProduct_mulVec_add_of_symm {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (x h : ι → ℝ) :
    (x + h) ⬝ᵥ Q *ᵥ (x + h) = x ⬝ᵥ Q *ᵥ x + 2 * ((Q *ᵥ x) ⬝ᵥ h) + h ⬝ᵥ Q *ᵥ h := by
  have e : h ⬝ᵥ Q *ᵥ x = (Q *ᵥ x) ⬝ᵥ h := dotProduct_comm _ _
  have e2 : x ⬝ᵥ Q *ᵥ h = (Q *ᵥ x) ⬝ᵥ h := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, e, e2]
  ring

omit [Fintype ι] in
theorem transpose_eq_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) : Qᵀ = Q := by
  have := hQ.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

theorem dotProduct_mulVec_nonneg_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (h : ι → ℝ) :
    0 ≤ h ⬝ᵥ Q *ᵥ h := by
  simpa using hQ.dotProduct_mulVec_nonneg h

/-- Exact expansion `F (x + h) = F x + (Qx − b) ⬝ᵥ h + ½ hᵀQh + λ (‖Bx + Bh‖₁ − ‖Bx‖₁)` (`Q` symmetric). -/
theorem quadL1_add {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (b : ι → ℝ) (B : Matrix κ ι ℝ) (lam : ℝ)
    (x h : ι → ℝ) :
    quadL1 Q b B lam (x + h) = quadL1 Q b B lam x + (Q *ᵥ x - b) ⬝ᵥ h + 1 / 2 * (h ⬝ᵥ Q *ᵥ h) +
      lam * (l1 (B *ᵥ x + B *ᵥ h) - l1 (B *ᵥ x)) := by
  rw [quadL1, quadL1, dotProduct_mulVec_add_of_symm hQ, dotProduct_add, mulVec_add, sub_dotProduct]
  ring

end Elementary

/-! ### The direction "⇐" -/

/-- First-order conditions are sufficient (`λ ≥ 0`, `Q` positive semidefinite). -/
theorem le_of_exists_subgrad {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (b : ι → ℝ) (B : Matrix κ ι ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (V : Submodule ℝ (ι → ℝ)) {x : ι → ℝ} (hx : x ∈ V) (u : κ → ℝ)
    (hu : ‖u‖ ≤ 1) (hus : ∀ i, (B *ᵥ x) i ≠ 0 → u i = SignType.sign ((B *ᵥ x) i))
    (hst : ∀ h ∈ V, (Q *ᵥ x - b + lam • (Bᵀ *ᵥ u)) ⬝ᵥ h = 0) {z : ι → ℝ} (hz : z ∈ V) :
    quadL1 Q b B lam x ≤ quadL1 Q b B lam z := by
  have hzx : z = x + (z - x) := by abel
  have hmem : z - x ∈ V := V.sub_mem hz hx
  rw [hzx, quadL1_add (transpose_eq_of_posSemidef hQ)]
  have h1 := hst _ hmem
  rw [add_dotProduct, smul_dotProduct, transpose_mulVec_dotProduct, smul_eq_mul] at h1
  have h2 := l1_add_ge_of_subgrad hu hus (B *ᵥ (z - x))
  have h3 := dotProduct_mulVec_nonneg_of_posSemidef hQ (z - x)
  have h4 := mul_le_mul_of_nonneg_left h2 hlam
  nlinarith

/-! ### The direction "⇒" -/

/-- Step 1 (directional derivative): at a minimizer `x` of `F` on `V`, for every `h ∈ V`,
`0 ≤ (Qx − b) ⬝ᵥ h + λ (sign(Bx) ⬝ᵥ Bh + ∑_{(Bx)_i = 0} |(Bh)_i|)`. -/
theorem directional_nonneg {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (b : ι → ℝ) (B : Matrix κ ι ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (V : Submodule ℝ (ι → ℝ)) {x : ι → ℝ} (hx : x ∈ V)
    (hmin : ∀ z ∈ V, quadL1 Q b B lam x ≤ quadL1 Q b B lam z) {h : ι → ℝ} (hh : h ∈ V) :
    0 ≤ (Q *ᵥ x - b) ⬝ᵥ h + lam * ((fun i => (SignType.sign ((B *ᵥ x) i) : ℝ)) ⬝ᵥ (B *ᵥ h) +
      ∑ i, if (B *ᵥ x) i = 0 then |(B *ᵥ h) i| else 0) := by
  set K := ∑ i, if (B *ᵥ x) i = 0 then (0 : ℝ) else 2 * (B *ᵥ h) i ^ 2 / |(B *ᵥ x) i|
  apply nonneg_of_forall_mul_add_sq (b := 1 / 2 * (h ⬝ᵥ Q *ᵥ h) + lam * K)
  intro t ht _
  have hmem : x + t • h ∈ V := V.add_mem hx (V.smul_mem t hh)
  have h0 := hmin _ hmem
  rw [quadL1_add (transpose_eq_of_posSemidef hQ)] at h0
  have hl := l1_add_smul_le (B *ᵥ x) (B *ᵥ h) ht.le
  rw [← mulVec_smul] at hl
  have e1 : (Q *ᵥ x - b) ⬝ᵥ (t • h) = t * ((Q *ᵥ x - b) ⬝ᵥ h) := by rw [dotProduct_smul, smul_eq_mul]
  have e2 : (t • h) ⬝ᵥ Q *ᵥ (t • h) = t ^ 2 * (h ⬝ᵥ Q *ᵥ h) := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [e1, e2] at h0
  have h4 := mul_le_mul_of_nonneg_left hl hlam
  nlinarith

/-- Step 2 (finite-dimensional duality, the `V = ⊤` case): if
`0 ≤ c ⬝ᵥ z + λ ∑_{P i} |(B z)_i|` for all `z`, there is `w` with `‖w‖∞ ≤ 1`, `w = 0` off `P` and
`c + λ Bᵀ w = 0` (any real `λ`; for `λ < 0` the hypothesis forces `c = 0`). -/
theorem exists_box_of_nonneg (c : ι → ℝ) (B : Matrix κ ι ℝ) (lam : ℝ) (P : κ → Prop)
    [DecidablePred P] (h : ∀ z, 0 ≤ c ⬝ᵥ z + lam * ∑ i, if P i then |(B *ᵥ z) i| else 0) :
    ∃ w : κ → ℝ, ‖w‖ ≤ 1 ∧ (∀ i, ¬ P i → w i = 0) ∧ c + lam • (Bᵀ *ᵥ w) = 0 := by
  set W : Set (κ → ℝ) := Metric.closedBall 0 1 ∩ {w | ∀ i, ¬ P i → w i = 0} with hW
  have hWc : IsCompact W := by
    refine (isCompact_closedBall 0 1).inter_right ?_
    have : {w : κ → ℝ | ∀ i, ¬ P i → w i = 0} = ⋂ i ∈ {i | ¬ P i}, {w | w i = 0} := by
      ext w; simp
    rw [this]
    exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
  have hW0 : (0 : κ → ℝ) ∈ W := ⟨Metric.mem_closedBall_self zero_le_one, fun _ _ => rfl⟩
  let Ψ : (κ → ℝ) → ℝ := fun w => (c + lam • (Bᵀ *ᵥ w)) ⬝ᵥ (c + lam • (Bᵀ *ᵥ w))
  have hΨ : Continuous Ψ := by
    have : Continuous fun w : κ → ℝ => c + lam • (Bᵀ *ᵥ w) :=
      continuous_const.add ((Continuous.matrix_mulVec continuous_const continuous_id).const_smul lam)
    exact this.dotProduct this
  obtain ⟨ws, hws, hmin⟩ := hWc.exists_isMinOn ⟨0, hW0⟩ hΨ.continuousOn
  have hwsn : ‖ws‖ ≤ 1 := by simpa using hws.1
  refine ⟨ws, hwsn, hws.2, ?_⟩
  set r := c + lam • (Bᵀ *ᵥ ws) with hr
  -- variational inequality: `0 ≤ λ (B r) ⬝ᵥ (w − ws)` for `w ∈ W`
  have hvar : ∀ w ∈ W, 0 ≤ lam * ((B *ᵥ r) ⬝ᵥ (w - ws)) := by
    intro w hw
    have := nonneg_of_forall_mul_add_sq (a := 2 * (lam * ((B *ᵥ r) ⬝ᵥ (w - ws))))
      (b := lam ^ 2 * ((Bᵀ *ᵥ (w - ws)) ⬝ᵥ (Bᵀ *ᵥ (w - ws)))) (fun t ht ht1 => by
        have hmem : ws + t • (w - ws) ∈ W := by
          refine ⟨?_, fun i hi => by simp [hws.2 i hi, hw.2 i hi]⟩
          have e : ws + t • (w - ws) = (1 - t) • ws + t • w := by module
          rw [e]
          exact (convex_closedBall (0 : κ → ℝ) 1) hws.1 hw.1 (by linarith) ht.le (by ring)
        have hle : Ψ ws ≤ Ψ (ws + t • (w - ws)) := hmin hmem
        have e : c + lam • (Bᵀ *ᵥ (ws + t • (w - ws))) = r + (t * lam) • (Bᵀ *ᵥ (w - ws)) := by
          rw [hr, mulVec_add, mulVec_smul]; module
        simp only [Ψ, e, ← hr] at hle
        set v := Bᵀ *ᵥ (w - ws)
        have hv : r ⬝ᵥ v = (B *ᵥ r) ⬝ᵥ (w - ws) := by
          rw [dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm v r, hv] at hle
        nlinarith)
    linarith
  -- the test point `w⁻ = −sign (B r)` on `P`
  set wm : κ → ℝ := fun i => if P i then -(SignType.sign ((B *ᵥ r) i) : ℝ) else 0
  have hwm : wm ∈ W := by
    refine ⟨?_, fun i hi => by simp [wm, hi]⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [wm, Real.norm_eq_abs]
    split_ifs
    · rw [abs_neg]; exact abs_sign_le_one _
    · simp
  have hwmv : (B *ᵥ r) ⬝ᵥ wm = -∑ i, if P i then |(B *ᵥ r) i| else 0 := by
    simp only [dotProduct, wm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_neg, mul_comm, sign_mul_eq_abs]
    · simp
  have h1 := hvar wm hwm
  rw [dotProduct_sub, hwmv] at h1
  -- the hypothesis at `−r`
  have h2 := h (-r)
  rw [mulVec_neg, dotProduct_neg] at h2
  simp only [Pi.neg_apply, abs_neg] at h2
  -- `r ⬝ᵥ r = c ⬝ᵥ r + λ ws ⬝ᵥ B r`
  have h3 : r ⬝ᵥ r = c ⬝ᵥ r + lam * ((B *ᵥ r) ⬝ᵥ ws) := by
    conv_lhs => rw [hr]
    rw [add_dotProduct, smul_dotProduct, transpose_mulVec_dotProduct, smul_eq_mul, dotProduct_comm ws]
  have h4 : r ⬝ᵥ r ≤ 0 := by nlinarith
  exact dotProduct_self_eq_zero.1 (le_antisymm h4 (dotProduct_self_star_nonneg r |>.trans_eq (by simp)))

/-- **First-order conditions**: for `Q` positive semidefinite,
`λ ≥ 0` and `x ∈ V`, `x` minimizes `F = quadL1 Q b B λ` on the submodule `V` iff there is `u` with
`‖u‖∞ ≤ 1`, `u_i = sign (Bx)_i` on the support of `Bx`, and `Q x − b + λ Bᵀ u ⊥ V`.
Holds for `0 ≤ λ`. -/
theorem isMinOn_iff_exists_subgrad {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (b : ι → ℝ) (B : Matrix κ ι ℝ)
    (V : Submodule ℝ (ι → ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) {x : ι → ℝ} (hx : x ∈ V) :
    (∀ z ∈ V, quadL1 Q b B lam x ≤ quadL1 Q b B lam z) ↔
      ∃ u : κ → ℝ, ‖u‖ ≤ 1 ∧ (∀ i, (B *ᵥ x) i ≠ 0 → u i = SignType.sign ((B *ᵥ x) i)) ∧
        ∀ h ∈ V, (Q *ᵥ x - b + lam • (Bᵀ *ᵥ u)) ⬝ᵥ h = 0 := by
  constructor
  · intro hmin
    classical
    obtain ⟨M, hMV, hVM⟩ := exists_matrix_range V
    set s : κ → ℝ := fun i => (SignType.sign ((B *ᵥ x) i) : ℝ)
    set g := Q *ᵥ x - b + lam • (Bᵀ *ᵥ s)
    obtain ⟨w, hw1, hw0, hwc⟩ := exists_box_of_nonneg (Mᵀ *ᵥ g) (B * M) lam (fun i => (B *ᵥ x) i = 0)
      (fun z => by
        have := directional_nonneg hQ b B hlam V hx hmin (hMV z)
        rw [transpose_mulVec_dotProduct, ← mulVec_mulVec]
        simp only [g, add_dotProduct, smul_dotProduct, transpose_mulVec_dotProduct, smul_eq_mul]
        linarith)
    refine ⟨s + w, ?_, fun i hi => by simp [s, hw0 i hi], ?_⟩
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rw [Real.norm_eq_abs, Pi.add_apply]
      by_cases hi : (B *ᵥ x) i = 0
      · simpa [s, hi] using abs_apply_le_of_norm_le_one hw1 i
      · rw [hw0 i hi, add_zero]; exact abs_sign_le_one _
    · intro h hh
      obtain ⟨z, rfl⟩ := hVM h hh
      have e : Mᵀ *ᵥ (Q *ᵥ x - b + lam • (Bᵀ *ᵥ (s + w))) = Mᵀ *ᵥ g + lam • ((B * M)ᵀ *ᵥ w) := by
        simp only [g, transpose_mul, ← mulVec_mulVec, mulVec_add, mulVec_smul, smul_add]
        abel
      rw [← transpose_mulVec_dotProduct, e, hwc, zero_dotProduct]
  · rintro ⟨u, hu, hus, hst⟩ z hz
    exact le_of_exists_subgrad hQ b B hlam V hx u hu hus hst hz

/-- The case `λ = 0` (least squares on `V`): `x ∈ V` minimizes `½ xᵀQx − b ⬝ᵥ x` on `V` iff `Q x − b ⊥ V`. -/
theorem isMinOn_quad_iff {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (b : ι → ℝ) (V : Submodule ℝ (ι → ℝ))
    {x : ι → ℝ} (hx : x ∈ V) :
    (∀ z ∈ V, 1 / 2 * (x ⬝ᵥ Q *ᵥ x) - b ⬝ᵥ x ≤ 1 / 2 * (z ⬝ᵥ Q *ᵥ z) - b ⬝ᵥ z) ↔
      ∀ h ∈ V, (Q *ᵥ x - b) ⬝ᵥ h = 0 := by
  have := isMinOn_iff_exists_subgrad hQ b (0 : Matrix ι ι ℝ) V le_rfl hx
  simp only [quadL1, zero_mul, add_zero, zero_smul] at this
  rw [this]
  exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨0, by simp, by simp, h⟩⟩

end SVaiterLib

