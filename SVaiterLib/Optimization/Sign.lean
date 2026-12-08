import SVaiterLib.Matrix.Norms

/-!
# Signs and the `ℓ¹` subdifferential

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

Scalar and vector facts about `SignType.sign` and the `ℓ¹` norm `l1`.

## Conventions

The sign vector of `v : ι → ℝ` is written `fun i => (SignType.sign (v i) : ℝ)`, with no separate definition: a
user's own `sgn v` that unfolds to this term definitionally gets every lemma below by `exact`.

## Main statements

* `sign_dotProduct_self`: `sign v ⬝ᵥ v = l1 v`.
* `abs_add_ge_sign`, `abs_ge_mul`, `abs_add_ge_of_subgrad`: the `ℓ¹` subgradient inequalities, and their
  vector form `l1_add_ge_of_subgrad` (`l1 (a + c) ≥ l1 a + u ⬝ᵥ c` for `u` in the subdifferential at `a`).
* `sign_add_of_abs_lt`, `sign_add_eq_of_norm_lt`: sign stability.
* `norm_sign_le_one`, `dotProduct_le_l1`: `‖sign v‖∞ ≤ 1`, `u ⬝ᵥ v ≤ l1 v` when `‖u‖∞ ≤ 1`.
* `abs_add_le_sign`: a quadratic upper bound used for directional derivatives (`SVaiterLib.Optimization.FirstOrder`).
-/

open scoped Matrix

namespace SVaiterLib

variable {ι : Type*} [Fintype ι]

/-! ### Scalars -/

section Scalar

theorem abs_sign_le_one (a : ℝ) : |(SignType.sign a : ℝ)| ≤ 1 := by
  rcases lt_trichotomy a 0 with h | h | h <;> simp [sign_neg, sign_pos, h]

theorem sign_mul_eq_abs (a : ℝ) : (SignType.sign a : ℝ) * a = |a| := sign_mul_self a

/-- `|c| ≥ u c` when `|u| ≤ 1`. -/
theorem abs_ge_mul {u : ℝ} (hu : |u| ≤ 1) (c : ℝ) : u * c ≤ |c| := by
  calc u * c ≤ |u * c| := le_abs_self _
    _ = |u| * |c| := abs_mul u c
    _ ≤ 1 * |c| := mul_le_mul_of_nonneg_right hu (abs_nonneg c)
    _ = |c| := one_mul _

/-- If `|u| ≤ 1` and `u = sign a` when `a ≠ 0`, then `u a = |a|`. -/
theorem mul_eq_abs_of_subgrad {u a : ℝ} (hua : a ≠ 0 → u = SignType.sign a) : u * a = |a| := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hua ha, sign_mul_eq_abs]

/-- The `ℓ¹` subgradient inequality in one coordinate: `|a + c| ≥ |a| + u c` for `u ∈ ∂|·|(a)`. -/
theorem abs_add_ge_of_subgrad {u a : ℝ} (hu : |u| ≤ 1) (hua : a ≠ 0 → u = SignType.sign a) (c : ℝ) :
    |a| + u * c ≤ |a + c| := by
  have := abs_ge_mul hu (a + c)
  rw [mul_add, mul_eq_abs_of_subgrad hua] at this
  exact this

/-- `|a + c| ≥ |a| + sign a · c` (valid for every `a`, in particular `a ≠ 0`). -/
theorem abs_add_ge_sign (a c : ℝ) : |a| + (SignType.sign a : ℝ) * c ≤ |a + c| :=
  abs_add_ge_of_subgrad (abs_sign_le_one a) (fun _ => rfl) c

/-- Sign stability: `|c| < |a| → sign (a + c) = sign a`. -/
theorem sign_add_of_abs_lt {a c : ℝ} (h : |c| < |a|) : SignType.sign (a + c) = SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have : a + c < 0 := by
      rw [abs_of_neg ha] at h; linarith [neg_abs_le c, le_abs_self c]
    rw [sign_neg ha, sign_neg this]
  · subst ha; simp at h; exact absurd h (not_lt.2 (abs_nonneg c))
  · have : 0 < a + c := by
      rw [abs_of_pos ha] at h; linarith [neg_abs_le c]
    rw [sign_pos ha, sign_pos this]

/-- A one-sided quadratic upper bound for `|a + t d|`, `t ≥ 0`: the linear part is the directional derivative
`sign a · d + [a = 0] |d|`, the remainder is `t² · [a ≠ 0] 2 d² / |a|`. -/
theorem abs_add_le_sign (a d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |a + t * d| ≤ |a| + t * ((SignType.sign a : ℝ) * d + if a = 0 then |d| else 0) +
      t ^ 2 * (if a = 0 then 0 else 2 * d ^ 2 / |a|) := by
  by_cases ha : a = 0
  · subst ha; simp [abs_mul, abs_of_nonneg ht]
  · simp only [ha, ite_false, add_zero]
    have hpos : 0 < |a| := abs_pos.2 ha
    -- reduce to `a > 0` by symmetry
    have key : ∀ a d : ℝ, 0 < a →
        |a + t * d| ≤ a + t * d + t ^ 2 * (2 * d ^ 2 / a) := by
      intro a d ha
      have hq : 0 ≤ t ^ 2 * (2 * d ^ 2 / a) := by positivity
      rcases le_or_gt 0 (a + t * d) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]
        -- here `-t d > a > 0`, so `-2 (a + t d) ≤ -2 t d ≤ 2 (t d)² / a`
        have h1 : a < -(t * d) := by linarith
        have h2 : -(t * d) ≤ (t * d) ^ 2 / a := by
          rw [le_div_iff₀ ha]; nlinarith
        have h3 : t ^ 2 * (2 * d ^ 2 / a) = 2 * ((t * d) ^ 2 / a) := by ring
        linarith
    rcases lt_or_gt_of_ne ha with hn | hp
    · have := key (-a) (-d) (by linarith)
      rw [show -a + t * -d = -(a + t * d) by ring, abs_neg] at this
      rw [sign_neg hn, abs_of_neg hn]
      simp only [SignType.coe_neg_one]
      have e : (-d) ^ 2 = d ^ 2 := by ring
      rw [e] at this
      linarith
    · have := key a d hp
      rw [sign_pos hp, abs_of_pos hp]
      simp only [SignType.coe_one]
      linarith

end Scalar

/-! ### Vectors -/

section Vector

/-- `sign v ⬝ᵥ v = ‖v‖₁`. -/
theorem sign_dotProduct_self (v : ι → ℝ) : (fun i => (SignType.sign (v i) : ℝ)) ⬝ᵥ v = l1 v := by
  simp only [dotProduct, l1, sign_mul_eq_abs]

/-- `‖sign v‖∞ ≤ 1`. -/
theorem norm_sign_le_one (v : ι → ℝ) : ‖(fun i => (SignType.sign (v i) : ℝ))‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_sign_le_one _

theorem abs_apply_le_of_norm_le_one {u : ι → ℝ} (hu : ‖u‖ ≤ 1) (i : ι) : |u i| ≤ 1 := by
  rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm u i).trans hu

/-- `u ⬝ᵥ v ≤ ‖v‖₁` when `‖u‖∞ ≤ 1`. -/
theorem dotProduct_le_l1 {u : ι → ℝ} (hu : ‖u‖ ≤ 1) (v : ι → ℝ) : u ⬝ᵥ v ≤ l1 v :=
  Finset.sum_le_sum fun i _ => abs_ge_mul (abs_apply_le_of_norm_le_one hu i) (v i)

/-- If `‖u‖∞ ≤ 1` and `u = sign a` on the support of `a`, then `u ⬝ᵥ a = ‖a‖₁`. -/
theorem dotProduct_eq_l1_of_subgrad {u a : ι → ℝ} (hua : ∀ i, a i ≠ 0 → u i = SignType.sign (a i)) :
    u ⬝ᵥ a = l1 a :=
  Finset.sum_congr rfl fun i _ => mul_eq_abs_of_subgrad (hua i)

/-- The `ℓ¹` subgradient inequality: `‖a + c‖₁ ≥ ‖a‖₁ + u ⬝ᵥ c` for `u ∈ ∂‖·‖₁(a)`. -/
theorem l1_add_ge_of_subgrad {u a : ι → ℝ} (hu : ‖u‖ ≤ 1)
    (hua : ∀ i, a i ≠ 0 → u i = SignType.sign (a i)) (c : ι → ℝ) : l1 a + u ⬝ᵥ c ≤ l1 (a + c) := by
  simp only [l1, dotProduct, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ =>
    abs_add_ge_of_subgrad (abs_apply_le_of_norm_le_one hu i) (hua i) (c i)

/-- `‖a + c‖₁ ≥ ‖a‖₁ + sign a ⬝ᵥ c`. -/
theorem l1_add_ge_sign (a c : ι → ℝ) :
    l1 a + (fun i => (SignType.sign (a i) : ℝ)) ⬝ᵥ c ≤ l1 (a + c) :=
  l1_add_ge_of_subgrad (norm_sign_le_one a) (fun _ _ => rfl) c

omit [Fintype ι] in
/-- Sign stability, vector form: if `|c i| < |a i|` on the support of `a` and `c i = 0` off it, then
`sign (a + c) = sign a`. -/
theorem sign_add_eq_of_abs_lt {a c : ι → ℝ} (h : ∀ i, a i ≠ 0 → |c i| < |a i|)
    (h0 : ∀ i, a i = 0 → c i = 0) :
    (fun i => (SignType.sign ((a + c) i) : ℝ)) = fun i => (SignType.sign (a i) : ℝ) := by
  funext i
  by_cases hi : a i = 0
  · simp [hi, h0 i hi]
  · simp [sign_add_of_abs_lt (h i hi)]

/-- Sign stability, sup-norm form: if `‖c‖∞ < |a i|` for every `i` in the support of `a` and `c` vanishes off it,
then `sign (a + c) = sign a`. -/
theorem sign_add_eq_of_norm_lt {a c : ι → ℝ} (h : ∀ i, a i ≠ 0 → ‖c‖ < |a i|)
    (h0 : ∀ i, a i = 0 → c i = 0) :
    (fun i => (SignType.sign ((a + c) i) : ℝ)) = fun i => (SignType.sign (a i) : ℝ) :=
  sign_add_eq_of_abs_lt (fun i hi => by
    rw [← Real.norm_eq_abs (c i)]; exact (norm_le_pi_norm c i).trans_lt (h i hi)) h0

/-- Summed form of `abs_add_le_sign`: for `t ≥ 0`,
`‖a + t d‖₁ ≤ ‖a‖₁ + t (sign a ⬝ᵥ d + ∑_{a_i = 0} |d_i|) + t² K` with `K = ∑_{a_i ≠ 0} 2 d_i² / |a_i| ≥ 0`. -/
theorem l1_add_smul_le (a d : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    l1 (a + t • d) ≤ l1 a + t * ((fun i => (SignType.sign (a i) : ℝ)) ⬝ᵥ d +
        ∑ i, if a i = 0 then |d i| else 0) +
      t ^ 2 * ∑ i, if a i = 0 then 0 else 2 * d i ^ 2 / |a i| := by
  simp only [l1, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := abs_add_le_sign (a i) (d i) ht
  linarith

theorem sum_quad_nonneg (a d : ι → ℝ) : 0 ≤ ∑ i, if a i = 0 then (0 : ℝ) else 2 * d i ^ 2 / |a i| :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

end Vector

end SVaiterLib
