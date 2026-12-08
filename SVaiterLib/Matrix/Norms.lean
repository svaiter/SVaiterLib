import Mathlib

/-!
# ℓ^r norms of plain vectors and induced matrix norms

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

Vectors are plain functions `ι → ℝ` over a finite index type and operators are `Matrix`. This file fixes how
`ℓ^r` norms and induced operator norms are expressed on them.

## Conventions

* `ℓ^∞`: Mathlib's default norm `‖x‖` on `ι → ℝ` (the sup norm). No new definition.
* `ℓ^r` for any `r : ℝ≥0∞`: `vnorm r x := ‖WithLp.toLp r x‖`, the norm of `x` seen in `PiLp r`. This is the
  general form used in operator-norm bounds; `vnorm ⊤ x = ‖x‖` (`vnorm_top`).
* `ℓ²`: `l2 x := vnorm 2 x` (`= √(x ⬝ᵥ x)`, `l2_eq_sqrt_dotProduct`).
* `ℓ¹`: `l1 x := ∑ i, |x i|`, an explicit sum.
* `opNorm r s M`: the induced `(r, s)` operator norm `‖M‖_{r,s} = max_{x ≠ 0} ‖Mx‖_s / ‖x‖_r`
  (domain norm first), as the norm of the continuous linear map
  `Matrix.toLpLin r s M : PiLp r → PiLp s`. The basic bound is `vnorm_mulVec_le`
  (`vnorm s (M *ᵥ x) ≤ opNorm r s M * vnorm r x`), with the specializations `norm_mulVec_le_opNorm`
  (`ℓ^r → ℓ^∞`), `l2_mulVec_le_opNorm` (`ℓ² → ℓ²`) and `l2_mulVec_le_opNorm_top` (`ℓ^∞ → ℓ²`).

## API (wave 1)

* Vectors: triangle inequality and homogeneity (`vnorm_add_le`, `vnorm_smul`, `l2_add_le`, `l2_smul`, `l1_add_le`,
  …), lattice monotonicity `vnorm_le_vnorm_of_abs_le`, comparisons `norm_le_vnorm`, `norm_le_l2`,
  `l2_le_sqrt_card_mul_norm`, `norm_le_l1`, `l1_le_card_mul_norm`, Cauchy–Schwarz `abs_dotProduct_le_l2_mul_l2`,
  Hölder `abs_dotProduct_le_norm_mul_l1` (`sign v ⬝ᵥ v = l1 v` is `sign_dotProduct_self`, `SVaiterLib.Optimization.Sign`).
* `opNorm` as a maximum: `opNorm_le_of` (an explicit bound), `opNorm_le_iff`, `opNorm_le_of_le_one`,
  `exists_opNorm_eq` (attained on the unit ball), `isGreatest_opNorm`, `opNorm_eq_sSup`, `div_le_opNorm`.
* Algebra: `opNorm_zero`, `opNorm_add_le`, `opNorm_sub_le`, `opNorm_smul`, `opNorm_neg`, `opNorm_one_le`,
  submultiplicativity `opNorm_mul_le` (`‖AB‖_{r,t} ≤ ‖A‖_{s,t} ‖B‖_{r,s}`), `opNorm_le_one_of_abs_le`.
* Formulas: `opNorm_top_top_eq` (max row `ℓ¹` sum), `opNorm_two_top_eq` (max row `ℓ²` norm),
  `opNorm_two_two_transpose`; bounds for `‖·‖_{∞,2}` (`opNorm_top_two_le_l2_sum_abs`,
  `opNorm_top_two_le_sqrt_card_mul`, `l2_mulVec_le_opNorm_top_two_of_norm_le_one`) and comparisons between
  `(2,2)`, `(2,∞)`, `(∞,2)`, `(∞,∞)`.
* Padding (`supported`, `maskJ`): `ToLib/NormsExtra.lean`.
-/

open scoped ENNReal Matrix

namespace SVaiterLib

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The `ℓ^r` norm of a plain vector `x : ι → ℝ`, through `PiLp r`. -/
noncomputable def vnorm (r : ℝ≥0∞) (x : ι → ℝ) : ℝ := ‖(WithLp.toLp r x : PiLp r (fun _ : ι => ℝ))‖

/-- The `ℓ¹` norm `∑ i, |x i|`. -/
def l1 (x : ι → ℝ) : ℝ := ∑ i, |x i|

/-- The `ℓ²` (Euclidean) norm, `= √(x ⬝ᵥ x)` (`l2_eq_sqrt_dotProduct`). -/
noncomputable def l2 (x : ι → ℝ) : ℝ := vnorm 2 x

/-- The induced `(r, s)` operator norm `‖M‖_{r,s} = max_{x ≠ 0} ‖Mx‖_s / ‖x‖_r` (domain norm
first), as the norm of the continuous linear map `PiLp r → PiLp s` defined by `M`. -/
noncomputable def opNorm (r s : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] [DecidableEq ι] (M : Matrix κ ι ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin r s M)‖

theorem vnorm_nonneg (r : ℝ≥0∞) [Fact (1 ≤ r)] (x : ι → ℝ) : 0 ≤ vnorm r x := norm_nonneg _

@[simp] theorem vnorm_top (x : ι → ℝ) : vnorm ⊤ x = ‖x‖ := PiLp.norm_toLp x

@[simp] theorem vnorm_zero (r : ℝ≥0∞) [Fact (1 ≤ r)] : vnorm r (0 : ι → ℝ) = 0 := by
  simp [vnorm]

theorem l1_nonneg (x : ι → ℝ) : 0 ≤ l1 x := Finset.sum_nonneg fun i _ => abs_nonneg (x i)

@[simp] theorem l1_zero : l1 (0 : ι → ℝ) = 0 := by simp [l1]

theorem vnorm_one (x : ι → ℝ) : vnorm 1 x = l1 x := by
  simp [vnorm, l1, PiLp.norm_eq_sum (p := 1) (by norm_num), Real.norm_eq_abs]

theorem l2_nonneg (x : ι → ℝ) : 0 ≤ l2 x := norm_nonneg _

@[simp] theorem l2_zero : l2 (0 : ι → ℝ) = 0 := vnorm_zero 2

theorem l2_eq_sqrt_dotProduct (x : ι → ℝ) : l2 x = √(x ⬝ᵥ x) := by
  rw [l2, vnorm, EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

theorem l2_sq (x : ι → ℝ) : l2 x ^ 2 = x ⬝ᵥ x := by
  rw [l2_eq_sqrt_dotProduct, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-! ### Vector norms: algebra and comparisons -/

section vnorm

variable (r : ℝ≥0∞) [Fact (1 ≤ r)]

theorem vnorm_add_le (x y : ι → ℝ) : vnorm r (x + y) ≤ vnorm r x + vnorm r y := by
  simpa [vnorm] using norm_add_le (WithLp.toLp r x) (WithLp.toLp r y)

theorem vnorm_smul (c : ℝ) (x : ι → ℝ) : vnorm r (c • x) = |c| * vnorm r x := by
  simp [vnorm, norm_smul, Real.norm_eq_abs]

@[simp] theorem vnorm_neg (x : ι → ℝ) : vnorm r (-x) = vnorm r x := by
  simp [vnorm]

theorem vnorm_sub_le (x y : ι → ℝ) : vnorm r (x - y) ≤ vnorm r x + vnorm r y := by
  simpa [vnorm] using norm_sub_le (WithLp.toLp r x) (WithLp.toLp r y)

theorem vnorm_sub_comm (x y : ι → ℝ) : vnorm r (x - y) = vnorm r (y - x) := by
  rw [← neg_sub, vnorm_neg]

@[simp] theorem vnorm_eq_zero_iff {x : ι → ℝ} : vnorm r x = 0 ↔ x = 0 := by
  simp [vnorm]

/-- Each coordinate is bounded by the `ℓ^r` norm. -/
theorem abs_le_vnorm (x : ι → ℝ) (i : ι) : |x i| ≤ vnorm r x := by
  simpa [vnorm, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp r x) i

/-- `‖x‖_∞ ≤ ‖x‖_r`. -/
theorem norm_le_vnorm (x : ι → ℝ) : ‖x‖ ≤ vnorm r x :=
  (pi_norm_le_iff_of_nonneg (vnorm_nonneg r x)).2 fun i => by
    simpa [Real.norm_eq_abs] using abs_le_vnorm r x i

/-- Monotonicity of `ℓ^r` norms in the moduli of the coordinates (lattice norm). -/
theorem vnorm_le_vnorm_of_abs_le {x y : ι → ℝ} (h : ∀ i, |x i| ≤ |y i|) : vnorm r x ≤ vnorm r y := by
  rcases eq_or_ne r ⊤ with rfl | hr
  · simp only [vnorm_top]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i =>
      (show ‖x i‖ ≤ ‖y i‖ by simpa [Real.norm_eq_abs] using h i).trans (norm_le_pi_norm y i)
  · have hp : 0 < r.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
    simp only [vnorm, PiLp.norm_eq_sum hp, Real.norm_eq_abs]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hp.le) (by positivity)

end vnorm

theorem l2_add_le (x y : ι → ℝ) : l2 (x + y) ≤ l2 x + l2 y := vnorm_add_le 2 x y

theorem l2_sub_le (x y : ι → ℝ) : l2 (x - y) ≤ l2 x + l2 y := vnorm_sub_le 2 x y

theorem l2_smul (c : ℝ) (x : ι → ℝ) : l2 (c • x) = |c| * l2 x := vnorm_smul 2 c x

@[simp] theorem l2_neg (x : ι → ℝ) : l2 (-x) = l2 x := vnorm_neg 2 x

theorem l2_sub_comm (x y : ι → ℝ) : l2 (x - y) = l2 (y - x) := vnorm_sub_comm 2 x y

@[simp] theorem l2_eq_zero_iff {x : ι → ℝ} : l2 x = 0 ↔ x = 0 := vnorm_eq_zero_iff 2

theorem abs_le_l2 (x : ι → ℝ) (i : ι) : |x i| ≤ l2 x := abs_le_vnorm 2 x i

/-- `‖x‖_∞ ≤ ‖x‖_2`. -/
theorem norm_le_l2 (x : ι → ℝ) : ‖x‖ ≤ l2 x := norm_le_vnorm 2 x

/-- `‖x‖_2 ≤ √|ι| ‖x‖_∞`. -/
theorem l2_le_sqrt_card_mul_norm (x : ι → ℝ) : l2 x ≤ √(Fintype.card ι) * ‖x‖ := by
  rw [l2_eq_sqrt_dotProduct, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (x i), abs_mul_abs_self (x i)]
    _ = Fintype.card ι * ‖x‖ ^ 2 := by simp

theorem l2_le_l2_of_abs_le {x y : ι → ℝ} (h : ∀ i, |x i| ≤ |y i|) : l2 x ≤ l2 y :=
  vnorm_le_vnorm_of_abs_le 2 h

/-- Cauchy–Schwarz: `|⟨u, x⟩| ≤ ‖u‖_2 ‖x‖_2`. -/
theorem abs_dotProduct_le_l2_mul_l2 (u x : ι → ℝ) : |u ⬝ᵥ x| ≤ l2 u * l2 x := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 u)
  rw [EuclideanSpace.inner_toLp_toLp] at h
  simpa [l2, vnorm, mul_comm] using h

theorem l1_add_le (x y : ι → ℝ) : l1 (x + y) ≤ l1 x + l1 y := by
  simp only [l1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

theorem l1_smul (c : ℝ) (x : ι → ℝ) : l1 (c • x) = |c| * l1 x := by
  simp [l1, abs_mul, Finset.mul_sum]

@[simp] theorem l1_neg (x : ι → ℝ) : l1 (-x) = l1 x := by simp [l1]

/-- `‖x‖_∞ ≤ ‖x‖_1`. -/
theorem norm_le_l1 (x : ι → ℝ) : ‖x‖ ≤ l1 x := by
  rw [← vnorm_one]; exact norm_le_vnorm 1 x

/-- `‖x‖_1 ≤ |ι| ‖x‖_∞`. -/
theorem l1_le_card_mul_norm (x : ι → ℝ) : l1 x ≤ Fintype.card ι * ‖x‖ := by
  calc l1 x ≤ ∑ _i : ι, ‖x‖ := Finset.sum_le_sum fun i _ => by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    _ = _ := by simp

/-- Hölder: `|⟨u, x⟩| ≤ ‖u‖_∞ ‖x‖_1`. -/
theorem abs_dotProduct_le_norm_mul_l1 (u x : ι → ℝ) : |u ⬝ᵥ x| ≤ ‖u‖ * l1 x := by
  rw [l1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  gcongr
  simpa [Real.norm_eq_abs] using norm_le_pi_norm u i

section opNorm

variable [DecidableEq ι] (r s : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)]

theorem opNorm_nonneg (M : Matrix κ ι ℝ) : 0 ≤ opNorm r s M := norm_nonneg _

/-- `‖Mx‖_s ≤ ‖M‖_{r,s} ‖x‖_r`. -/
theorem vnorm_mulVec_le (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    vnorm s (M *ᵥ x) ≤ opNorm r s M * vnorm r x :=
  (LinearMap.toContinuousLinearMap (Matrix.toLpLin r s M)).le_opNorm (WithLp.toLp r x)

/-- `‖Mx‖_∞ ≤ ‖M‖_{r,∞} ‖x‖_r`. -/
theorem norm_mulVec_le_opNorm (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    ‖M *ᵥ x‖ ≤ opNorm r ⊤ M * vnorm r x := by
  simpa using vnorm_mulVec_le r ⊤ M x

end opNorm

variable [DecidableEq ι]

/-- `‖Mx‖_∞ ≤ ‖M‖_{2,∞} ‖x‖_2`. -/
theorem norm_mulVec_le_opNorm_l2 (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    ‖M *ᵥ x‖ ≤ opNorm 2 ⊤ M * l2 x := norm_mulVec_le_opNorm 2 M x

/-- `‖Mx‖_∞ ≤ ‖M‖_{∞,∞} ‖x‖_∞`. -/
theorem norm_mulVec_le_opNorm_top (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    ‖M *ᵥ x‖ ≤ opNorm ⊤ ⊤ M * ‖x‖ := by
  simpa using vnorm_mulVec_le ⊤ ⊤ M x

/-- `‖Mx‖_2 ≤ ‖M‖_{2,2} ‖x‖_2`. -/
theorem l2_mulVec_le_opNorm (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    l2 (M *ᵥ x) ≤ opNorm 2 2 M * l2 x := vnorm_mulVec_le 2 2 M x

/-- `‖Mx‖_2 ≤ ‖M‖_{∞,2} ‖x‖_∞`. -/
theorem l2_mulVec_le_opNorm_top (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    l2 (M *ᵥ x) ≤ opNorm ⊤ 2 M * ‖x‖ := by
  have h := vnorm_mulVec_le ⊤ 2 M x
  rwa [vnorm_top] at h


/-! ### The operator norm as a maximum over the unit ball -/

section opNormChar

variable (r s : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- An explicit bound `‖Mx‖_s ≤ C ‖x‖_r` bounds the operator norm. -/
theorem opNorm_le_of {M : Matrix κ ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, vnorm s (M *ᵥ x) ≤ C * vnorm r x) : opNorm r s M ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => h x.ofLp

theorem opNorm_le_iff {M : Matrix κ ι ℝ} {C : ℝ} (hC : 0 ≤ C) :
    opNorm r s M ≤ C ↔ ∀ x, vnorm s (M *ᵥ x) ≤ C * vnorm r x :=
  ⟨fun h x => (vnorm_mulVec_le r s M x).trans (by gcongr; exact vnorm_nonneg r x),
    opNorm_le_of r s hC⟩

/-- `‖Mx‖_s ≤ ‖M‖_{r,s}` on the unit ball. -/
theorem vnorm_mulVec_le_opNorm_of_le_one (M : Matrix κ ι ℝ) {x : ι → ℝ} (hx : vnorm r x ≤ 1) :
    vnorm s (M *ᵥ x) ≤ opNorm r s M :=
  (vnorm_mulVec_le r s M x).trans (mul_le_of_le_one_right (opNorm_nonneg r s M) hx)

/-- The `max` in the definition is attained: some `x` with `‖x‖_r ≤ 1` has
`‖Mx‖_s = ‖M‖_{r,s}`. -/
theorem exists_opNorm_eq (M : Matrix κ ι ℝ) :
    ∃ x : ι → ℝ, vnorm r x ≤ 1 ∧ vnorm s (M *ᵥ x) = opNorm r s M := by
  set f := LinearMap.toContinuousLinearMap (Matrix.toLpLin r s M)
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : PiLp r fun _ : ι => ℝ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (continuous_norm.comp f.continuous).continuousOn
  refine ⟨x.ofLp, by simpa [vnorm] using hx, ?_⟩
  have hS : IsGreatest ((fun y => ‖f y‖) '' Metric.closedBall 0 1) ‖f x‖ :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  have := f.sSup_unitClosedBall_eq_norm
  rw [hS.csSup_eq] at this
  exact this

/-- `‖M‖_{r,s}` is the greatest value of `‖Mx‖_s` over the `ℓ^r` unit ball. -/
theorem isGreatest_opNorm (M : Matrix κ ι ℝ) :
    IsGreatest ((fun x => vnorm s (M *ᵥ x)) '' {x | vnorm r x ≤ 1}) (opNorm r s M) := by
  obtain ⟨x, hx, hxM⟩ := exists_opNorm_eq r s M
  exact ⟨⟨x, hx, hxM⟩, by
    rintro _ ⟨y, hy, rfl⟩; exact vnorm_mulVec_le_opNorm_of_le_one r s M hy⟩

/-- `‖M‖_{r,s} = sup_{‖x‖_r ≤ 1} ‖Mx‖_s`. -/
theorem opNorm_eq_sSup (M : Matrix κ ι ℝ) :
    opNorm r s M = sSup ((fun x => vnorm s (M *ᵥ x)) '' {x | vnorm r x ≤ 1}) :=
  (isGreatest_opNorm r s M).csSup_eq.symm

/-- A bound on the unit ball bounds the operator norm. -/
theorem opNorm_le_of_le_one {M : Matrix κ ι ℝ} {C : ℝ}
    (h : ∀ x, vnorm r x ≤ 1 → vnorm s (M *ᵥ x) ≤ C) : opNorm r s M ≤ C := by
  obtain ⟨x, hx, hxM⟩ := exists_opNorm_eq r s M
  exact hxM ▸ h x hx

/-- `‖Mx‖_s / ‖x‖_r ≤ ‖M‖_{r,s}`. -/
theorem div_le_opNorm (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    vnorm s (M *ᵥ x) / vnorm r x ≤ opNorm r s M := by
  rcases (vnorm_nonneg r x).eq_or_lt with h | h
  · rw [← h, div_zero]; exact opNorm_nonneg r s M
  · exact (div_le_iff₀ h).2 (vnorm_mulVec_le r s M x)

/-! ### Algebra of operator norms -/

@[simp] theorem opNorm_zero : opNorm r s (0 : Matrix κ ι ℝ) = 0 :=
  le_antisymm (opNorm_le_of r s le_rfl fun x => by simp) (opNorm_nonneg r s 0)

theorem opNorm_add_le (A B : Matrix κ ι ℝ) : opNorm r s (A + B) ≤ opNorm r s A + opNorm r s B :=
  opNorm_le_of r s (add_nonneg (opNorm_nonneg r s A) (opNorm_nonneg r s B)) fun x => by
    rw [Matrix.add_mulVec, add_mul]
    exact (vnorm_add_le s _ _).trans (add_le_add (vnorm_mulVec_le r s A x) (vnorm_mulVec_le r s B x))

theorem opNorm_smul (c : ℝ) (A : Matrix κ ι ℝ) : opNorm r s (c • A) = |c| * opNorm r s A := by
  simp [opNorm, norm_smul, Real.norm_eq_abs]

@[simp] theorem opNorm_neg (A : Matrix κ ι ℝ) : opNorm r s (-A) = opNorm r s A := by
  simp [opNorm]

theorem opNorm_sub_le (A B : Matrix κ ι ℝ) : opNorm r s (A - B) ≤ opNorm r s A + opNorm r s B := by
  simpa [sub_eq_add_neg] using opNorm_add_le r s A (-B)

/-- Submultiplicativity: `‖AB‖_{r,t} ≤ ‖A‖_{s,t} ‖B‖_{r,s}`. -/
theorem opNorm_mul_le {ο : Type*} [Fintype ο] [DecidableEq ο] (t : ℝ≥0∞) [Fact (1 ≤ t)]
    (A : Matrix κ ο ℝ) (B : Matrix ο ι ℝ) : opNorm r t (A * B) ≤ opNorm s t A * opNorm r s B :=
  opNorm_le_of r t (mul_nonneg (opNorm_nonneg s t A) (opNorm_nonneg r s B)) fun x => by
    rw [← Matrix.mulVec_mulVec, mul_assoc]
    exact (vnorm_mulVec_le s t A _).trans (by gcongr; exacts [opNorm_nonneg s t A, vnorm_mulVec_le r s B x])

theorem opNorm_one_le : opNorm r r (1 : Matrix ι ι ℝ) ≤ 1 :=
  opNorm_le_of r r zero_le_one fun x => by simp

/-- A matrix acting entrywise by moduli at most `1`-scaled: if `|(Mx)_i| ≤ |x_i|` for all `x`, `i`
(e.g. a diagonal `0/1` mask), then `‖M‖_{r,r} ≤ 1`. -/
theorem opNorm_le_one_of_abs_le {M : Matrix ι ι ℝ} (h : ∀ x i, |(M *ᵥ x) i| ≤ |x i|) :
    opNorm r r M ≤ 1 :=
  opNorm_le_of r r zero_le_one fun x => by rw [one_mul]; exact vnorm_le_vnorm_of_abs_le r (h x)

end opNormChar

/-! ### Explicit formulas and comparisons -/

/-- `‖M‖_{2,2} = ‖Mᵀ‖_{2,2}`. -/
theorem opNorm_two_two_transpose [DecidableEq κ] (M : Matrix κ ι ℝ) :
    opNorm 2 2 Mᵀ = opNorm 2 2 M := by
  have h := @Matrix.l2_opNorm_conjTranspose ℝ κ ι _ _ _ _ _ M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- Every row `ℓ¹` sum is at most `‖M‖_{∞,∞}`. -/
theorem sum_abs_le_opNorm_top_top (M : Matrix κ ι ℝ) (i : κ) : ∑ j, |M i j| ≤ opNorm ⊤ ⊤ M := by
  set x : ι → ℝ := fun j => (SignType.sign (M i j) : ℝ)
  have hx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [x, Real.norm_eq_abs]
    rcases lt_trichotomy (M i j) 0 with h | h | h <;> simp [h]
  have hMx : (M *ᵥ x) i = ∑ j, |M i j| := by
    simp [x, Matrix.mulVec, dotProduct]
  calc ∑ j, |M i j| = |(M *ᵥ x) i| := by rw [hMx, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    _ ≤ ‖M *ᵥ x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ x) i
    _ ≤ opNorm ⊤ ⊤ M := by simpa using vnorm_mulVec_le_opNorm_of_le_one ⊤ ⊤ M (x := x) (by simpa using hx)

omit [Fintype κ] [DecidableEq ι] in
/-- `|(Mx)_i| ≤ (∑_j |M_ij|) ‖x‖_∞`. -/
theorem abs_mulVec_le_sum_abs_mul_norm (M : Matrix κ ι ℝ) (x : ι → ℝ) (i : κ) :
    |(M *ᵥ x) i| ≤ (∑ j, |M i j|) * ‖x‖ := by
  have := abs_dotProduct_le_norm_mul_l1 x (fun j => M i j)
  rw [dotProduct_comm, mul_comm] at this
  exact this

/-- A bound on every row `ℓ¹` sum bounds `‖M‖_{∞,∞}`. -/
theorem opNorm_top_top_le_of {M : Matrix κ ι ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ∑ j, |M i j| ≤ C) :
    opNorm ⊤ ⊤ M ≤ C :=
  opNorm_le_of ⊤ ⊤ hC fun x => by
    simp only [vnorm_top]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_mulVec_le_sum_abs_mul_norm M x i).trans (by gcongr; exact h i)

/-- `‖M‖_{∞,∞}` is the maximal row `ℓ¹` sum (`0` if there are no rows). -/
theorem opNorm_top_top_eq (M : Matrix κ ι ℝ) : opNorm ⊤ ⊤ M = ⨆ i, ∑ j, |M i j| :=
  le_antisymm
    (opNorm_top_top_le_of (Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      fun i => le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)
    (Real.iSup_le (sum_abs_le_opNorm_top_top M) (opNorm_nonneg ⊤ ⊤ M))

/-- Every row has `ℓ²` norm at most `‖M‖_{2,∞}`. -/
theorem l2_row_le_opNorm_two_top (M : Matrix κ ι ℝ) (i : κ) : l2 (M i) ≤ opNorm 2 ⊤ M := by
  rcases (l2_nonneg (M i)).eq_or_lt with h | h
  · rw [← h]; exact opNorm_nonneg 2 ⊤ M
  have key : l2 (M i) ^ 2 ≤ opNorm 2 ⊤ M * l2 (M i) := by
    calc l2 (M i) ^ 2 = |(M *ᵥ M i) i| := by
          have e : (M *ᵥ M i) i = M i ⬝ᵥ M i := rfl
          rw [l2_sq, e, abs_of_nonneg (by rw [← l2_sq]; positivity)]
      _ ≤ ‖M *ᵥ M i‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ M i) i
      _ ≤ _ := norm_mulVec_le_opNorm_l2 M (M i)
  nlinarith

/-- A bound on every row `ℓ²` norm bounds `‖M‖_{2,∞}`. -/
theorem opNorm_two_top_le_of {M : Matrix κ ι ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, l2 (M i) ≤ C) :
    opNorm 2 ⊤ M ≤ C :=
  opNorm_le_of 2 ⊤ hC fun x => by
    simp only [vnorm_top]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (l2_nonneg x))).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_dotProduct_le_l2_mul_l2 (M i) x).trans (mul_le_mul_of_nonneg_right (h i) (l2_nonneg x))

/-- `‖M‖_{2,∞}` is the maximal `ℓ²` norm of a row (`0` if there are no rows). -/
theorem opNorm_two_top_eq (M : Matrix κ ι ℝ) : opNorm 2 ⊤ M = ⨆ i, l2 (M i) :=
  le_antisymm
    (opNorm_two_top_le_of (Real.iSup_nonneg fun _ => l2_nonneg _)
      fun i => le_ciSup (f := fun i => l2 (M i)) (Set.finite_range _).bddAbove i)
    (Real.iSup_le (l2_row_le_opNorm_two_top M) (opNorm_nonneg 2 ⊤ M))

/-- `‖M‖_{∞,2} ≤ ‖(∑_j |M_ij|)_i‖_2`. -/
theorem opNorm_top_two_le_l2_sum_abs (M : Matrix κ ι ℝ) :
    opNorm ⊤ 2 M ≤ l2 (fun i => ∑ j, |M i j|) :=
  opNorm_le_of ⊤ 2 (l2_nonneg _) fun x => by
    rw [vnorm_top, ← abs_of_nonneg (norm_nonneg x), mul_comm, ← l2_smul]
    exact l2_le_l2_of_abs_le fun i => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_norm,
        abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (M i j)), mul_comm]
      exact abs_mulVec_le_sum_abs_mul_norm M x i

/-- A lower bound for `‖M‖_{∞,2}`: any `x` with `‖x‖_∞ ≤ 1`. -/
theorem l2_mulVec_le_opNorm_top_two_of_norm_le_one (M : Matrix κ ι ℝ) {x : ι → ℝ} (hx : ‖x‖ ≤ 1) :
    l2 (M *ᵥ x) ≤ opNorm ⊤ 2 M :=
  vnorm_mulVec_le_opNorm_of_le_one ⊤ 2 M (by simpa using hx)

/-- `‖M‖_{2,2} ≤ ‖M‖_{∞,2}` (since `‖x‖_∞ ≤ ‖x‖_2`). -/
theorem opNorm_two_two_le_opNorm_top_two (M : Matrix κ ι ℝ) : opNorm 2 2 M ≤ opNorm ⊤ 2 M :=
  opNorm_le_of 2 2 (opNorm_nonneg ⊤ 2 M) fun x =>
    (l2_mulVec_le_opNorm_top M x).trans (by gcongr; exacts [opNorm_nonneg ⊤ 2 M, norm_le_l2 x])

/-- `‖M‖_{∞,2} ≤ √|ι| ‖M‖_{2,2}`. -/
theorem opNorm_top_two_le_sqrt_card_mul (M : Matrix κ ι ℝ) :
    opNorm ⊤ 2 M ≤ √(Fintype.card ι) * opNorm 2 2 M :=
  opNorm_le_of ⊤ 2 (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg 2 2 M)) fun x => by
    rw [vnorm_top]
    calc l2 (M *ᵥ x) ≤ opNorm 2 2 M * l2 x := l2_mulVec_le_opNorm M x
      _ ≤ opNorm 2 2 M * (√(Fintype.card ι) * ‖x‖) := by
          gcongr; exacts [opNorm_nonneg 2 2 M, l2_le_sqrt_card_mul_norm x]
      _ = _ := by ring

/-- `‖M‖_{2,∞} ≤ ‖M‖_{2,2}` (since `‖y‖_∞ ≤ ‖y‖_2`). -/
theorem opNorm_two_top_le_opNorm_two_two (M : Matrix κ ι ℝ) : opNorm 2 ⊤ M ≤ opNorm 2 2 M :=
  opNorm_le_of 2 ⊤ (opNorm_nonneg 2 2 M) fun x => by
    rw [vnorm_top]; exact (norm_le_l2 _).trans (l2_mulVec_le_opNorm M x)

/-- `‖M‖_{∞,∞} ≤ ‖M‖_{∞,2}` (since `‖y‖_∞ ≤ ‖y‖_2`). -/
theorem opNorm_top_top_le_opNorm_top_two (M : Matrix κ ι ℝ) : opNorm ⊤ ⊤ M ≤ opNorm ⊤ 2 M :=
  opNorm_le_of ⊤ ⊤ (opNorm_nonneg ⊤ 2 M) fun x => by
    rw [vnorm_top, vnorm_top]; exact (norm_le_l2 _).trans (l2_mulVec_le_opNorm_top M x)

end SVaiterLib
