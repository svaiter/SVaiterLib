import Mathlib
import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Moore–Penrose pseudo-inverse of a real matrix

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

`pinv M` is the Moore–Penrose inverse `M⁺` of `M : Matrix κ ι ℝ`, obtained from TauCeti's
`LinearMap.moorePenroseInverse` through the Euclidean bridge `Matrix.toEuclideanLin`. This file states the four
Penrose equations at matrix level, uniqueness at matrix level, and the projection/range API:
`M M⁺` is the orthogonal projector onto `range M` (dot-product form), `M⁺` vanishes on `ker Mᵀ`,
`range M⁺ = range Mᵀ`, `M⁺ = (MᵀM)⁻¹Mᵀ` for `M` with independent columns, `P⁺ = P` for a symmetric idempotent `P`.
-/

open scoped Matrix

namespace SVaiterLib

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The Moore–Penrose pseudo-inverse `M⁺` of a real matrix, via TauCeti's
`LinearMap.moorePenroseInverse` of the Euclidean linear map of `M`. -/
noncomputable def pinv (M : Matrix κ ι ℝ) : Matrix ι κ ℝ :=
  Matrix.toEuclideanLin.symm (LinearMap.moorePenroseInverse (Matrix.toEuclideanLin M))

theorem toEuclideanLin_pinv (M : Matrix κ ι ℝ) :
    Matrix.toEuclideanLin (pinv M) = LinearMap.moorePenroseInverse (Matrix.toEuclideanLin M) := by
  simp [pinv]

theorem isMoorePenroseInverse_pinv (M : Matrix κ ι ℝ) :
    (Matrix.toEuclideanLin M).IsMoorePenroseInverse (Matrix.toEuclideanLin (pinv M)) := by
  rw [toEuclideanLin_pinv]
  exact LinearMap.isMoorePenroseInverse_moorePenroseInverse _

/-- Penrose equation `M M⁺ M = M`. -/
theorem mul_pinv_mul_self (M : Matrix κ ι ℝ) : M * pinv M * M = M := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_assoc] using
    (isMoorePenroseInverse_pinv M).comp_comp_self

/-- Penrose equation `M⁺ M M⁺ = M⁺`. -/
theorem pinv_mul_self_mul_pinv (M : Matrix κ ι ℝ) : pinv M * M * pinv M = pinv M := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_assoc] using
    (isMoorePenroseInverse_pinv M).comp_comp_self'

/-- Penrose equation `(M M⁺)* = M M⁺`. -/
theorem isHermitian_mul_pinv (M : Matrix κ ι ℝ) : (M * pinv M).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same]
  exact (isMoorePenroseInverse_pinv M).isSymmetric_comp

/-- Penrose equation `(M⁺ M)* = M⁺ M`. -/
theorem isHermitian_pinv_mul (M : Matrix κ ι ℝ) : (pinv M * M).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same]
  exact (isMoorePenroseInverse_pinv M).isSymmetric_comp'

/-- Penrose equation `(M M⁺)ᵀ = M M⁺` (real form). -/
theorem transpose_mul_pinv (M : Matrix κ ι ℝ) : (M * pinv M)ᵀ = M * pinv M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_pinv M

/-- Penrose equation `(M⁺ M)ᵀ = M⁺ M` (real form). -/
theorem transpose_pinv_mul (M : Matrix κ ι ℝ) : (pinv M * M)ᵀ = pinv M * M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using isHermitian_pinv_mul M

/-! ### Uniqueness and algebraic consequences of the Penrose equations -/

/-- Uniqueness at matrix level: any `B` satisfying the four Penrose equations is `pinv M`. -/
theorem pinv_eq_of_penrose {M : Matrix κ ι ℝ} {B : Matrix ι κ ℝ} (h₁ : M * B * M = M)
    (h₂ : B * M * B = B) (h₃ : (M * B)ᵀ = M * B) (h₄ : (B * M)ᵀ = B * M) : pinv M = B := by
  apply Matrix.toEuclideanLin.injective
  refine (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ ?_ ?_).unique
    (isMoorePenroseInverse_pinv M) |>.symm
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h₃
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h₄

/-- `Mᵀ M M⁺ = Mᵀ` (transpose of `M M⁺ M = M`, using symmetry of `M M⁺`). -/
theorem transpose_mul_mul_pinv (M : Matrix κ ι ℝ) : Mᵀ * M * pinv M = Mᵀ := by
  conv_rhs => rw [← mul_pinv_mul_self M]
  rw [Matrix.transpose_mul, transpose_mul_pinv, Matrix.mul_assoc]

/-- `M⁺ M Mᵀ = Mᵀ` (transpose of `M M⁺ M = M`, using symmetry of `M⁺ M`). -/
theorem pinv_mul_mul_transpose (M : Matrix κ ι ℝ) : pinv M * M * Mᵀ = Mᵀ := by
  conv_rhs => rw [← mul_pinv_mul_self M]
  rw [Matrix.mul_assoc M, Matrix.transpose_mul, transpose_pinv_mul]

/-- `M⁺ = M⁺ (M⁺)ᵀ Mᵀ`. -/
theorem pinv_eq_pinv_mul_pinv_transpose_mul_transpose (M : Matrix κ ι ℝ) :
    pinv M = pinv M * (pinv M)ᵀ * Mᵀ := by
  conv_lhs => rw [← pinv_mul_self_mul_pinv M]
  rw [Matrix.mul_assoc, ← transpose_mul_pinv, Matrix.transpose_mul, Matrix.mul_assoc]

/-- `M⁺ = Mᵀ (M⁺)ᵀ M⁺`. -/
theorem pinv_eq_transpose_mul_pinv_transpose_mul_pinv (M : Matrix κ ι ℝ) :
    pinv M = Mᵀ * (pinv M)ᵀ * pinv M := by
  conv_lhs => rw [← pinv_mul_self_mul_pinv M]
  rw [← transpose_pinv_mul, Matrix.transpose_mul]

/-! ### Vector forms -/

/-- `M M⁺ v = v` for `v ∈ range M`. -/
theorem mul_pinv_mulVec_of_mem_range {M : Matrix κ ι ℝ} {v : κ → ℝ}
    (hv : v ∈ LinearMap.range M.mulVecLin) : M *ᵥ (pinv M *ᵥ v) = v := by
  obtain ⟨y, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- `M⁺ v = 0` when `Mᵀ v = 0` (i.e. `v ⊥ range M`). -/
theorem pinv_mulVec_eq_zero_of_transpose_mulVec {M : Matrix κ ι ℝ} {v : κ → ℝ}
    (hv : Mᵀ *ᵥ v = 0) : pinv M *ᵥ v = 0 := by
  rw [pinv_eq_pinv_mul_pinv_transpose_mul_transpose, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero]

/-- `Mᵀ (v − M M⁺ v) = 0`. -/
theorem transpose_mulVec_sub_mul_pinv (M : Matrix κ ι ℝ) (v : κ → ℝ) :
    Mᵀ *ᵥ (v - M *ᵥ (pinv M *ᵥ v)) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_mul_mul_pinv,
    sub_self]

/-- `M M⁺` is the orthogonal projector onto `range M`: `(v − M M⁺ v) ⬝ᵥ M x = 0`. -/
theorem sub_mul_pinv_dotProduct_mulVec (M : Matrix κ ι ℝ) (v : κ → ℝ) (x : ι → ℝ) :
    (v - M *ᵥ (pinv M *ᵥ v)) ⬝ᵥ (M *ᵥ x) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_mulVec_sub_mul_pinv]
  simp

/-! ### Ranges -/

theorem range_mulVecLin_mul_le {α β γ : Type*} [Fintype β] [Fintype γ] (A : Matrix α β ℝ)
    (B : Matrix β γ ℝ) : LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
  rintro _ ⟨x, rfl⟩
  exact ⟨B *ᵥ x, by simp [Matrix.mulVec_mulVec]⟩

/-- `range M⁺ = range Mᵀ`. -/
theorem range_pinv (M : Matrix κ ι ℝ) :
    LinearMap.range (pinv M).mulVecLin = LinearMap.range Mᵀ.mulVecLin := by
  apply le_antisymm
  · conv_lhs => rw [pinv_eq_transpose_mul_pinv_transpose_mul_pinv, Matrix.mul_assoc]
    exact range_mulVecLin_mul_le _ _
  · conv_lhs => rw [← pinv_mul_mul_transpose, Matrix.mul_assoc]
    exact range_mulVecLin_mul_le _ _

/-- `M⁺ v ∈ range Mᵀ`. -/
theorem pinv_mulVec_mem_range_transpose (M : Matrix κ ι ℝ) (v : κ → ℝ) :
    pinv M *ᵥ v ∈ LinearMap.range Mᵀ.mulVecLin :=
  range_pinv M ▸ ⟨v, rfl⟩

/-! ### Closed forms -/

/-- For `M` with independent columns (`M *ᵥ ·` injective), `M⁺ = (MᵀM)⁻¹ Mᵀ`. -/
theorem pinv_eq_inv_transpose_mul_self_mul_transpose {M : Matrix κ ι ℝ}
    (hM : Function.Injective M.mulVec) : pinv M = (Mᵀ * M)⁻¹ * Mᵀ := by
  have hG : IsUnit (Mᵀ * M) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    apply hM
    have h := Matrix.ker_mulVecLin_transpose_mul_self M
    have hx : x - y ∈ LinearMap.ker (Mᵀ * M).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hxy, sub_self]
    rw [h, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at hx
    exact hx
  have hinv : (Mᵀ * M)⁻¹ * (Mᵀ * M) = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hsymm : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hBM : (Mᵀ * M)⁻¹ * Mᵀ * M = 1 := by rw [Matrix.mul_assoc, hinv]
  apply pinv_eq_of_penrose
  · rw [Matrix.mul_assoc, hBM, Matrix.mul_one]
  · rw [hBM, Matrix.one_mul]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · rw [hBM, Matrix.transpose_one]

/-- A symmetric idempotent matrix is its own pseudo-inverse. -/
theorem pinv_eq_self_of_symm_idem {P : Matrix ι ι ℝ} (hsymm : Pᵀ = P) (hidem : P * P = P) :
    pinv P = P := by
  apply pinv_eq_of_penrose <;> simp [hidem, hsymm]

end SVaiterLib
