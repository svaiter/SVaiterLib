import SVaiterLib.Matrix.Orthogonal

/-!
# Inverse of `ΦᵀΦ` on a subspace (Galerkin form)

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

For a subspace `V ⊆ ι → ℝ` on which `Φ` is injective and a matrix `U` with injective columns spanning `V`, the
matrix `galerkin Φ U = U (UᵀΦᵀΦU)⁻¹ Uᵀ` is the inverse of `ΦᵀΦ` restricted to `V`: `galerkin Φ U v` is the
unique `z ∈ V` with `ΦᵀΦz − v ⊥ V`. Consequently it does not depend on `U`. All statements use `⬝ᵥ` and `*ᵥ`.
-/

open scoped Matrix

namespace SVaiterLib

variable {ι κ k : Type*} [Fintype ι] [Fintype κ] [Fintype k] [DecidableEq k]

/-- `U (UᵀΦᵀΦU)⁻¹ Uᵀ` (`Matrix.inv`, junk `0` for the inverse when the Gram matrix is singular). -/
noncomputable def galerkin (Φ : Matrix κ ι ℝ) (U : Matrix ι k ℝ) : Matrix ι ι ℝ :=
  U * (Uᵀ * Φᵀ * Φ * U)⁻¹ * Uᵀ

/-- `(Φx) ⬝ᵥ (Φx) = (ΦᵀΦx) ⬝ᵥ x`. -/
theorem transpose_mulVec_mulVec_dotProduct (Φ : Matrix κ ι ℝ) (x : ι → ℝ) :
    (Φᵀ *ᵥ (Φ *ᵥ x)) ⬝ᵥ x = (Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x) :=
  (dotProduct_mulVec_eq_transpose Φ (Φ *ᵥ x) x).symm

omit [DecidableEq k] in
/-- The Gram matrix `UᵀΦᵀΦU` is positive definite when `U` is injective and `Φ` is injective on `range U`. -/
theorem gram_posDef {Φ : Matrix κ ι ℝ} {U : Matrix ι k ℝ} (hU : Function.Injective U.mulVec)
    (hΦ : ∀ c, Φ *ᵥ (U *ᵥ c) = 0 → U *ᵥ c = 0) : (Uᵀ * Φᵀ * Φ * U).PosDef := by
  have hG : Uᵀ * Φᵀ * Φ * U = (Φ * U)ᴴ * (Φ * U) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hG, (Matrix.posSemidef_conjTranspose_mul_self _).posDef_iff_mulVec_injective]
  intro a b hab
  have h0 : ((Φ * U)ᴴ * (Φ * U)) *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero, ← Matrix.mulVec_mulVec] at h0
  have h1 := hΦ _ h0
  rw [Matrix.mulVec_sub, sub_eq_zero] at h1
  exact hU h1

theorem isUnit_det_gram {Φ : Matrix κ ι ℝ} {U : Matrix ι k ℝ} (hU : Function.Injective U.mulVec)
    (hΦ : ∀ c, Φ *ᵥ (U *ᵥ c) = 0 → U *ᵥ c = 0) : IsUnit (Uᵀ * Φᵀ * Φ * U).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (gram_posDef hU hΦ).isUnit

/-- `galerkin Φ U v ∈ range U` (no hypothesis). -/
theorem galerkin_mulVec_eq (Φ : Matrix κ ι ℝ) (U : Matrix ι k ℝ) (v : ι → ℝ) :
    galerkin Φ U *ᵥ v = U *ᵥ ((Uᵀ * Φᵀ * Φ * U)⁻¹ *ᵥ (Uᵀ *ᵥ v)) := by
  simp only [galerkin, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `galerkin Φ U` is symmetric (no hypothesis). -/
theorem galerkin_transpose (Φ : Matrix κ ι ℝ) (U : Matrix ι k ℝ) : (galerkin Φ U)ᵀ = galerkin Φ U := by
  simp only [galerkin, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    Matrix.mul_assoc]

/-- Galerkin orthogonality: `Uᵀ (ΦᵀΦ galerkin v − v) = 0` when the Gram matrix is invertible. -/
theorem transpose_mulVec_galerkin_sub {Φ : Matrix κ ι ℝ} {U : Matrix ι k ℝ}
    (hdet : IsUnit (Uᵀ * Φᵀ * Φ * U).det) (v : ι → ℝ) :
    Uᵀ *ᵥ (Φᵀ *ᵥ (Φ *ᵥ (galerkin Φ U *ᵥ v)) - v) = 0 := by
  rw [galerkin_mulVec_eq, Matrix.mulVec_sub, sub_eq_zero]
  simp only [Matrix.mulVec_mulVec]
  rw [show Uᵀ * (Φᵀ * (Φ * (U * ((Uᵀ * Φᵀ * Φ * U)⁻¹ * Uᵀ)))) = Uᵀ * Φᵀ * Φ * U * (Uᵀ * Φᵀ * Φ * U)⁻¹ * Uᵀ by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Galerkin orthogonality in dot-product form: `(ΦᵀΦ galerkin v − v) ⬝ᵥ U c = 0`. -/
theorem galerkin_sub_dotProduct {Φ : Matrix κ ι ℝ} {U : Matrix ι k ℝ}
    (hdet : IsUnit (Uᵀ * Φᵀ * Φ * U).det) (v : ι → ℝ) (c : k → ℝ) :
    (Φᵀ *ᵥ (Φ *ᵥ (galerkin Φ U *ᵥ v)) - v) ⬝ᵥ (U *ᵥ c) = 0 := by
  rw [dotProduct_mulVec_eq_transpose, transpose_mulVec_galerkin_sub hdet, zero_dotProduct]

/-- Uniqueness: on a subspace `V` where `Φ` is injective, at most one `z ∈ V` has `ΦᵀΦz − v ⊥ V`. -/
theorem eq_of_galerkin_orth {Φ : Matrix κ ι ℝ} {V : Submodule ℝ (ι → ℝ)}
    (hΦ : ∀ x ∈ V, Φ *ᵥ x = 0 → x = 0) {v z z' : ι → ℝ} (hz : z ∈ V) (hz' : z' ∈ V)
    (h : ∀ g ∈ V, (Φᵀ *ᵥ (Φ *ᵥ z) - v) ⬝ᵥ g = 0) (h' : ∀ g ∈ V, (Φᵀ *ᵥ (Φ *ᵥ z') - v) ⬝ᵥ g = 0) :
    z = z' := by
  have hd : z - z' ∈ V := V.sub_mem hz hz'
  have h0 : (Φᵀ *ᵥ (Φ *ᵥ (z - z'))) ⬝ᵥ (z - z') = 0 := by
    have e : Φᵀ *ᵥ (Φ *ᵥ (z - z')) = (Φᵀ *ᵥ (Φ *ᵥ z) - v) - (Φᵀ *ᵥ (Φ *ᵥ z') - v) := by
      simp only [Matrix.mulVec_sub]; abel
    rw [e, sub_dotProduct, h _ hd, h' _ hd, sub_zero]
  rw [transpose_mulVec_mulVec_dotProduct, dotProduct_self_eq_zero] at h0
  exact sub_eq_zero.mp (hΦ _ hd h0)

section Range

variable {Φ : Matrix κ ι ℝ} {U : Matrix ι k ℝ} {V : Submodule ℝ (ι → ℝ)}

omit [DecidableEq k] in
theorem gram_posDef_of_range (hU : Function.Injective U.mulVec)
    (hV : LinearMap.range U.mulVecLin = V) (hΦ : ∀ x ∈ V, Φ *ᵥ x = 0 → x = 0) :
    (Uᵀ * Φᵀ * Φ * U).PosDef :=
  gram_posDef hU fun c hc => hΦ _ (hV ▸ ⟨c, rfl⟩) hc

omit [Fintype ι] [DecidableEq k] in
theorem mulVec_mem_of_range (hV : LinearMap.range U.mulVecLin = V) (c : k → ℝ) : U *ᵥ c ∈ V :=
  hV ▸ ⟨c, rfl⟩

/-- `galerkin Φ U v ∈ V`. -/
theorem galerkin_mulVec_mem (hV : LinearMap.range U.mulVecLin = V) (v : ι → ℝ) : galerkin Φ U *ᵥ v ∈ V := by
  rw [galerkin_mulVec_eq]; exact mulVec_mem_of_range hV _

/-- `ΦᵀΦ galerkin v − v ⊥ V`. -/
theorem galerkin_orth (hU : Function.Injective U.mulVec) (hV : LinearMap.range U.mulVecLin = V)
    (hΦ : ∀ x ∈ V, Φ *ᵥ x = 0 → x = 0) (v : ι → ℝ) :
    ∀ g ∈ V, (Φᵀ *ᵥ (Φ *ᵥ (galerkin Φ U *ᵥ v)) - v) ⬝ᵥ g = 0 := by
  intro g hg
  rw [← hV] at hg
  obtain ⟨c, rfl⟩ := hg
  exact galerkin_sub_dotProduct
    ((Matrix.isUnit_iff_isUnit_det _).mp (gram_posDef_of_range hU hV hΦ).isUnit) v c

/-- Characterization: `z = galerkin Φ U v ↔ z ∈ V ∧ ΦᵀΦz − v ⊥ V`. -/
theorem eq_galerkin_mulVec_iff (hU : Function.Injective U.mulVec) (hV : LinearMap.range U.mulVecLin = V)
    (hΦ : ∀ x ∈ V, Φ *ᵥ x = 0 → x = 0) (v z : ι → ℝ) :
    z = galerkin Φ U *ᵥ v ↔ z ∈ V ∧ ∀ g ∈ V, (Φᵀ *ᵥ (Φ *ᵥ z) - v) ⬝ᵥ g = 0 := by
  constructor
  · rintro rfl
    exact ⟨galerkin_mulVec_mem hV v, galerkin_orth hU hV hΦ v⟩
  · rintro ⟨hz, h⟩
    exact eq_of_galerkin_orth hΦ hz (galerkin_mulVec_mem hV v) h (galerkin_orth hU hV hΦ v)

/-- Independence of the spanning matrix: two injective matrices with the same range `V` give the same
`galerkin`. -/
theorem galerkin_eq_galerkin {k' : Type*} [Fintype k'] [DecidableEq k'] {U' : Matrix ι k' ℝ}
    (hU : Function.Injective U.mulVec) (hV : LinearMap.range U.mulVecLin = V)
    (hU' : Function.Injective U'.mulVec) (hV' : LinearMap.range U'.mulVecLin = V)
    (hΦ : ∀ x ∈ V, Φ *ᵥ x = 0 → x = 0) : galerkin Φ U' = galerkin Φ U := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  exact (eq_galerkin_mulVec_iff hU hV hΦ v _).mpr
    ⟨galerkin_mulVec_mem hV' v, galerkin_orth hU' hV' hΦ v⟩

end Range

end SVaiterLib
