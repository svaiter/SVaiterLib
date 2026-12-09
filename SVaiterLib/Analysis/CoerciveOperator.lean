import Mathlib

/-!
# Coercive operators on a finite-dimensional inner product space and their inverses

An operator `A : E →L[ℝ] E` is `μ`-coercive when `μ ‖v‖² ≤ ⟪A v, v⟫` for every `v`. For `μ > 0` on a
finite-dimensional real inner product space:

* `A` is invertible (`coercive_isUnit`) and `Ring.inverse A` is a two-sided inverse
  (`apply_inverse_of_coercive`, `inverse_apply_of_coercive`);
* `‖A⁻¹‖ ≤ 1/μ` (`norm_inverse_le_of_coercive`) and `‖A⁻¹ - B⁻¹‖ ≤ ‖A - B‖/μ²`
  (`norm_inverse_sub_le_of_coercive`);
* the inverse of a coercive self-adjoint operator is self-adjoint (`inner_inverse_comm_of_coercive`).

Originally developed for the formalization of M. Dagréou et al., arXiv:2201.13409v4
(https://github.com/svaiter/dagreou2022bilevel).
-/

open scoped InnerProductSpace RealInnerProductSpace

namespace SVaiterLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {A : E →L[ℝ] E} {μ : ℝ}

/-- A `μ`-coercive operator satisfies `μ ‖v‖ ≤ ‖A v‖`. -/
theorem coercive_lower_bound (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (v : E) : μ * ‖v‖ ≤ ‖A v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := (hA v).trans (real_inner_le_norm (A v) v)
  nlinarith

variable [FiniteDimensional ℝ E]

/-- A `μ`-coercive operator with `μ > 0` on a finite-dimensional space is invertible. -/
theorem coercive_isUnit (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) : IsUnit A := by
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have := coercive_lower_bound hA v
    rw [hv, norm_zero] at this
    have : ‖v‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.1 this
  have hsurj : Function.Surjective A :=
    LinearMap.injective_iff_surjective (f := (A : E →ₗ[ℝ] E)).1 hinj
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, hsurj⟩

/-- `A (A⁻¹ w) = w` for a coercive `A`. -/
theorem apply_inverse_of_coercive (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (w : E) :
    A (Ring.inverse A w) = w := by
  have := Ring.mul_inverse_cancel A (coercive_isUnit hμ hA)
  exact congrArg (fun T : E →L[ℝ] E => T w) this

/-- `A⁻¹ (A w) = w` for a coercive `A`. -/
theorem inverse_apply_of_coercive (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (w : E) :
    Ring.inverse A (A w) = w := by
  have := Ring.inverse_mul_cancel A (coercive_isUnit hμ hA)
  exact congrArg (fun T : E →L[ℝ] E => T w) this

/-- `‖A⁻¹‖ ≤ 1/μ` for a `μ`-coercive `A`. -/
theorem norm_inverse_le_of_coercive (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) :
    ‖Ring.inverse A‖ ≤ 1 / μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h := coercive_lower_bound hA (Ring.inverse A w)
  rw [apply_inverse_of_coercive hμ hA] at h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hμ]
  linarith

/-- `‖A⁻¹ - B⁻¹‖ ≤ ‖A - B‖/μ²` for `μ`-coercive `A`, `B` (from `A⁻¹ - B⁻¹ = A⁻¹ (B - A) B⁻¹`). -/
theorem norm_inverse_sub_le_of_coercive {B : E →L[ℝ] E} (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (hB : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫) :
    ‖Ring.inverse A - Ring.inverse B‖ ≤ 1 / μ ^ 2 * ‖A - B‖ := by
  have hAu := coercive_isUnit hμ hA
  have hBu := coercive_isUnit hμ hB
  have key : Ring.inverse A - Ring.inverse B = Ring.inverse A * (B - A) * Ring.inverse B := by
    have h1 : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hAu
    have h2 : B * Ring.inverse B = 1 := Ring.mul_inverse_cancel B hBu
    rw [mul_sub, sub_mul, h1, one_mul, mul_assoc, h2, mul_one]
  rw [key]
  calc ‖Ring.inverse A * (B - A) * Ring.inverse B‖
      ≤ ‖Ring.inverse A‖ * ‖B - A‖ * ‖Ring.inverse B‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 / μ * ‖B - A‖ * (1 / μ) := by
        gcongr
        · exact norm_inverse_le_of_coercive hμ hA
        · exact norm_inverse_le_of_coercive hμ hB
    _ = 1 / μ ^ 2 * ‖A - B‖ := by rw [norm_sub_rev]; ring

/-- The inverse of a coercive self-adjoint operator is self-adjoint:
`⟪A⁻¹ a, b⟫ = ⟪a, A⁻¹ b⟫`. -/
theorem inner_inverse_comm_of_coercive (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫)
    (hsymm : ∀ u w, ⟪A u, w⟫ = ⟪u, A w⟫) (a b : E) :
    ⟪Ring.inverse A a, b⟫ = ⟪a, Ring.inverse A b⟫ := by
  conv_lhs => rw [← apply_inverse_of_coercive hμ hA b]
  rw [← hsymm, apply_inverse_of_coercive hμ hA]

end SVaiterLib
