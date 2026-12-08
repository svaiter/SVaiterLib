import SVaiterLib.Matrix.Norms

/-!
# Existence of minimizers

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

* A function continuous on a subspace `V` of a finite-dimensional real normed space and coercive on `V` attains
  its minimum on `V` (`exists_isMinOn_submodule_of_coercive`).
* Continuity of `l1`, `l2` (`SVaiterLib.Matrix.Norms`).
-/

open Metric Set Filter
open scoped Matrix

namespace SVaiterLib

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function continuous on a subspace `V` of a finite-dimensional space and coercive on `V`
(`f x → +∞` as `‖x‖ → ∞` in `V`) attains its minimum on `V`. -/
theorem exists_isMinOn_submodule_of_coercive (f : E → ℝ) (V : Submodule ℝ E) (hf : ContinuousOn f V)
    (hcoer : ∀ C : ℝ, ∃ R : ℝ, ∀ x ∈ V, R ≤ ‖x‖ → C ≤ f x) :
    ∃ x ∈ V, ∀ z ∈ V, f x ≤ f z := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨R, hR⟩ := hcoer (f 0)
  set K : Set E := (V : Set E) ∩ closedBall 0 (max R 0)
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_left V.closed_of_finiteDimensional
  have h0K : (0 : E) ∈ K := ⟨V.zero_mem, by simp⟩
  obtain ⟨x, hxK, hx⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ (hf.mono inter_subset_left)
  refine ⟨x, hxK.1, fun z hz => ?_⟩
  by_cases hzK : z ∈ closedBall (0 : E) (max R 0)
  · exact hx ⟨hz, hzK⟩
  · have hz' : R ≤ ‖z‖ := by
      simp only [mem_closedBall, dist_zero_right, not_le] at hzK
      exact (le_max_left _ _).trans hzK.le
    exact (hx h0K).trans (hR z hz hz')

end Generic

variable {ι : Type*} [Fintype ι]

/-- `‖·‖₂` is continuous. -/
theorem continuous_l2 : Continuous (l2 : (ι → ℝ) → ℝ) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

/-- `‖·‖₁` is continuous. -/
theorem continuous_l1 : Continuous (l1 : (ι → ℝ) → ℝ) := by
  unfold l1; fun_prop

end SVaiterLib
