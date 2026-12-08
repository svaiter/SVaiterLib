import SVaiterLib.OnlineLearning.ExpertAggregation

/-!
# Regret against a fixed mixture, averaged over the rounds

* `sum_range_sub_le_regret`: the cumulated advantage of a fixed mixture `q` over the forecaster is at most
  the regret.
* `sum_range_sub_div_le`: if `regret ≤ K √(log |E| · M)`, the average advantage over the first `M` rounds is at
  most `K √(log |E| / M)` (the form in which the paper uses its regret assumptions).

Originally developed for the formalization of S. Jaffard et al., arXiv:2405.18828v2
(https://github.com/svaiter/jaffard2026chani); "the paper" and TeX line numbers below refer to that source.
-/

open Real Finset

namespace OnlineLearning

variable {E : Type*} [Fintype E]

/-- The cumulated advantage of a fixed mixture `q ∈ 𝒫_E` over the forecaster after `M` rounds is at most the
regret. -/
lemma sum_range_sub_le_regret [Nonempty E] (f : Aggregator E) (g : ℕ → E → ℝ) (M : ℕ)
    {q : E → ℝ} (hq : q ∈ ProbSimplex E) :
    ∑ m ∈ range M, (∑ e, q e * g m e - ∑ e, run f g m e * g m e) ≤ regret f g M := by
  have h := sum_mul_cumExpert_sub_le_regret hq f g M
  rw [cumGain_eq_sum] at h
  rw [Finset.sum_sub_distrib]
  refine le_of_eq_of_le ?_ h
  congr 1
  simp only [cumExpert, Finset.mul_sum]
  exact Finset.sum_comm

/-- `√(L x) / x = √(L / x)` for `x ≥ 0`. -/
lemma sqrt_mul_div_self (L : ℝ) {x : ℝ} (hx : 0 ≤ x) : √(L * x) / x = √(L / x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [show L / x = L * x / x ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hx.le]

/-- **Averaged regret bound.** If the regret after `M` rounds is at most `K √(log |E| · M)`, then the average
advantage over these rounds of any fixed mixture `q ∈ 𝒫_E` over the forecaster is at most `K √(log |E| / M)`
(both sides are `0` when `M = 0`). -/
lemma sum_range_sub_div_le [Nonempty E] (f : Aggregator E) (g : ℕ → E → ℝ) (M : ℕ) {K : ℝ}
    (hR : regret f g M ≤ K * √(log (Fintype.card E) * M)) {q : E → ℝ} (hq : q ∈ ProbSimplex E) :
    (∑ m ∈ range M, (∑ e, q e * g m e - ∑ e, run f g m e * g m e)) / M ≤
      K * √(log (Fintype.card E) / M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← sqrt_mul_div_self _ hMpos.le, mul_div_assoc', div_le_div_iff_of_pos_right hMpos]
  exact (sum_range_sub_le_regret f g M hq).trans hR

end OnlineLearning
