import Mathlib

/-!
# Two-sided Hoeffding inequality with a finite union bound

* `measureReal_abs_sum_sub_integral_ge_le`: two-sided Hoeffding for a finite family of independent bounded
  variables, `P(ε ≤ |∑ Y - E ∑ Y|) ≤ 2 exp (-2 ε² / ∑ (hi - lo)²)`.
* `measureReal_exists_abs_sum_sub_integral_ge_le`: union bound over a finset `P` of such families with common
  interval lengths; `measureReal_exists_abs_sum_sub_integral_ge_le_alpha`: the same with the deviation chosen so
  that the bad event has probability `≤ α` (convenient form, e.g. applied conditionally on the past rounds).
* `hoeffding_union` (paper's Prop 25, `prop prelim hoef`, TeX l. 1461–1472), unconditional form with
  deterministic finite `E, F` and variables in intervals of length `1`.

All from Mathlib's `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` and
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`.

Originally developed for the formalization of S. Jaffard et al., arXiv:2405.18828v2
(https://github.com/svaiter/jaffard2026chani); "the paper" and TeX line numbers below refer to that source.
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace SVaiterLib.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Two-sided Hoeffding inequality.** For independent measurable `Y i` with `Y i ∈ [lo i, hi i]` a.s.
and `ε ≥ 0`: `P(ε ≤ |∑ Y i - E[∑ Y i]|) ≤ 2 exp (-2 ε² / ∑ (hi i - lo i)²)`. -/
theorem measureReal_abs_sum_sub_integral_ge_le [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) {lo hi : ι → ℝ}
    (hY : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (lo i) (hi i)) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i, Y i ω - ∫ ω', ∑ i, Y i ω' ∂μ|} ≤
      2 * exp (-2 * ε ^ 2 / ∑ i, (hi i - lo i) ^ 2) := by
  set m : ι → ℝ := fun i => ∫ ω, Y i ω ∂μ with hm
  have hint : ∀ i, Integrable (Y i) μ := fun i => Integrable.of_mem_Icc _ _ (hmeas i).aemeasurable (hY i)
  have hsumint : ∫ ω', ∑ i, Y i ω' ∂μ = ∑ i, m i := integral_finsetSum _ fun i _ => hint i
  -- centered variables, and their negations
  let Yc : ι → Ω → ℝ := fun i ω => Y i ω - m i
  let Yn : ι → Ω → ℝ := fun i ω => -(Y i ω - m i)
  have hsubG : ∀ i, HasSubgaussianMGF (Yc i) ((‖hi i - lo i‖₊ / 2) ^ 2) μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable (hY i)
  have hsubGn : ∀ i, HasSubgaussianMGF (Yn i) ((‖hi i - lo i‖₊ / 2) ^ 2) μ := fun i => (hsubG i).neg
  have hindc : iIndepFun Yc μ :=
    hind.comp (fun i x => x - m i) (fun i => measurable_id.sub_const _)
  have hindn : iIndepFun Yn μ :=
    hind.comp (fun i x => -(x - m i)) (fun i => (measurable_id.sub_const _).neg)
  have hc : (((∑ i, (‖hi i - lo i‖₊ / 2) ^ 2 : NNReal)) : ℝ) = (∑ i, (hi i - lo i) ^ 2) / 4 := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [div_pow, sq_abs]; ring
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindc (s := Finset.univ)
    (fun i _ => hsubG i) hε
  have hlow := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindn (s := Finset.univ)
    (fun i _ => hsubGn i) hε
  rw [hc] at hup hlow
  have hexp : ∀ s : ℝ, -ε ^ 2 / (2 * (s / 4)) = -2 * ε ^ 2 / s := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · field_simp; ring
  rw [hexp] at hup hlow
  have hsub : {ω | ε ≤ |∑ i, Y i ω - ∫ ω', ∑ i, Y i ω' ∂μ|} ⊆
      {ω | ε ≤ ∑ i, Yc i ω} ∪ {ω | ε ≤ ∑ i, Yn i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hsumint] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Yc, Yn, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rcases le_abs'.1 hω with h | h
    · right; linarith
    · left; exact h
  calc μ.real {ω | ε ≤ |∑ i, Y i ω - ∫ ω', ∑ i, Y i ω' ∂μ|}
      ≤ μ.real ({ω | ε ≤ ∑ i, Yc i ω} ∪ {ω | ε ≤ ∑ i, Yn i ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ ∑ i, Yc i ω} + μ.real {ω | ε ≤ ∑ i, Yn i ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **Hoeffding + union bound over a finset of families.** For each `k ∈ P`, `(Y k i)_i` are independent,
measurable, with `Y k i ∈ [lo k i, lo k i + len i]` a.s. (interval lengths independent of `k`). Then
`P(∃ k ∈ P, ε ≤ |∑ i, Y k i - E ∑ i, Y k i|) ≤ |P| * 2 exp (-2 ε² / ∑ len i²)`. -/
theorem measureReal_exists_abs_sum_sub_integral_ge_le [IsProbabilityMeasure μ] {κ ι : Type*} [Fintype ι]
    (P : Finset κ) {Y : κ → ι → Ω → ℝ} (hmeas : ∀ k ∈ P, ∀ i, Measurable (Y k i))
    (hind : ∀ k ∈ P, iIndepFun (Y k) μ) {lo : κ → ι → ℝ} {len : ι → ℝ}
    (hY : ∀ k ∈ P, ∀ i, ∀ᵐ ω ∂μ, Y k i ω ∈ Set.Icc (lo k i) (lo k i + len i)) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ∈ P, ε ≤ |∑ i, Y k i ω - ∫ ω', ∑ i, Y k i ω' ∂μ|} ≤
      P.card * (2 * exp (-2 * ε ^ 2 / ∑ i, len i ^ 2)) := by
  have hset : {ω | ∃ k ∈ P, ε ≤ |∑ i, Y k i ω - ∫ ω', ∑ i, Y k i ω' ∂μ|} =
      ⋃ k ∈ P, {ω | ε ≤ |∑ i, Y k i ω - ∫ ω', ∑ i, Y k i ω' ∂μ|} := by
    ext ω; simp
  rw [hset]
  refine (measureReal_biUnion_finset_le P _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk => ?_
  have := measureReal_abs_sum_sub_integral_ge_le (hmeas k hk) (hind k hk) (hY k hk) hε
  simpa only [add_sub_cancel_left] using this

/-- **Hoeffding + union bound, level-`α` form.** Same hypotheses; with
`ε = √((∑ len i²) / 2 * log (2 |P| / α))` the bad event has probability at most `α`. -/
theorem measureReal_exists_abs_sum_sub_integral_ge_le_alpha [IsProbabilityMeasure μ] {κ ι : Type*}
    [Fintype ι] (P : Finset κ) {Y : κ → ι → Ω → ℝ} (hmeas : ∀ k ∈ P, ∀ i, Measurable (Y k i))
    (hind : ∀ k ∈ P, iIndepFun (Y k) μ) {lo : κ → ι → ℝ} {len : ι → ℝ}
    (hY : ∀ k ∈ P, ∀ i, ∀ᵐ ω ∂μ, Y k i ω ∈ Set.Icc (lo k i) (lo k i + len i))
    (hlen : 0 < ∑ i, len i ^ 2) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    μ.real {ω | ∃ k ∈ P, √((∑ i, len i ^ 2) / 2 * log (2 * P.card / α)) ≤
      |∑ i, Y k i ω - ∫ ω', ∑ i, Y k i ω' ∂μ|} ≤ α := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [hα.le]
  set s := ∑ i, len i ^ 2
  have hx : 1 < 2 * (P.card : ℝ) / α := by
    rw [lt_div_iff₀ hα]
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hP.card_pos
    linarith
  have hlog : 0 < log (2 * P.card / α) := Real.log_pos hx
  refine (measureReal_exists_abs_sum_sub_integral_ge_le P hmeas hind hY (Real.sqrt_nonneg _)).trans
    (le_of_eq ?_)
  rw [Real.sq_sqrt (by positivity)]
  have : -2 * (s / 2 * log (2 * P.card / α)) / s = -log (2 * P.card / α) := by field_simp
  rw [this, Real.exp_neg, Real.exp_log (by positivity)]
  have : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  field_simp

/-- **Prop 25** (`prop prelim hoef`, TeX l. 1461–1472), unconditional form: `E, F` are deterministic finite
types (the paper's random sets measurable w.r.t. a σ-algebra `𝒢`, with conditional independence, are handled
by applying this conditionally), the variables `Z e f a b` lie in an interval of length `1`
(`[lo, lo + 1]`; the paper's "bounded by `1`", see the remark), and for each `(e, f)` the family
`(Z e f a b)_{a, b}` is independent. Then with probability at least `1 - α`, for all `e, f`,
`|∑_a ⟨Z e f a b⟩_b - E[∑_a ⟨Z e f a b⟩_b]| < √(A / (2B) · log (2 |E| |F| / α))`. -/
theorem hoeffding_union [IsProbabilityMeasure μ] {E F : Type*} [Fintype E] [Fintype F] {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (Z : E → F → Fin A → Fin B → Ω → ℝ)
    (hmeas : ∀ e f a b, Measurable (Z e f a b))
    (hind : ∀ e f, iIndepFun (fun ab : Fin A × Fin B => Z e f ab.1 ab.2) μ)
    (lo : E → F → Fin A → Fin B → ℝ)
    (hZ : ∀ e f a b, ∀ᵐ ω ∂μ, Z e f a b ω ∈ Set.Icc (lo e f a b) (lo e f a b + 1))
    {α : ℝ} (hα : 0 < α) :
    1 - α ≤ μ.real {ω | ∀ e f, |∑ a, (∑ b, Z e f a b ω) / B - ∫ ω', ∑ a, (∑ b, Z e f a b ω') / B ∂μ| <
      √(A / (2 * B) * log (2 * Fintype.card E * Fintype.card F / α))} := by
  set good := {ω | ∀ e f, |∑ a, (∑ b, Z e f a b ω) / B - ∫ ω', ∑ a, (∑ b, Z e f a b ω') / B ∂μ| <
      √(A / (2 * B) * log (2 * Fintype.card E * Fintype.card F / α))} with hgood
  rcases le_or_gt 1 α with hα1 | hα1
  · linarith [measureReal_nonneg (μ := μ) (s := good)]
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  -- the families indexed by `k = (e, f)`, variables indexed by `(a, b)`
  let Y : E × F → Fin A × Fin B → Ω → ℝ := fun k ab ω => Z k.1 k.2 ab.1 ab.2 ω / B
  have hYsum : ∀ e f ω, ∑ ab, Y (e, f) ab ω = ∑ a, (∑ b, Z e f a b ω) / B := by
    intro e f ω
    rw [Fintype.sum_prod_type]
    simp only [Y, Finset.sum_div]
  have hbad := measureReal_exists_abs_sum_sub_integral_ge_le_alpha (μ := μ) (Finset.univ : Finset (E × F))
    (Y := Y) (lo := fun k ab => lo k.1 k.2 ab.1 ab.2 / B) (len := fun _ => 1 / (B : ℝ))
    (fun k _ ab => (hmeas _ _ _ _).div_const _)
    (fun k _ => (hind k.1 k.2).comp (fun _ x => x / B) (fun _ => measurable_id.div_const _))
    (fun k _ ab => by
      filter_upwards [hZ k.1 k.2 ab.1 ab.2] with ω hω
      refine ⟨div_le_div_of_nonneg_right hω.1 hBpos.le, ?_⟩
      rw [← add_div]; exact div_le_div_of_nonneg_right hω.2 hBpos.le)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; positivity)
    hα hα1
  have hs : (∑ _ab : Fin A × Fin B, (1 / (B : ℝ)) ^ 2) / 2 = (A : ℝ) / (2 * B) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hcard : ((Finset.univ : Finset (E × F)).card : ℝ) = Fintype.card E * Fintype.card F := by
    simp [Finset.card_univ, Fintype.card_prod]
  rw [hs, hcard, ← mul_assoc] at hbad
  -- the bad event is the complement of `good`
  have hcompl : goodᶜ ⊆ {ω | ∃ k ∈ (Finset.univ : Finset (E × F)),
      √(A / (2 * B) * log (2 * Fintype.card E * Fintype.card F / α)) ≤
        |∑ ab, Y k ab ω - ∫ ω', ∑ ab, Y k ab ω' ∂μ|} := by
    intro ω hω
    simp only [hgood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨e, f, h⟩ := hω
    refine ⟨(e, f), Finset.mem_univ _, ?_⟩
    simp only [hYsum]
    exact h
  have h1 : μ.real Set.univ ≤ μ.real good + μ.real goodᶜ := by
    rw [← Set.union_compl_self good]; exact measureReal_union_le _ _
  rw [probReal_univ] at h1
  linarith [measureReal_mono (μ := μ) hcompl]

end SVaiterLib.Probability
