import Mathlib

/-!
# Softmax on a finite type

* `ProbSimplex α`, `SimplexOn s`: probability vectors (on a `Fintype`, resp. supported on a `Finset`).
* `softmax x a = exp (x a) / ∑ b, exp (x b)` and its masked version `softmaxOn s x`.
* `softmax_argmax_concentration` (paper's Prop 26, `prop prelim EWA`): concentration on the argmax set.
* `sum_sq_softmax_sub_le`, `lipschitzWith_softmax_smul` (paper's Prop 27, `prop iaf`):
  `x ↦ softmax (η • x)` is `|η|`-Lipschitz for the Euclidean norm.

Originally developed for the formalization of S. Jaffard et al., arXiv:2405.18828v2
(https://github.com/svaiter/jaffard2026chani); "the paper" and TeX line numbers below refer to that source.
-/

open Real Finset

namespace OnlineLearning

variable {α : Type*}

/-! ## Probability vectors -/

/-- Probability vectors on a finite type. -/
def ProbSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

/-- Probability vectors supported on the finset `s`. -/
def SimplexOn (s : Finset α) : Set (α → ℝ) :=
  {w | (∀ a, 0 ≤ w a) ∧ (∀ a, a ∉ s → w a = 0) ∧ ∑ a ∈ s, w a = 1}

lemma le_one_of_mem_probSimplex [Fintype α] {w : α → ℝ} (hw : w ∈ ProbSimplex α) (a : α) :
    w a ≤ 1 := by
  rw [← hw.2]
  exact Finset.single_le_sum (fun b _ => hw.1 b) (Finset.mem_univ a)

/-! ## Softmax -/

/-- `softmax x a = exp (x a) / ∑ b, exp (x b)`. -/
noncomputable def softmax [Fintype α] (x : α → ℝ) : α → ℝ :=
  fun a => exp (x a) / ∑ b, exp (x b)

/-- Masked softmax: softmax of `x` restricted to `s`, and `0` outside `s`. -/
noncomputable def softmaxOn [DecidableEq α] (s : Finset α) (x : α → ℝ) : α → ℝ :=
  fun a => if a ∈ s then exp (x a) / ∑ b ∈ s, exp (x b) else 0

section Fintype

variable [Fintype α]

lemma sum_exp_pos [Nonempty α] (x : α → ℝ) : 0 < ∑ b, exp (x b) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma softmax_apply (x : α → ℝ) (a : α) : softmax x a = exp (x a) / ∑ b, exp (x b) := rfl

lemma softmax_pos [Nonempty α] (x : α → ℝ) (a : α) : 0 < softmax x a :=
  div_pos (exp_pos _) (sum_exp_pos x)

lemma softmax_nonneg (x : α → ℝ) (a : α) : 0 ≤ softmax x a :=
  div_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ => (exp_pos _).le)

lemma sum_softmax [Nonempty α] (x : α → ℝ) : ∑ a, softmax x a = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (sum_exp_pos x).ne'

lemma softmax_mem [Nonempty α] (x : α → ℝ) : softmax x ∈ ProbSimplex α :=
  ⟨softmax_nonneg x, sum_softmax x⟩

lemma softmax_le_one [Nonempty α] (x : α → ℝ) (a : α) : softmax x a ≤ 1 :=
  le_one_of_mem_probSimplex (softmax_mem x) a

/-- Softmax is invariant under adding a constant. -/
lemma softmax_add_const (x : α → ℝ) (c : ℝ) : softmax (fun a => x a + c) = softmax x := by
  funext a
  simp only [softmax, exp_add, ← Finset.sum_mul]
  by_cases h : ∑ b, exp (x b) = 0
  · simp [h]
  · field_simp

/-- Softmax of a constant vector is uniform. -/
lemma softmax_const (c : ℝ) (a : α) : softmax (fun _ : α => c) a = 1 / Fintype.card α := by
  simp only [softmax, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card α : ℝ) = 0
  · simp [h]
  · field_simp

end Fintype

section Masked

variable [DecidableEq α]

lemma softmaxOn_of_mem {s : Finset α} (x : α → ℝ) {a : α} (ha : a ∈ s) :
    softmaxOn s x a = exp (x a) / ∑ b ∈ s, exp (x b) := by simp [softmaxOn, ha]

lemma softmaxOn_of_not_mem {s : Finset α} (x : α → ℝ) {a : α} (ha : a ∉ s) :
    softmaxOn s x a = 0 := by simp [softmaxOn, ha]

lemma softmaxOn_nonneg (s : Finset α) (x : α → ℝ) (a : α) : 0 ≤ softmaxOn s x a := by
  unfold softmaxOn
  split_ifs
  · exact div_nonneg (exp_pos _).le (Finset.sum_nonneg fun b _ => (exp_pos _).le)
  · exact le_rfl

lemma sum_softmaxOn {s : Finset α} (hs : s.Nonempty) (x : α → ℝ) : ∑ a ∈ s, softmaxOn s x a = 1 := by
  rw [Finset.sum_congr rfl (fun a ha => softmaxOn_of_mem x ha), ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun b _ => exp_pos (x b)) hs).ne'

lemma softmaxOn_mem {s : Finset α} (hs : s.Nonempty) (x : α → ℝ) : softmaxOn s x ∈ SimplexOn s :=
  ⟨softmaxOn_nonneg s x, fun _ ha => softmaxOn_of_not_mem x ha, sum_softmaxOn hs x⟩

lemma softmaxOn_univ [Fintype α] (x : α → ℝ) : softmaxOn Finset.univ x = softmax x := by
  funext a; simp [softmaxOn, softmax]

/-- On `s`, the masked softmax is the softmax of the restriction to the subtype `s`. -/
lemma softmaxOn_eq_softmax_subtype (s : Finset α) (x : α → ℝ) (a : s) :
    softmaxOn s x a = softmax (fun b : s => x b) a := by
  rw [softmaxOn_of_mem x a.2, softmax_apply]
  congr 1
  exact (Finset.sum_coe_sort s (fun b => exp (x b))).symm

end Masked

/-! ## Prop 26: concentration of softmax on the argmax set -/

section Argmax

variable [Fintype α] [Nonempty α]

/-- The set of maximizers of `A` (the paper's `E := argmax_i A^i`). -/
noncomputable def argmaxSet (A : α → ℝ) : Finset α :=
  open Classical in Finset.univ.filter (fun i => A i = Finset.univ.sup' Finset.univ_nonempty A)

lemma mem_argmaxSet {A : α → ℝ} {i : α} :
    i ∈ argmaxSet A ↔ A i = Finset.univ.sup' Finset.univ_nonempty A := by
  classical
  simp [argmaxSet]

lemma argmaxSet_nonempty (A : α → ℝ) : (argmaxSet A).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty A
  exact ⟨i, mem_argmaxSet.2 hi.symm⟩

lemma le_sup'_univ (A : α → ℝ) (i : α) : A i ≤ Finset.univ.sup' Finset.univ_nonempty A :=
  Finset.le_sup' A (Finset.mem_univ i)

/-- **Prop 26, first case** (`prop prelim EWA`, TeX l. 1497–1504): if every index is a maximizer,
softmax is uniform (for any temperature `s`). -/
theorem softmax_smul_of_argmaxSet_eq_univ (A : α → ℝ) (s : ℝ) (hE : argmaxSet A = Finset.univ)
    (i : α) : softmax (s • A) i = 1 / Fintype.card α := by
  have : s • A = fun _ => s * Finset.univ.sup' Finset.univ_nonempty A := by
    funext j
    have hj : j ∈ argmaxSet A := hE ▸ Finset.mem_univ j
    simp [mem_argmaxSet.1 hj]
  rw [this, softmax_const]

/-- **Prop 26, general form.** If every non-maximizer of `A` is below the maximum by at least `Δ`
(any real `Δ`), then for `s ≥ 0` and every `i`,
`|softmax (s • A) i - 1_{i ∈ E}/|E|| ≤ (1/|E|) * max 1 ((d - |E|)/|E|) * exp (-s * Δ)`,
where `E = argmaxSet A` and `d = card α`. -/
theorem softmax_argmax_concentration_of_gap [DecidableEq α] (A : α → ℝ) {s Δ : ℝ} (hs : 0 ≤ s)
    (hΔ : ∀ i ∉ argmaxSet A, A i + Δ ≤ Finset.univ.sup' Finset.univ_nonempty A) (i : α) :
    |softmax (s • A) i - (if i ∈ argmaxSet A then 1 / ((argmaxSet A).card : ℝ) else 0)| ≤
      1 / ((argmaxSet A).card : ℝ) *
        max 1 ((Fintype.card α - (argmaxSet A).card : ℝ) / (argmaxSet A).card) * exp (-s * Δ) := by
  classical
  set E := argmaxSet A with hEdef
  set Am := Finset.univ.sup' Finset.univ_nonempty A with hAm
  set K : ℝ := (E.card : ℝ) with hK
  set d : ℝ := (Fintype.card α : ℝ) with hd
  set e := exp (s * Am) with he
  set r := exp (-s * Δ) with hr
  set Z := ∑ j, exp (s * A j) with hZ
  have hKpos : 0 < K := by simpa [hK] using (argmaxSet_nonempty A).card_pos
  have he0 : 0 < e := exp_pos _
  have hr0 : 0 < r := exp_pos _
  have hw : softmax (s • A) i = exp (s * A i) / Z := by simp [softmax, hZ]
  -- split the partition function over `E` and its complement
  have hsplit : Z = ∑ j ∈ E, exp (s * A j) + ∑ j ∈ Finset.univ.filter (· ∉ E), exp (s * A j) := by
    rw [hZ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E)]
    simp
  have hEsum : ∑ j ∈ E, exp (s * A j) = K * e := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [mem_argmaxSet.1 hj]), Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (· ∉ E)).card : ℝ) = d - K := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => j ∈ E)
    have h2 : Finset.univ.filter (fun j => j ∈ E) = E := by ext; simp
    rw [h2, Finset.card_univ] at this
    rw [hd, hK, ← this]; push_cast; ring
  have hterm : ∀ j ∉ E, exp (s * A j) ≤ e * r := by
    intro j hj
    rw [he, hr, ← exp_add]
    apply exp_le_exp.2
    have := hΔ j hj
    nlinarith
  have hcompl_le : ∑ j ∈ Finset.univ.filter (· ∉ E), exp (s * A j) ≤ (d - K) * (e * r) := by
    rw [← hcard]
    have := Finset.sum_le_card_nsmul (Finset.univ.filter (· ∉ E)) (fun j => exp (s * A j)) (e * r)
      (fun j hj => hterm j (Finset.mem_filter.1 hj).2)
    simpa [nsmul_eq_mul] using this
  have hcompl_nonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (· ∉ E), exp (s * A j) :=
    Finset.sum_nonneg fun j _ => (exp_pos _).le
  have hZlow : K * e ≤ Z := by rw [hsplit, hEsum]; linarith
  have hZup : Z ≤ K * e + (d - K) * (e * r) := by rw [hsplit, hEsum]; linarith
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos hKpos he0) hZlow
  have hdK : 0 ≤ d - K := by rw [← hcard]; positivity
  have hmax : (d - K) / K ≤ max 1 ((d - K) / K) := le_max_right _ _
  have hmax1 : (1 : ℝ) ≤ max 1 ((d - K) / K) := le_max_left _ _
  rw [hw]
  by_cases hi : i ∈ E
  · simp only [hi, ↓reduceIte]
    rw [show s * A i = s * Am by rw [mem_argmaxSet.1 hi]]
    have hup : e / Z ≤ 1 / K := by
      rw [div_le_div_iff₀ hZpos hKpos]; linarith
    have hlow : 1 / K - (d - K) / K ^ 2 * r ≤ e / Z := by
      have hy : 0 ≤ (d - K) * r := mul_nonneg hdK hr0.le
      have h1 : 1 / K - (d - K) / K ^ 2 * r ≤ 1 / (K + (d - K) * r) := by
        rw [show 1 / K - (d - K) / K ^ 2 * r = (K - (d - K) * r) / K ^ 2 by field_simp]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : 1 / (K + (d - K) * r) ≤ e / Z := by
        rw [div_le_div_iff₀ (by positivity) hZpos]; nlinarith
      linarith
    rw [abs_le]
    constructor
    · have : (d - K) / K ^ 2 * r ≤ 1 / K * max 1 ((d - K) / K) * r := by
        rw [show (d - K) / K ^ 2 = 1 / K * ((d - K) / K) by field_simp]
        gcongr
      linarith
    · have : 0 ≤ 1 / K * max 1 ((d - K) / K) * r := by positivity
      linarith
  · simp only [hi, ↓reduceIte]
    rw [sub_zero, abs_of_nonneg (div_nonneg (exp_pos _).le hZpos.le)]
    calc exp (s * A i) / Z ≤ e * r / (K * e) :=
          div_le_div₀ (by positivity) (hterm i hi) (by positivity) hZlow
      _ = 1 / K * 1 * r := by field_simp
      _ ≤ 1 / K * max 1 ((d - K) / K) * r := by gcongr

/-- **Prop 26** (`prop prelim EWA`, TeX l. 1497–1504), second case, with `√M` generalized to any `s ≥ 0`:
if `E = argmax A ≠ univ` and `Δ = max A - max_{i ∉ E} A i`, then for all `i`,
`|softmax (s • A) i - 1_{i ∈ E}/|E|| ≤ (1/|E|) * max 1 ((d - |E|)/|E|) * exp (-s * Δ)`. -/
theorem softmax_argmax_concentration [DecidableEq α] (A : α → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hE : (Finset.univ.filter (· ∉ argmaxSet A)).Nonempty) (i : α) :
    |softmax (s • A) i - (if i ∈ argmaxSet A then 1 / ((argmaxSet A).card : ℝ) else 0)| ≤
      1 / ((argmaxSet A).card : ℝ) *
        max 1 ((Fintype.card α - (argmaxSet A).card : ℝ) / (argmaxSet A).card) *
        exp (-s * (Finset.univ.sup' Finset.univ_nonempty A -
          (Finset.univ.filter (· ∉ argmaxSet A)).sup' hE A)) := by
  apply softmax_argmax_concentration_of_gap A hs
  intro j hj
  have : A j ≤ (Finset.univ.filter (· ∉ argmaxSet A)).sup' hE A :=
    Finset.le_sup' A (by simpa using hj)
  linarith

end Argmax

/-! ## Prop 27: softmax is Lipschitz -/

section Lipschitz

variable [Fintype α]

/-- Variance bound used for the Jacobian of softmax: for a probability vector `p` and `m = p ⬝ v`,
`∑ p_a² (v_a - m)² ≤ ∑ v_a²`. -/
lemma sum_sq_mul_sub_le {p v : α → ℝ} (hp : p ∈ ProbSimplex α) :
    ∑ a, (p a * (v a - ∑ b, p b * v b)) ^ 2 ≤ ∑ a, v a ^ 2 := by
  set m := ∑ b, p b * v b
  have h1 : ∑ a, (p a * (v a - m)) ^ 2 ≤ ∑ a, p a * (v a - m) ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    have h0 := hp.1 a
    have h1 := le_one_of_mem_probSimplex hp a
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h2 : ∑ a, p a * (v a - m) ^ 2 = ∑ a, p a * v a ^ 2 - m ^ 2 := by
    have : ∀ a, p a * (v a - m) ^ 2 = p a * v a ^ 2 - 2 * m * (p a * v a) + m ^ 2 * p a := by
      intro a; ring
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
    ring
  have h3 : ∑ a, p a * v a ^ 2 ≤ ∑ a, v a ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    have h0 := hp.1 a
    have h1 := le_one_of_mem_probSimplex hp a
    nlinarith [sq_nonneg (v a)]
  nlinarith [sq_nonneg m]

/-- Core estimate of Prop 27: `‖softmax y - softmax x‖₂² ≤ ‖y - x‖₂²` (softmax is 1-Lipschitz for the
Euclidean norm). Proof: mean value theorem along the segment for `t ↦ ⟪D, softmax (x + t (y - x))⟫`,
`D = softmax y - softmax x`, with the Jacobian bound `sum_sq_mul_sub_le` and Cauchy–Schwarz. -/
theorem sum_sq_softmax_sub_le [Nonempty α] (x y : α → ℝ) :
    ∑ a, (softmax y a - softmax x a) ^ 2 ≤ ∑ a, (y a - x a) ^ 2 := by
  set v : α → ℝ := fun a => y a - x a with hv
  set D : α → ℝ := fun a => softmax y a - softmax x a with hD
  -- exponentials along the segment
  let ex : α → ℝ → ℝ := fun a t => exp (x a + t * v a)
  let S : ℝ → ℝ := fun t => ∑ b, ex b t
  let N : ℝ → ℝ := fun t => ∑ a, D a * ex a t
  let S' : ℝ → ℝ := fun t => ∑ b, ex b t * v b
  let N' : ℝ → ℝ := fun t => ∑ a, D a * (ex a t * v a)
  have hS : ∀ t, 0 < S t := fun t => Finset.sum_pos (fun b _ => exp_pos _) Finset.univ_nonempty
  have hex : ∀ a t, HasDerivAt (ex a) (ex a t * v a) t := by
    intro a t
    have : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) t := by
      simpa using ((hasDerivAt_id t).mul_const (v a)).const_add (x a)
    exact this.exp
  have hSd : ∀ t, HasDerivAt S (S' t) t := fun t =>
    HasDerivAt.fun_sum (fun b _ => hex b t)
  have hNd : ∀ t, HasDerivAt N (N' t) t := fun t =>
    HasDerivAt.fun_sum (fun a _ => (hex a t).const_mul (D a))
  let h : ℝ → ℝ := fun t => N t / S t
  let h' : ℝ → ℝ := fun t => (N' t * S t - N t * S' t) / S t ^ 2
  have hhd : ∀ t, HasDerivAt h (h' t) t := fun t => (hNd t).div (hSd t) (hS t).ne'
  -- `h t = ⟪D, softmax (x + t v)⟫`
  have hsm : ∀ t, softmax (fun a => x a + t * v a) = fun a => ex a t / S t := fun t => rfl
  have h_eq : ∀ t, h t = ∑ a, D a * softmax (fun a => x a + t * v a) a := by
    intro t; rw [hsm]; simp only [h, N, Finset.sum_div, mul_div_assoc]
  have h0 : h 0 = ∑ a, D a * softmax x a := by rw [h_eq]; simp
  have h1 : h 1 = ∑ a, D a * softmax y a := by rw [h_eq]; simp [hv]
  have hdiff : h 1 - h 0 = ∑ a, D a ^ 2 := by
    rw [h0, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hD]; ring
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one
    (fun t _ => (hhd t).continuousAt.continuousWithinAt) (fun t _ => hhd t)
  rw [sub_zero, div_one, hdiff] at hc
  -- rewrite `h' c` with the probability vector `p = softmax (x + c v)`
  set p : α → ℝ := softmax (fun a => x a + c * v a) with hp
  have hpS : ∀ a, ex a c = S c * p a := by
    intro a; rw [hp, hsm]; field_simp [(hS c).ne']
  have hh' : h' c = ∑ a, D a * (p a * (v a - ∑ b, p b * v b)) := by
    simp only [h', N', N, S']
    simp_rw [hpS]
    have hS0 := (hS c).ne'
    rw [show ∑ a, D a * (S c * p a * v a) = S c * ∑ a, D a * (p a * v a) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring,
        show ∑ a, D a * (S c * p a) = S c * ∑ a, D a * p a by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring,
        show ∑ b, S c * p b * v b = S c * ∑ b, p b * v b by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring]
    have : ∑ a, D a * (p a * (v a - ∑ b, p b * v b)) =
        ∑ a, D a * (p a * v a) - (∑ a, D a * p a) * ∑ b, p b * v b := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this]; field_simp
  -- Cauchy–Schwarz and the Jacobian bound
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ D (fun a => p a * (v a - ∑ b, p b * v b))
  have hJ := sum_sq_mul_sub_le (v := v) (softmax_mem (fun a => x a + c * v a))
  rw [← hh', hc] at hCS
  set Q := ∑ a, D a ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hQQ : Q ^ 2 ≤ Q * ∑ a, v a ^ 2 := le_trans hCS (mul_le_mul_of_nonneg_left hJ hQ)
  show Q ≤ ∑ a, v a ^ 2
  rcases hQ.lt_or_eq with hQpos | hQ0
  · nlinarith
  · rw [← hQ0]; exact Finset.sum_nonneg fun a _ => sq_nonneg _

/-- Euclidean-distance form of `sum_sq_softmax_sub_le` with temperature `η`:
`√(∑ (softmax (η • y) - softmax (η • x))²) ≤ |η| * √(∑ (y - x)²)`. -/
theorem sqrt_sum_sq_softmax_smul_sub_le [Nonempty α] (η : ℝ) (x y : α → ℝ) :
    √(∑ a, (softmax (η • y) a - softmax (η • x) a) ^ 2) ≤ |η| * √(∑ a, (y a - x a) ^ 2) := by
  calc √(∑ a, (softmax (η • y) a - softmax (η • x) a) ^ 2)
      ≤ √(∑ a, ((η • y) a - (η • x) a) ^ 2) := Real.sqrt_le_sqrt (sum_sq_softmax_sub_le _ _)
    _ = √(η ^ 2 * ∑ a, (y a - x a) ^ 2) := by
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ = |η| * √(∑ a, (y a - x a) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq_eq_abs]

/-- **Prop 27** (`prop iaf`, TeX l. 1534–1539; Gao & Pavel 2018, Prop. 4, as cited by the paper, locator not
checked): for every `η ∈ ℝ`, `x ↦ softmax (η • x)` is `|η|`-Lipschitz on `EuclideanSpace ℝ α`.
(The paper writes "`η`-Lipschitz" with `η ∈ ℝ`; the constant is `|η|`.) -/
theorem lipschitzWith_softmax_smul [Nonempty α] (η : ℝ) :
    LipschitzWith ‖η‖₊ (fun x : EuclideanSpace ℝ α => WithLp.toLp 2 (softmax (η • x.ofLp))) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, coe_nnnorm, Real.norm_eq_abs]
  simp only [Real.dist_eq, sq_abs]
  exact sqrt_sum_sq_softmax_smul_sub_le η y.ofLp x.ofLp

/-- Masked form of the core estimate of Prop 27: on a nonempty `s`,
`∑_{a ∈ s} (softmaxOn s y a - softmaxOn s x a)² ≤ ∑_{a ∈ s} (y a - x a)²`. -/
theorem sum_sq_softmaxOn_sub_le {β : Type*} [DecidableEq β] {s : Finset β} (hs : s.Nonempty)
    (x y : β → ℝ) :
    ∑ a ∈ s, (softmaxOn s y a - softmaxOn s x a) ^ 2 ≤ ∑ a ∈ s, (y a - x a) ^ 2 := by
  have : Nonempty s := hs.to_subtype
  rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s (fun a => (y a - x a) ^ 2)]
  simp_rw [softmaxOn_eq_softmax_subtype]
  exact sum_sq_softmax_sub_le (fun b : s => x b) (fun b : s => y b)

end Lipschitz

end OnlineLearning
