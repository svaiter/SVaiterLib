import Mathlib

/-!
# Uniform averages over a finite type

`avg f = (card α)⁻¹ • ∑ a, f a` is the expectation of `f : α → M` under the uniform law on a finite type `α`,
for any real vector space `M`. Mathlib's `Finset.expect` (`𝔼 a, f a`) is the same object but needs
`Module ℚ≥0 M`, which real inner product spaces do not carry as an instance; `avg_eq_expect` identifies the two
for real-valued `f`, so that Mathlib's `𝔼` lemmas apply there.

* linearity (`avg_add`, `avg_smul`, `avg_sum`, …), constants, monotonicity, commutation with linear maps
  (`map_avg`) and with evaluation of continuous linear maps (`avg_apply`), averages over products
  (`avg_prod_fst`, `avg_prod_snd`) and Fubini (`avg_comm`);
* inner products (`inner_avg_left`), the Jensen inequality `‖avg f‖² ≤ avg ‖f‖²` (`norm_avg_sq_le`), the
  variance decomposition (`avg_norm_sub_avg_sq`) and the bias–variance inequality (`avg_norm_sq_le`);
* the **tower property** over index sequences: averaging over `Fin (t + 1) → I` is averaging over the first
  `t` indices of the average over the last one (`avg_fin_succ`, via `Fin.snocEquiv`);
* derivatives of averages of functions (`hasFDerivAt_avg`, `fderiv_avg`).

Originally developed for the formalization of M. Dagréou et al., arXiv:2201.13409v4
(https://github.com/svaiter/dagreou2022bilevel).
-/

open scoped InnerProductSpace RealInnerProductSpace BigOperators

namespace SVaiterLib.Probability

noncomputable section

/-- Uniform average `(1/|α|) ∑_a f(a)`: the expectation of `f` for the uniform law on the finite type `α`. -/
def avg {α M : Type*} [Fintype α] [AddCommGroup M] [Module ℝ M] (f : α → M) : M :=
  (Fintype.card α : ℝ)⁻¹ • ∑ a, f a

section Avg

variable {α β M N : Type*} [Fintype α] [Fintype β] [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
  [Module ℝ N]

/-- Unfolding `avg`. -/
theorem avg_def (f : α → M) : avg f = (Fintype.card α : ℝ)⁻¹ • ∑ a, f a := rfl

/-- For real-valued functions the scalar action is multiplication. -/
theorem avg_real (f : α → ℝ) : avg f = (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := rfl

/-- **Bridge to Mathlib's `Finset.expect`**: for real-valued `f`, `avg f = 𝔼 a, f a`. -/
theorem avg_eq_expect (f : α → ℝ) : avg f = 𝔼 a, f a := by
  rw [Finset.expect_univ, avg_def, ← NNRat.cast_smul_eq_nnqsmul ℝ]
  simp

/-- Over `Fin n`, `avg g = (1/n) ∑ g i`. -/
theorem avg_fin {n : ℕ} (g : Fin n → M) : avg g = (n : ℝ)⁻¹ • ∑ i, g i := by
  simp [avg]

/-- Additivity of the average. -/
@[simp] theorem avg_add (f g : α → M) : avg (fun a => f a + g a) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, smul_add]

/-- The average of a difference. -/
@[simp] theorem avg_sub (f g : α → M) : avg (fun a => f a - g a) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, smul_sub]

/-- The average of a negation. -/
@[simp] theorem avg_neg (f : α → M) : avg (fun a => -f a) = -avg f := by
  simp [avg, Finset.sum_neg_distrib]

/-- Homogeneity of the average. -/
@[simp] theorem avg_smul (c : ℝ) (f : α → M) : avg (fun a => c • f a) = c • avg f := by
  simp [avg, ← Finset.smul_sum, smul_comm c]

/-- The average of `0` is `0`. -/
@[simp] theorem avg_zero : avg (fun _ : α => (0 : M)) = 0 := by simp [avg]

/-- The average of a constant over a nonempty type is that constant. -/
@[simp] theorem avg_const [Nonempty α] (m : M) : avg (fun _ : α => m) = m := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, this]

/-- Real-valued homogeneity, constant on the left. -/
@[simp] theorem avg_mul_left (c : ℝ) (f : α → ℝ) : avg (fun a => c * f a) = c * avg f :=
  avg_smul c f

/-- Real-valued homogeneity, constant on the right. -/
@[simp] theorem avg_mul_right (c : ℝ) (f : α → ℝ) : avg (fun a => f a * c) = avg f * c := by
  simp_rw [mul_comm _ c]; exact avg_mul_left c f

/-- Division by a constant commutes with the average. -/
@[simp] theorem avg_div_right (c : ℝ) (f : α → ℝ) : avg (fun a => f a / c) = avg f / c := by
  simp_rw [div_eq_mul_inv]; exact avg_mul_right _ f

/-- The average of a finite sum is the sum of the averages. -/
theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → α → M) :
    avg (fun a => ∑ k ∈ s, f k a) = ∑ k ∈ s, avg (f k) := by
  simp [avg, Finset.smul_sum, Finset.sum_comm (s := s)]

/-- Linear maps commute with averages. -/
theorem map_avg (L : M →ₗ[ℝ] N) (f : α → M) : L (avg f) = avg (fun a => L (f a)) := by
  simp [avg, map_sum]

/-- Monotonicity of the average of real-valued functions. -/
theorem avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  rw [avg_real, avg_real]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (by positivity)

/-- The average of a nonnegative function is nonnegative. -/
theorem avg_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  rw [avg_real]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => h a)

/-- A pointwise upper bound bounds the average (nonempty type). -/
theorem avg_le_of_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : avg f ≤ c := by
  simpa using avg_mono (g := fun _ => c) h

/-- A pointwise lower bound bounds the average (nonempty type). -/
theorem le_avg_of_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ f a) : c ≤ avg f := by
  simpa using avg_mono (f := fun _ => c) h

/-- Averaging a function of the first coordinate over a product. -/
theorem avg_prod_fst [Nonempty β] (f : α → M) : avg (fun p : α × β => f p.1) = avg f := by
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Fintype.card_prod, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, mul_inv, mul_assoc,
    inv_mul_cancel₀ hβ, mul_one]

/-- Averaging a function of the second coordinate over a product. -/
theorem avg_prod_snd [Nonempty α] (f : β → M) : avg (fun p : α × β => f p.2) = avg f := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Fintype.card_prod, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, mul_inv]
  congr 1
  field_simp

/-- Average over a product = iterated average. -/
theorem avg_prod (f : α × β → M) : avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.card_prod, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, Nat.cast_mul,
    mul_inv]

/-- **Fubini** for uniform averages: two averages commute. -/
theorem avg_comm (f : α → β → M) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]

/-- **Tower property** over index sequences: averaging over `Fin (t + 1) → I` is averaging over the first `t`
indices of the average over the last one (`Fin.snoc ω i`). -/
theorem avg_fin_succ {I : Type*} [Fintype I] (t : ℕ) (f : (Fin (t + 1) → I) → M) :
    avg f = avg (fun ω : Fin t → I => avg fun i => f (Fin.snoc ω i)) := by
  rw [avg_def, ← (Fin.snocEquiv (fun _ => I)).sum_comp, Fintype.sum_prod_type, avg_def]
  simp only [Fin.snocEquiv_apply, avg_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ, Nat.cast_mul, mul_inv]

/-- Over the one-point type `Fin 0 → I`, the average is the value. -/
theorem avg_fin_zero {I : Type*} [Fintype I] (f : (Fin 0 → I) → M) (ω : Fin 0 → I) : avg f = f ω := by
  rw [avg_def, Fintype.sum_unique]
  simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

end Avg

/-! ## Averages of vectors in an inner product space -/

section AvgInner

variable {α : Type*} [Fintype α] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `⟪avg f, y⟫ = avg ⟪f, y⟫`. -/
theorem inner_avg_left (f : α → F) (y : F) : ⟪avg f, y⟫ = avg (fun a => ⟪f a, y⟫) := by
  simp [avg, real_inner_smul_left, sum_inner]

/-- `⟪y, avg f⟫ = avg ⟪y, f⟫`. -/
theorem inner_avg_right (y : F) (f : α → F) : ⟪y, avg f⟫ = avg (fun a => ⟪y, f a⟫) := by
  simp [avg, real_inner_smul_right, inner_sum]

/-- Jensen-type inequality `‖avg f‖² ≤ avg ‖f‖²`. -/
theorem norm_avg_sq_le (f : α → F) : ‖avg f‖ ^ 2 ≤ avg (fun a => ‖f a‖ ^ 2) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [avg]
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h1 : ‖avg f‖ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a, ‖f a‖ := by
    rw [avg_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have h2 : (∑ a, ‖f a‖) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a, ‖f a‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖f a‖)
  calc ‖avg f‖ ^ 2 ≤ ((Fintype.card α : ℝ)⁻¹ * ∑ a, ‖f a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (Fintype.card α : ℝ)⁻¹ ^ 2 * (∑ a, ‖f a‖) ^ 2 := by ring
    _ ≤ (Fintype.card α : ℝ)⁻¹ ^ 2 * ((Fintype.card α : ℝ) * ∑ a, ‖f a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = avg (fun a => ‖f a‖ ^ 2) := by rw [avg_real]; field_simp

/-- Expansion of `avg ‖u - ρ d‖²` for a random direction `d` and a fixed `u`. -/
theorem avg_norm_sub_smul_sq [Nonempty α] (u : F) (ρ : ℝ) (d : α → F) :
    avg (fun a => ‖u - ρ • d a‖ ^ 2) = ‖u‖ ^ 2 - 2 * ρ * ⟪avg d, u⟫ + ρ ^ 2 * avg (fun a => ‖d a‖ ^ 2) := by
  have : ∀ a, ‖u - ρ • d a‖ ^ 2 = ‖u‖ ^ 2 - 2 * ρ * ⟪d a, u⟫ + ρ ^ 2 * ‖d a‖ ^ 2 := by
    intro a
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm]
    ring
  simp_rw [this]
  simp [inner_avg_left]

/-- Variance decomposition: `avg ‖f - avg f‖² = avg ‖f‖² - ‖avg f‖²`. -/
theorem avg_norm_sub_avg_sq [Nonempty α] (f : α → F) :
    avg (fun a => ‖f a - avg f‖ ^ 2) = avg (fun a => ‖f a‖ ^ 2) - ‖avg f‖ ^ 2 := by
  have : ∀ a, ‖f a - avg f‖ ^ 2 = ‖f a‖ ^ 2 - 2 * ⟪f a, avg f⟫ + ‖avg f‖ ^ 2 :=
    fun a => norm_sub_sq_real _ _
  simp_rw [this]
  simp [← inner_avg_left]
  ring

/-- Bias–variance inequality: `avg ‖f‖² ≤ ‖avg f‖² + avg ‖f - c‖²` for any `c`. -/
theorem avg_norm_sq_le [Nonempty α] (f : α → F) (c : F) :
    avg (fun a => ‖f a‖ ^ 2) ≤ ‖avg f‖ ^ 2 + avg (fun a => ‖f a - c‖ ^ 2) := by
  have h1 : ∀ a, ‖f a - c‖ ^ 2 = ‖f a‖ ^ 2 - 2 * ⟪f a, c⟫ + ‖c‖ ^ 2 := fun a => by
    rw [@norm_sub_sq_real]
  simp_rw [h1]
  rw [avg_add, avg_sub, avg_mul_left, avg_const, ← inner_avg_left]
  nlinarith [norm_sub_sq_real (avg f) c, sq_nonneg ‖avg f - c‖]

end AvgInner

/-! ## Averages of continuous linear maps and of differentiable functions -/

section Calculus

variable {ι : Type*} [Fintype ι] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Evaluation commutes with averages of continuous linear maps. -/
theorem avg_apply (L : ι → V →L[ℝ] W) (v : V) : (avg L) v = avg (fun i => L i v) := by
  simp [avg]

/-- The average of differentiable functions has the average derivative. -/
theorem hasFDerivAt_avg {f : ι → V → W} {f' : ι → V →L[ℝ] W} {p : V} (h : ∀ i, HasFDerivAt (f i) (f' i) p) :
    HasFDerivAt (fun q => avg (fun i => f i q)) (avg f') p := by
  unfold avg
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).const_smul ((Fintype.card ι : ℝ)⁻¹)

/-- `fderiv` commutes with averages of differentiable functions. -/
theorem fderiv_avg {f : ι → V → W} {p : V} (h : ∀ i, DifferentiableAt ℝ (f i) p) :
    fderiv ℝ (fun q => avg (fun i => f i q)) p = avg (fun i => fderiv ℝ (f i) p) :=
  (hasFDerivAt_avg fun i => (h i).hasFDerivAt).fderiv

end Calculus

end

end SVaiterLib.Probability
