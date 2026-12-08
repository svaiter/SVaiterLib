import Mathlib
import SVaiterLib.OnlineLearning.Softmax

/-!
# Expert aggregation, regret, and the EWA regret bound

The setting of the paper's §"Expert aggregation" (TeX l. 433–460): during rounds `m = 0, 1, …` each expert
`e ∈ E` has a gain `g m e`; the forecaster plays a probability vector `run f g m` computed from the cumulated
gains of the previous rounds, `run f g m = f.next (G_m) (G^E_m)` (the paper's `p_{m+1} = f(G_m, G^E_m)`,
l. 446; rounds are `0`-indexed here, so `run f g m` is the paper's `p_{m+1}` and `run f g 0 = f.next 0 0`).

* `Aggregator E`, `run`, `cumExpert`, `cumGain`, `regret`, `RegretBound`.
* `ewa η`: exponentially weighted average, `run (ewa η) g m = softmax (η • G^E_m)`.
* `ewa_regret_le`: for gains in `[a, b]` and `η > 0`, `regret ≤ log |E| / η + η M (b - a)² / 8`.
* `ewa_regret_le_opt`: with `η = √(8 log |E| / M) / (b - a)`, `regret ≤ (b - a) √(M log |E| / 2)`.

Reference: N. Cesa-Bianchi, G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006,
Theorem 2.2 (locator not checked against the source). The proof here is self-contained: potential
`Z_m = ∑_e exp (η G^e_m)` and Hoeffding's lemma (`sum_mul_exp_le`, from Mathlib's
`ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero`).

Originally developed for the formalization of S. Jaffard et al., arXiv:2405.18828v2
(https://github.com/svaiter/jaffard2026chani); "the paper" and TeX line numbers below refer to that source.
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace OnlineLearning

variable {E : Type*} [Fintype E]

/-! ## Hoeffding's lemma for a finite probability vector -/

/-- **Hoeffding's lemma**, finite form: for a probability vector `p`, values `x e ∈ [a, b]` and `t > 0`,
`∑ p_e exp (t x_e) ≤ exp (t ∑ p_e x_e + t² (b - a)² / 8)`. -/
theorem sum_mul_exp_le {p x : E → ℝ} (hp : p ∈ ProbSimplex E) {a b t : ℝ}
    (hx : ∀ e, x e ∈ Set.Icc a b) (ht : 0 < t) :
    ∑ e, p e * exp (t * x e) ≤ exp (t * ∑ e, p e * x e + t ^ 2 * (b - a) ^ 2 / 8) := by
  let _ : MeasurableSpace E := ⊤
  have : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  set m := ∑ e, p e * x e with hm
  have hsum : ∑ e, ENNReal.ofReal (p e) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => hp.1 e), hp.2, ENNReal.ofReal_one]
  let P : PMF E := PMF.ofFintype (fun e => ENNReal.ofReal (p e)) hsum
  have hP : ∀ e, (P e).toReal = p e := fun e => by
    simp [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 e)]
  let X : E → ℝ := fun e => x e - m
  have hX0 : ∫ e, X e ∂P.toMeasure = 0 := by
    rw [PMF.integral_eq_sum]
    simp only [hP, smul_eq_mul, X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    rw [hm]; ring
  have hXb : ∀ᵐ e ∂P.toMeasure, X e ∈ Set.Icc (a - m) (b - m) :=
    Filter.Eventually.of_forall fun e => ⟨by simp [X, (hx e).1], by simp [X, (hx e).2]⟩
  have hmgf := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero (μ := P.toMeasure)
    measurable_from_top.aemeasurable hXb hX0 ht
  rw [ProbabilityTheory.mgf, PMF.integral_eq_sum] at hmgf
  simp only [hP, smul_eq_mul, X] at hmgf
  have hnorm : ((‖b - m - (a - m)‖₊ : NNReal) : ℝ) = |b - a| := by
    rw [show b - m - (a - m) = b - a by ring]; simp
  rw [hnorm, div_pow, sq_abs] at hmgf
  have hsplit : ∑ e, p e * exp (t * x e) = exp (t * m) * ∑ e, p e * exp (t * (x e - m)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show t * x e = t * m + t * (x e - m) by ring, exp_add]; ring
  rw [hsplit, exp_add]
  gcongr
  calc ∑ e, p e * exp (t * (x e - m)) ≤ exp ((b - a) ^ 2 / 2 ^ 2 * t ^ 2 / 2) := hmgf
    _ = exp (t ^ 2 * (b - a) ^ 2 / 8) := by ring_nf

/-! ## Aggregators, runs and regret -/

/-- An expert aggregation algorithm (the paper's `f : ℝ × ℝ^E → [0,1]^E`, l. 445): a deterministic map
from the forecaster's cumulated gain and the experts' cumulated gains to a probability vector.
Parameters (learning rate, horizon, range) are fixed by the caller. -/
structure Aggregator (E : Type*) [Fintype E] where
  /-- The next weight vector, `f (G_m, G^E_m)`. -/
  next : ℝ → (E → ℝ) → (E → ℝ)
  next_mem : ∀ G GE, next G GE ∈ ProbSimplex E

/-- Cumulated expert gains of rounds `0, …, m - 1` (the paper's `G^E_m`, with `G^E_0 = 0`). -/
def cumExpert (g : ℕ → E → ℝ) (m : ℕ) : E → ℝ := fun e => ∑ m' ∈ range m, g m' e

/-- Cumulated gain of the forecaster over rounds `0, …, m - 1` (the paper's `G_m`). -/
noncomputable def cumGain (f : Aggregator E) (g : ℕ → E → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => cumGain f g m + ∑ e, f.next (cumGain f g m) (cumExpert g m) e * g m e

/-- The weights played at round `m` (the paper's `p_{m+1} = f(G_m, G^E_m)`). -/
noncomputable def run (f : Aggregator E) (g : ℕ → E → ℝ) (m : ℕ) : E → ℝ :=
  f.next (cumGain f g m) (cumExpert g m)

/-- Regret after `M` rounds: best expert's cumulated gain minus the forecaster's
(the paper's `R_M = max_{q ∈ 𝒫_E} q ⬝ G^E_M - G_M`; the max over the simplex is attained at a vertex,
see `sum_mul_cumExpert_sub_le_regret`). -/
noncomputable def regret [Nonempty E] (f : Aggregator E) (g : ℕ → E → ℝ) (M : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (cumExpert g M) - cumGain f g M

/-- `f` has regret at most `B` after `M` rounds against every gain sequence with values in `[a, b]`. -/
def RegretBound [Nonempty E] (f : Aggregator E) (a b : ℝ) (M : ℕ) (B : ℝ) : Prop :=
  ∀ g : ℕ → E → ℝ, (∀ m < M, ∀ e, g m e ∈ Set.Icc a b) → regret f g M ≤ B

omit [Fintype E] in
lemma cumExpert_zero (g : ℕ → E → ℝ) : cumExpert g 0 = 0 := by
  funext e; simp [cumExpert]

omit [Fintype E] in
lemma cumExpert_succ (g : ℕ → E → ℝ) (m : ℕ) (e : E) :
    cumExpert g (m + 1) e = cumExpert g m e + g m e := by
  simp [cumExpert, Finset.sum_range_succ]

lemma cumGain_zero (f : Aggregator E) (g : ℕ → E → ℝ) : cumGain f g 0 = 0 := rfl

lemma cumGain_succ (f : Aggregator E) (g : ℕ → E → ℝ) (m : ℕ) :
    cumGain f g (m + 1) = cumGain f g m + ∑ e, run f g m e * g m e := rfl

lemma cumGain_eq_sum (f : Aggregator E) (g : ℕ → E → ℝ) (M : ℕ) :
    cumGain f g M = ∑ m ∈ range M, ∑ e, run f g m e * g m e := by
  induction M with
  | zero => rfl
  | succ M ih => rw [cumGain_succ, ih, Finset.sum_range_succ]

lemma run_mem (f : Aggregator E) (g : ℕ → E → ℝ) (m : ℕ) : run f g m ∈ ProbSimplex E :=
  f.next_mem _ _

/-- A convex combination is at most the maximum. -/
lemma sum_mul_le_sup' [Nonempty E] {q : E → ℝ} (hq : q ∈ ProbSimplex E) (x : E → ℝ) :
    ∑ e, q e * x e ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  calc ∑ e, q e * x e ≤ ∑ e, q e * Finset.univ.sup' Finset.univ_nonempty x :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Finset.le_sup' x (mem_univ e)) (hq.1 e)
    _ = _ := by rw [← Finset.sum_mul, hq.2, one_mul]

/-- The regret dominates the regret against any fixed mixture `q` (so `regret` is the paper's max over the
simplex). -/
lemma sum_mul_cumExpert_sub_le_regret [Nonempty E] {q : E → ℝ} (hq : q ∈ ProbSimplex E)
    (f : Aggregator E) (g : ℕ → E → ℝ) (M : ℕ) :
    ∑ e, q e * cumExpert g M e - cumGain f g M ≤ regret f g M := by
  unfold regret; linarith [sum_mul_le_sup' hq (cumExpert g M)]

lemma regret_zero [Nonempty E] (f : Aggregator E) (g : ℕ → E → ℝ) : regret f g 0 = 0 := by
  simp [regret, cumExpert_zero, cumGain_zero]

/-- With a single expert, every aggregator has zero regret. -/
lemma regret_eq_zero_of_card_eq_one [Nonempty E] (hE : Fintype.card E = 1) (f : Aggregator E)
    (g : ℕ → E → ℝ) (M : ℕ) : regret f g M = 0 := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hE
  have huniv : (Finset.univ : Finset E) = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨mem_univ x, fun y _ => hx y⟩
  have hrun : ∀ m, run f g m x = 1 := fun m => by
    have := (run_mem f g m).2; rwa [huniv, Finset.sum_singleton] at this
  have hG : cumGain f g M = cumExpert g M x := by
    rw [cumGain_eq_sum, cumExpert]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [huniv, Finset.sum_singleton, hrun, one_mul]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (cumExpert g M) = cumExpert g M x :=
    le_antisymm (Finset.sup'_le _ _ fun y _ => by rw [hx y]) (Finset.le_sup' _ (mem_univ x))
  simp [regret, hsup, hG]

/-! ## Exponentially weighted average -/

/-- EWA with learning rate `η` (l. 450): next weights `softmax (η • G^E)`. -/
noncomputable def ewa [Nonempty E] (η : ℝ) : Aggregator E where
  next _ GE := softmax (η • GE)
  next_mem _ _ := softmax_mem _

lemma run_ewa [Nonempty E] (η : ℝ) (g : ℕ → E → ℝ) (m : ℕ) :
    run (ewa η) g m = softmax (η • cumExpert g m) := rfl

/-- **EWA regret bound** (Cesa-Bianchi & Lugosi 2006, Theorem 2.2, locator not checked): for `η > 0` and
gains in `[a, b]` during the first `M` rounds,
`regret (ewa η) g M ≤ log |E| / η + η * M * (b - a)² / 8`. -/
theorem ewa_regret_le [Nonempty E] {η : ℝ} (hη : 0 < η) {a b : ℝ} {M : ℕ} {g : ℕ → E → ℝ}
    (hg : ∀ m < M, ∀ e, g m e ∈ Set.Icc a b) :
    regret (ewa η) g M ≤ log (Fintype.card E) / η + η * M * (b - a) ^ 2 / 8 := by
  set c := (b - a) ^ 2 / 8 with hc
  set Z : ℕ → ℝ := fun m => ∑ e, exp (η * cumExpert g m e) with hZ
  have hZpos : ∀ m, 0 < Z m := fun m => sum_exp_pos _
  have hcard : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  -- potential bound: `Z_m ≤ |E| exp (η G_m + m η² c)`
  have key : ∀ m ≤ M, Z m ≤ Fintype.card E * exp (η * cumGain (ewa η) g m + m * η ^ 2 * c) := by
    intro m
    induction m with
    | zero => intro _; simp [hZ, cumExpert_zero, cumGain_zero]
    | succ m ih =>
      intro hm
      have ih := ih (Nat.le_of_succ_le hm)
      set w := run (ewa η) g m with hw
      have hwdef : ∀ e, w e = exp (η * cumExpert g m e) / Z m := fun e => by
        simp [hw, run_ewa, softmax, hZ]
      have hstep : Z (m + 1) = Z m * ∑ e, w e * exp (η * g m e) := by
        simp only [hZ, cumExpert_succ, mul_add, exp_add, Finset.mul_sum, hwdef]
        refine Finset.sum_congr rfl fun e _ => ?_
        field_simp [(hZpos m).ne']
      have hhoef := sum_mul_exp_le (run_mem (ewa η) g m) (hg m (Nat.lt_of_succ_le hm)) hη
      rw [hstep, cumGain_succ]
      calc Z m * ∑ e, w e * exp (η * g m e)
          ≤ (Fintype.card E * exp (η * cumGain (ewa η) g m + m * η ^ 2 * c)) *
              exp (η * ∑ e, w e * g m e + η ^ 2 * (b - a) ^ 2 / 8) :=
            mul_le_mul ih hhoef (Finset.sum_nonneg fun e _ =>
              mul_nonneg ((run_mem _ g m).1 e) (exp_pos _).le) (by positivity)
        _ = Fintype.card E * exp (η * (cumGain (ewa η) g m + ∑ e, run (ewa η) g m e * g m e) +
              ((m + 1 : ℕ) : ℝ) * η ^ 2 * c) := by
            rw [hw, mul_assoc, ← exp_add, hc]; push_cast; ring_nf
  -- the best expert is below the potential
  obtain ⟨e₀, -, he₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (cumExpert g M)
  have hbest : exp (η * cumExpert g M e₀) ≤ Z M :=
    Finset.single_le_sum (f := fun e => exp (η * cumExpert g M e)) (fun e _ => (exp_pos _).le)
      (mem_univ e₀)
  have hlog : η * cumExpert g M e₀ ≤ log (Fintype.card E) + (η * cumGain (ewa η) g M + M * η ^ 2 * c) := by
    have := (hbest.trans (key M le_rfl))
    rw [← exp_log hcard, ← exp_add] at this
    exact exp_le_exp.1 this
  unfold regret
  rw [he₀]
  have : cumExpert g M e₀ - cumGain (ewa η) g M ≤ (log (Fintype.card E) + M * η ^ 2 * c) / η := by
    rw [le_div_iff₀ hη]; linarith
  calc cumExpert g M e₀ - cumGain (ewa η) g M ≤ (log (Fintype.card E) + M * η ^ 2 * c) / η := this
    _ = log (Fintype.card E) / η + η * M * (b - a) ^ 2 / 8 := by rw [hc]; field_simp

/-- EWA regret bound as a `RegretBound`. -/
theorem ewa_regretBound [Nonempty E] {η : ℝ} (hη : 0 < η) (a b : ℝ) (M : ℕ) :
    RegretBound (ewa (E := E) η) a b M (log (Fintype.card E) / η + η * M * (b - a) ^ 2 / 8) :=
  fun _ hg => ewa_regret_le hη hg

/-- **EWA regret bound with the tuned learning rate** `η = √(8 log |E| / M) / (b - a)`:
`regret ≤ (b - a) √(M log |E| / 2)`. (Degenerate cases `M = 0` or `|E| = 1` included: then `η = 0`.) -/
theorem ewa_regret_le_opt [Nonempty E] {a b : ℝ} (hab : a < b) {M : ℕ} {g : ℕ → E → ℝ}
    (hg : ∀ m < M, ∀ e, g m e ∈ Set.Icc a b) :
    regret (ewa (√(8 * log (Fintype.card E) / M) / (b - a))) g M ≤
      (b - a) * √(M * log (Fintype.card E) / 2) := by
  set L := log (Fintype.card E) with hL
  have hba : 0 < b - a := sub_pos.2 hab
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [regret_zero]; positivity
  have hcard1 : 1 ≤ Fintype.card E := Fintype.card_pos
  rcases hcard1.lt_or_eq with hcard | hcard
  · have hLpos : 0 < L := Real.log_pos (by exact_mod_cast hcard)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    set u := √(8 * L / M) with hu
    have hupos : 0 < u := Real.sqrt_pos.2 (by positivity)
    have hu2 : u ^ 2 = 8 * L / M := Real.sq_sqrt (by positivity)
    have hη : 0 < u / (b - a) := div_pos hupos hba
    refine (ewa_regret_le hη hg).trans (le_of_eq ?_)
    have hsq : M * L / 2 = (u * M / 4) ^ 2 := by
      rw [div_pow, mul_pow, hu2]; field_simp; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    have hL' : L = u ^ 2 * M / 8 := by rw [hu2]; field_simp
    rw [← hL, hL']
    field_simp
    ring
  · rw [regret_eq_zero_of_card_eq_one hcard.symm]
    positivity

end OnlineLearning
