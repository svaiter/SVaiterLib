import Mathlib

/-!
# Conditioning on the past in an infinite product indexed by `ℕ`

Under `infinitePi P` on `ℕ → X`, a function `Φ` of the coordinates `< t` ("the past") is independent of the
coordinate `t`; hence probabilities and expectations of `(Φ ω, ω t)` are computed by **fixing the past and
integrating the present** (Fubini). This is how "conditionally on `ℱ_{t-1}`" is formalized.

* `DependsOnLT Φ t`: `Φ` only depends on the coordinates `< t`.
* `indepFun_eval_of_dependsOnLT`, `map_prod_eval_of_dependsOnLT`,
  `measure_prod_eval_of_dependsOnLT`, `integral_prod_eval_of_dependsOnLT`.

Originally developed for the formalization of S. Jaffard et al., arXiv:2405.18828v2
(https://github.com/svaiter/jaffard2026chani); "the paper" and TeX line numbers below refer to that source.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SVaiterLib.Probability

variable {X : Type*} [MeasurableSpace X] {α : Type*} [MeasurableSpace α]

/-- `Φ` only depends on the coordinates `< t`. -/
def DependsOnLT (Φ : (ℕ → X) → α) (t : ℕ) : Prop := ∀ ω ω' : ℕ → X, (∀ s < t, ω s = ω' s) → Φ ω = Φ ω'

variable (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]

/-- A function of the past is independent of the present. -/
theorem indepFun_eval_of_dependsOnLT {Φ : (ℕ → X) → α} (hΦ : Measurable Φ) {t : ℕ}
    (hdep : DependsOnLT Φ t) : IndepFun Φ (fun ω => ω t) (Measure.infinitePi P) := by
  classical
  have : Nonempty X := ⟨(Measure.infinitePi P).nonempty_of_neZero.some 0⟩
  let x₀ : X := Classical.arbitrary X
  let ext : (↥(range t) → X) → (ℕ → X) := fun y s => if hs : s ∈ range t then y ⟨s, hs⟩ else x₀
  have hext : Measurable ext := measurable_pi_iff.2 fun s => by
    by_cases hs : s ∈ range t
    · simp only [ext, hs, dite_true]; exact measurable_pi_apply _
    · simp only [ext, hs, dite_false]; exact measurable_const
  have hi : iIndepFun (fun s (ω : ℕ → X) => ω s) (Measure.infinitePi P) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have h2 := hi.indepFun_finset (range t) {t} (by simp) (fun s => measurable_pi_apply s)
  have h3 := h2.comp (hΦ.comp hext) (measurable_pi_apply (⟨t, mem_singleton_self t⟩ : ({t} : Finset ℕ)))
  convert h3 using 1
  all_goals first
    | rfl
    | (funext ω; exact hdep _ _ fun s hs => by simp only [ext, mem_range.2 hs, dite_true])

theorem map_prod_eval_of_dependsOnLT {Φ : (ℕ → X) → α} (hΦ : Measurable Φ) {t : ℕ}
    (hdep : DependsOnLT Φ t) :
    (Measure.infinitePi P).map (fun ω => (Φ ω, ω t)) = ((Measure.infinitePi P).map Φ).prod (P t) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hΦ.aemeasurable (measurable_pi_apply t).aemeasurable).1
    (indepFun_eval_of_dependsOnLT P hΦ hdep), Measure.infinitePi_map_eval]

/-- **Fixing the past**: `P(( Φ, ω_t) ∈ B) = ∫ P_t{y | (Φ ω, y) ∈ B} dP(ω)`. -/
theorem measure_prod_eval_of_dependsOnLT {Φ : (ℕ → X) → α} (hΦ : Measurable Φ) {t : ℕ}
    (hdep : DependsOnLT Φ t) {B : Set (α × X)} (hB : MeasurableSet B) :
    Measure.infinitePi P {ω | (Φ ω, ω t) ∈ B} = ∫⁻ ω, P t {y | (Φ ω, y) ∈ B} ∂(Measure.infinitePi P) := by
  have hm : Measurable fun ω : ℕ → X => (Φ ω, ω t) := hΦ.prodMk (measurable_pi_apply t)
  rw [show {ω | (Φ ω, ω t) ∈ B} = (fun ω => (Φ ω, ω t)) ⁻¹' B from rfl, ← Measure.map_apply hm hB,
    map_prod_eval_of_dependsOnLT P hΦ hdep, Measure.prod_apply hB,
    lintegral_map (measurable_measure_prodMk_left hB) hΦ]
  rfl

/-- **Fixing the past**, integral form: for bounded measurable `h`,
`E[h(Φ, ω_t)] = E[∫ h(Φ ω, y) dP_t(y)]`. -/
theorem integral_prod_eval_of_dependsOnLT {Φ : (ℕ → X) → α} (hΦ : Measurable Φ) {t : ℕ}
    (hdep : DependsOnLT Φ t) {h : α × X → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C) :
    ∫ ω, h (Φ ω, ω t) ∂(Measure.infinitePi P) =
      ∫ ω, (∫ y, h (Φ ω, y) ∂(P t)) ∂(Measure.infinitePi P) := by
  have hG : Measurable fun ω : ℕ → X => ω t := measurable_pi_apply t
  have hint : Integrable h (((Measure.infinitePi P).map Φ).prod (P t)) :=
    Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hC z)
  have hinner : StronglyMeasurable fun x => ∫ y, h (x, y) ∂(P t) := hh.stronglyMeasurable.integral_prod_right'
  calc ∫ ω, h (Φ ω, ω t) ∂(Measure.infinitePi P)
      = ∫ z, h z ∂((Measure.infinitePi P).map fun ω => (Φ ω, ω t)) :=
        (integral_map (hΦ.prodMk hG).aemeasurable hh.aestronglyMeasurable).symm
    _ = ∫ z, h z ∂(((Measure.infinitePi P).map Φ).prod (P t)) := by
        rw [map_prod_eval_of_dependsOnLT P hΦ hdep]
    _ = ∫ x, ∫ y, h (x, y) ∂(P t) ∂((Measure.infinitePi P).map Φ) := integral_prod _ hint
    _ = ∫ ω, (∫ y, h (Φ ω, y) ∂(P t)) ∂(Measure.infinitePi P) :=
        integral_map hΦ.aemeasurable hinner.aestronglyMeasurable

end SVaiterLib.Probability
