/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/PowerValuation.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/PowerValuation.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import Mathlib.Analysis.Calculus.Monotone

/-!
# Polynomial Boundedness, Definable Exponents, and Miller's Power-Law Valuation Theorem

Develops eventually definable functions, polynomial boundedness, and the set of definable exponents
for geometric o-minimal structures `Real.OMinimalStructure`, establishes rational-exponent inclusion
and failure of polynomial boundedness in the presence of `Real.exp`, and proves Miller's 1994
Power-Law Valuation Theorem (`exists_unique_power_asymptotics_of_isPolynomiallyBounded`).

## Main declarations

- `Real.OMinimalStructure.IsEventuallyDefinableFun`: definability of `f : ℝ → ℝ` on some upper
  ray `(a, +∞)`.
- `Real.OMinimalStructure.IsPolynomiallyBounded`: polynomial growth bound for every eventually
  definable unary function.
- `Real.OMinimalStructure.definableExponents`: the set of exponents `r : ℝ` for which `t ↦ t ^ r`
  is eventually definable in `D`.
- `Real.OMinimalStructure.definableExponents_mono`,
  `Real.OMinimalStructure.isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents`,
  `Real.OMinimalStructure.ratCast_mem_definableExponents`,
  `Real.OMinimalStructure.not_isPolynomiallyBounded_of_eventuallyDefinable_exp`: basic exponent
  and polynomial-boundedness properties.
- `Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded`: Miller's 1994
  Power-Law Valuation Theorem.
-/

@[expose] public section

namespace Real

open Set Filter MvPolynomial

namespace OMinimalStructure

/-! ### Polynomial Boundedness and Definable Exponents -/

/-- A function `f : ℝ → ℝ` is *eventually definable in `D`* if its restriction to some upper ray
`(a, +∞)` is definable in `D`. -/
def IsEventuallyDefinableFun (D : OMinimalStructure) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, D.IsDefinableFun {x : Fin 1 → ℝ | a < x 0} (fun x ↦ f (x 0))

lemma isEventuallyDefinableFun_def (D : OMinimalStructure) (f : ℝ → ℝ) :
    D.IsEventuallyDefinableFun f =
      ∃ a : ℝ, D.IsDefinableFun {x : Fin 1 → ℝ | a < x 0} (fun x ↦ f (x 0)) := rfl

@[simp, grind =] lemma isEventuallyDefinableFun_iff {D : OMinimalStructure} {f : ℝ → ℝ} :
    D.IsEventuallyDefinableFun f ↔
      ∃ a : ℝ, D.IsDefinableFun {x : Fin 1 → ℝ | a < x 0} (fun x ↦ f (x 0)) := Iff.rfl

/-- An o-minimal structure `D` on `ℝ` is *polynomially bounded* if every eventually definable
unary function `f : ℝ → ℝ` satisfies `|f t| ≤ t ^ N` eventually for some `N : ℕ`. -/
def IsPolynomiallyBounded (D : OMinimalStructure) : Prop :=
  ∀ f : ℝ → ℝ, D.IsEventuallyDefinableFun f → ∃ N : ℕ, ∀ᶠ t in Filter.atTop, |f t| ≤ t ^ N

lemma isPolynomiallyBounded_def (D : OMinimalStructure) :
    D.IsPolynomiallyBounded = (∀ f : ℝ → ℝ, D.IsEventuallyDefinableFun f →
      ∃ N : ℕ, ∀ᶠ t in Filter.atTop, |f t| ≤ t ^ N) := rfl

@[simp, grind =] lemma isPolynomiallyBounded_iff {D : OMinimalStructure} :
    D.IsPolynomiallyBounded ↔ ∀ f : ℝ → ℝ, D.IsEventuallyDefinableFun f →
      ∃ N : ℕ, ∀ᶠ t in Filter.atTop, |f t| ≤ t ^ N := Iff.rfl

/-- The set of *definable exponents* of `D`, consisting of all `r : ℝ` for which `t ↦ t ^ r` is
eventually definable in `D`. -/
def definableExponents (D : OMinimalStructure) : Set ℝ :=
  {r : ℝ | D.IsEventuallyDefinableFun (fun t ↦ t ^ r)}

lemma definableExponents_def (D : OMinimalStructure) :
    D.definableExponents = {r : ℝ | D.IsEventuallyDefinableFun (fun t ↦ t ^ r)} := rfl

@[simp, grind =] lemma mem_definableExponents_iff {D : OMinimalStructure} {r : ℝ} :
    r ∈ D.definableExponents ↔ D.IsEventuallyDefinableFun (fun t ↦ t ^ r) := Iff.rfl

/-- Enlarging an o-minimal structure enlarges its set of definable exponents. -/
theorem definableExponents_mono {D₁ D₂ : OMinimalStructure} (h : D₁ ≤ D₂) :
    D₁.definableExponents ⊆ D₂.definableExponents := fun _ ⟨a, ha⟩ ↦ ⟨a, h 2 ha⟩

private theorem comp_vec1 {D : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    {V : Set (Fin 1 → ℝ)} {f : (Fin n → ℝ) → ℝ} {g : (Fin 1 → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) (hf : D.IsDefinableFun U f) (hUV : ∀ x ∈ U, ![f x] ∈ V) :
    D.IsDefinableFun U (fun x ↦ g ![f x]) :=
  hg.comp_map (f := fun x ↦ ![f x]) ⟨hf.definable_domain, fun i ↦ by fin_cases i; exact hf⟩ hUV

private theorem forall_pos_exists_pos_forall {D : OMinimalStructure} {H P : Set (Fin 5 → ℝ)}
    (hH : D.IsDefinable H) (hP : D.IsDefinable P) :
    D.IsDefinable {z : Fin 2 → ℝ | ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t : ℝ,
      Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t ∈ H →
      Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t ∈ P} := by
  refine (IsDefinable.forall_snoc ((IsDefinable.const_lt_coord D 0 (2 : Fin 3)).compl.union
    (((IsDefinable.const_lt_coord D 0 (3 : Fin 4)).inter
      (hH.compl.union hP).forall_snoc).exists_snoc))).of_eq
    (Set.ext fun z ↦ by
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff,
        show (2 : Fin 3) = Fin.last 2 from rfl, show (3 : Fin 4) = Fin.last 3 from rfl,
        Fin.snoc_last, or_iff_not_imp_left, not_not])

/-- Every definable exponent `r ∈ D.definableExponents` makes `x ↦ x ^ r` definable on the entire
positive ray `(0, +∞)`. -/
theorem isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents {D : OMinimalStructure} {r : ℝ}
    (hr : r ∈ D.definableExponents) :
    D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ (x 0) ^ r) := by
  obtain ⟨a, ha⟩ := hr
  let M : ℝ := max a 0 + 1; have hM : 0 < M := by positivity
  let U₁ : Set (Fin 1 → ℝ) := {x | M < x 0}; let U₂ : Set (Fin 1 → ℝ) := {x | 0 < x 0 ∧ x 0 ≤ M}
  have hU₁ : D.IsDefinable U₁ := IsDefinable.const_lt_coord D M 0
  have hU₂ : D.IsDefinable U₂ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_le_const D 0 M)
  have hf₁ : D.IsDefinableFun U₁ (fun x ↦ (x 0) ^ r) :=
    ha.mono hU₁ fun _ hx ↦ ((le_max_left a 0).trans_lt (lt_add_one _)).trans hx
  let c : ℝ := M * (M + 1); have hc : 0 < c := by positivity
  have hf₂ : D.IsDefinableFun U₂ (fun x ↦ (x 0) ^ r) :=
    ((IsDefinableFun.const hU₂ (c ^ r)).div
      (comp_vec1 hf₁ ((IsDefinableFun.const hU₂ c).div (IsDefinableFun.proj hU₂ 0)
        fun _ hx ↦ hx.1.ne') fun _ hx ↦ by
          change M < c / _; rw [lt_div_iff₀ hx.1]; nlinarith [mul_le_mul_of_nonneg_left hx.2 hM.le])
      fun _ hx ↦ (Real.rpow_pos_of_pos (div_pos hc hx.1) r).ne').congr fun _ hx ↦ by
        dsimp only [Matrix.cons_val_zero]; rw [Real.div_rpow hc.le hx.1.le, div_div_eq_mul_div,
          mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc r).ne']
  rw [show {x : Fin 1 → ℝ | 0 < x 0} = U₁ ∪ U₂ by
    ext x; simp only [mem_union, mem_ofPred_eq, U₁, U₂]
    exact ⟨fun h0 ↦ (lt_or_ge M (x 0)).imp_right (And.intro h0), fun h ↦ h.elim hM.trans And.left⟩]
  exact hf₁.glue hf₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every rational number is a definable exponent in every o-minimal structure on `ℝ`. -/
theorem ratCast_mem_definableExponents (D : OMinimalStructure) (q : ℚ) :
    (q : ℝ) ∈ D.definableExponents := by
  have hnat : ∀ (m d : ℕ), 0 < d → D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0}
      (fun x ↦ (x 0) ^ ((m : ℝ) / (d : ℝ))) := fun m d hd ↦ by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine (((IsDefinable.const_lt_coord D 0 (0 : Fin 2)).inter
      (IsDefinable.const_lt_coord D 0 (1 : Fin 2))).inter
      (IsDefinable.poly_zero D (X 1 ^ d - X 0 ^ m))).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq, map_sub, map_pow, eval_X, sub_eq_zero, Fin.init,
      Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
    refine ⟨fun ⟨⟨hz0, hz1⟩, hpow⟩ ↦ ⟨hz0, ?_⟩, fun ⟨hz0, hzeq⟩ ↦
      ⟨⟨hz0, hzeq.symm ▸ Real.rpow_pos_of_pos hz0 _⟩, by
        rw [hzeq, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le, div_mul_cancel₀ _ hd'.ne',
          Real.rpow_natCast]⟩⟩
    have h1 : (z 1 ^ (d : ℝ)) ^ (d : ℝ)⁻¹ = (z 0 ^ (m : ℝ)) ^ (d : ℝ)⁻¹ :=
      congrArg (· ^ (d : ℝ)⁻¹) (by simpa only [Real.rpow_natCast] using hpow)
    rwa [← Real.rpow_mul hz1.le, ← Real.rpow_mul hz0.le, mul_inv_cancel₀ hd'.ne',
      Real.rpow_one, ← div_eq_mul_inv] at h1
  refine ⟨0, ?_⟩; rw [Rat.cast_def]
  by_cases hnum : 0 ≤ q.num
  · exact (by exact_mod_cast Int.toNat_of_nonneg hnum : ((q.num.toNat : ℕ) : ℝ) = q.num) ▸
      hnat q.num.toNat q.den q.den_pos
  · have hm : (((-q.num).toNat : ℕ) : ℝ) = -(q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -q.num by omega)
    exact ((hnat (-q.num).toNat q.den q.den_pos).inv
      fun _ hx ↦ (Real.rpow_pos_of_pos hx _).ne').congr fun _ hx ↦ by
        dsimp only; rw [hm, neg_div, Real.rpow_neg hx.le, inv_inv]

/-- No o-minimal structure on `ℝ` in which `Real.exp` is eventually definable is polynomially
bounded. -/
theorem not_isPolynomiallyBounded_of_eventuallyDefinable_exp {D : OMinimalStructure}
    (hexp : D.IsEventuallyDefinableFun Real.exp) : ¬ D.IsPolynomiallyBounded := fun hpoly ↦ by
  obtain ⟨N, hN⟩ := hpoly Real.exp hexp
  obtain ⟨t, ht1, ht2, htpos⟩ :=
    (hN.and (((Real.tendsto_exp_div_pow_atTop N).eventually (eventually_gt_atTop (2 : ℝ))).and
      (eventually_gt_atTop (0 : ℝ)))).exists
  rw [abs_of_pos (Real.exp_pos t)] at ht1
  linarith [(lt_div_iff₀ (pow_pos htpos N)).mp ht2, pow_pos htpos N]

/-! ### Miller's 1994 Power-Law Valuation Theorem -/

private lemma isDefinable₁On_of_isDefinableFun {D : OMinimalStructure} {U : Set ℝ} {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ U} (fun x ↦ f (x 0))) :
    D.lang.IsDefinable₁On Set.univ f U :=
  ⟨definable_lang_iff.mpr hf.definable_domain, definable_lang_iff.mpr (hf.of_eq <| Set.ext fun _ ↦
    by simp only [mem_ofPred_eq, Set.mem_graphOn, Fin.init, Fin.castSucc_zero, Fin.last]; tauto)⟩

private lemma exists_continuous_regime_Ioi_of_isEventuallyDefinableFun {D : OMinimalStructure}
    {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    ∃ b > (0 : ℝ), D.IsDefinableFun {x : Fin 1 → ℝ | b < x 0} (fun x ↦ f (x 0)) ∧
      ContinuousOn f (Set.Ioi b) ∧ Set.HasStrictMonotonicityRegimeOn f (Set.Ioi b) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1; have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Ioo 0 M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hg : D.IsDefinableFun U (fun u ↦ f (u 0)⁻¹) :=
    comp_vec1 ha ((IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne')
      fun _ hu ↦ haM.trans ((lt_inv_comm₀ hu.1 hM).mp hu.2)
  obtain ⟨k, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On (inv_pos.mpr hM)
      (isDefinable₁On_of_isDefinableFun (U := Set.Ioo 0 M⁻¹) (f := fun u ↦ f u⁻¹) hg)
  let c₁ := c (Fin.succ 0)
  have hc₁ : 0 < c₁ := by
    simpa only [Fin.castSucc_zero, hc0] using hc_mono (Fin.castSucc_lt_succ (i := 0))
  have hcell0 : ContinuousOn (fun u ↦ f u⁻¹) (Set.Ioo 0 c₁) ∧
      Set.HasStrictMonotonicityRegimeOn (fun u ↦ f u⁻¹) (Set.Ioo 0 c₁) := by
    simpa only [Fin.castSucc_zero, hc0] using hcells 0
  have hb : 0 < c₁⁻¹ := inv_pos.mpr hc₁
  have hab : a < c₁⁻¹ :=
    haM.trans_le ((le_inv_comm₀ hc₁ hM).mp (hclast ▸ hc_mono.monotone (Fin.le_last _)))
  have him : Set.MapsTo Inv.inv (Set.Ioi c₁⁻¹) (Set.Ioo 0 c₁) := fun _ hx ↦
    ⟨inv_pos.mpr (hb.trans hx), (inv_lt_comm₀ (hb.trans hx) hc₁).mpr hx⟩
  refine ⟨c₁⁻¹, hb, ha.mono (IsDefinable.const_lt_coord D c₁⁻¹ 0) fun _ hx ↦ hab.trans hx,
    (hcell0.1.comp (continuousOn_inv₀.mono fun _ hx ↦ (hb.trans hx).ne') him).congr
      (fun _ _ ↦ by simp), ?_⟩
  rcases hcell0.2 with ⟨C, hC⟩ | hmono | hanti
  · exact .const C fun _ hx ↦ by simpa using hC _ (him hx)
  · exact .strictAntiOn fun _ hx _ hy hxy ↦ by
      simpa using hmono (him hy) (him hx) (inv_strictAnti₀ (hb.trans hx) hxy)
  · exact .strictMonoOn fun _ hx _ hy hxy ↦ by
      simpa using hanti (him hy) (him hx) (inv_strictAnti₀ (hb.trans hx) hxy)

private lemma tendsto_atTop_trichotomy_of_isEventuallyDefinableFun {D : OMinimalStructure}
    {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    (∃ L : ℝ, Tendsto f atTop (nhds L)) ∨ Tendsto f atTop atTop ∨ Tendsto f atTop atBot := by
  obtain ⟨b, _, _, _, hreg⟩ := exists_continuous_regime_Ioi_of_isEventuallyDefinableFun hf
  have hmono_case : ∀ g : ℝ → ℝ, StrictMonoOn g (Set.Ioi b) →
      (∃ L : ℝ, Tendsto g atTop (nhds L)) ∨ Tendsto g atTop atTop := fun g hmono ↦ by
    have hne : (g '' Set.Ioi b).Nonempty := ⟨g (b + 1), b + 1, lt_add_one b, rfl⟩
    by_cases hbdd : BddAbove (g '' Set.Ioi b)
    · refine Or.inl ⟨sSup (g '' Set.Ioi b), tendsto_order.mpr ⟨fun m hm ↦ ?_, fun u hu ↦
        (eventually_gt_atTop b).mono fun _ hx ↦ (le_csSup hbdd ⟨_, hx, rfl⟩).trans_lt hu⟩⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, hmy⟩ := exists_lt_of_lt_csSup hne hm
      exact (eventually_gt_atTop y).mono fun _ hx ↦ hmy.trans (hmono hy (hy.trans hx) hx)
    · refine Or.inr (tendsto_atTop_atTop.mpr fun C ↦ ?_)
      obtain ⟨_, ⟨y, hy, rfl⟩, hCy⟩ := not_bddAbove_iff.mp hbdd C
      exact ⟨y + 1, fun _ hx ↦ (hCy.trans (hmono hy (hy.trans ((lt_add_one y).trans_le hx))
        ((lt_add_one y).trans_le hx))).le⟩
  rcases hreg with ⟨C, hC⟩ | hmono | hanti
  · exact Or.inl ⟨C, tendsto_const_nhds.congr'
      ((eventually_gt_atTop b).mono fun _ h ↦ (hC _ h).symm)⟩
  · exact (hmono_case f hmono).imp_right Or.inl
  · rcases hmono_case (fun x ↦ -f x) (fun _ hx _ hy hxy ↦ neg_lt_neg (hanti hx hy hxy)) with
      ⟨L, hL⟩ | htop
    · exact Or.inl ⟨-L, by simpa only [neg_neg] using hL.neg⟩
    · exact Or.inr (Or.inr ((tendsto_neg_atTop_atBot.comp htop).congr fun _ ↦ neg_neg _))

private lemma isDefinable_hasDerivAt_graph {D : OMinimalStructure} {a₀ : ℝ} {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {x : Fin 1 → ℝ | a₀ < x 0} (fun x ↦ f (x 0))) :
    D.IsDefinable {z : Fin 2 → ℝ | a₀ < z 0 ∧ HasDerivAt f (z 1) (z 0)} := by
  let G : Set (Fin 2 → ℝ) :=
    {z | Fin.init z ∈ {x : Fin 1 → ℝ | a₀ < x 0} ∧ z (Fin.last 1) = f (Fin.init z 0)}
  let P₇ : Set (Fin 7 → ℝ) := {w | a₀ < w 4} ∩ {w | w ∘ ![4, 5] ∈ G} ∩ {w | w ∘ ![0, 6] ∈ G} ∩
    {w | eval w ((X 5 - X 6 - X 1 * (X 4 - X 0)) ^ 2) ≤ eval w ((X 2 * (X 4 - X 0)) ^ 2)}
  have hP₅ : D.IsDefinable {w : Fin 5 → ℝ | ∃ uv : Fin 2 → ℝ, Fin.append w uv ∈ P₇} :=
    ((((IsDefinable.const_lt_coord D a₀ (4 : Fin 7)).inter (hf.preimage_coord ![4, 5])).inter
      (hf.preimage_coord ![0, 6])).inter (IsDefinable.poly_le D _ _)).exists_append
  let H₅ : Set (Fin 5 → ℝ) := ({w | w 4 = w 0}ᶜ ∩ {w | eval w (X 0 - X 3) < eval w (X 4)}) ∩
    {w | eval w (X 4) < eval w (X 0 + X 3)}
  have hH₅ : D.IsDefinable H₅ :=
    (((IsDefinable.eq_coord D (4 : Fin 5) 0).compl).inter
      ((IsDefinable.poly_le D (X 4) (X 0 - X 3)).compl.of_eq (by ext w; simp))).inter
      ((IsDefinable.poly_le D (X 0 + X 3) (X 4)).compl.of_eq (by ext w; simp))
  refine ((IsDefinable.const_lt_coord D a₀ (0 : Fin 2)).inter
    (forall_pos_exists_pos_forall hH₅ hP₅)).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq]; refine and_congr_right fun hz0 ↦ ?_
  have hP₅_iff : ∀ ε δ t,
      (∃ uv : Fin 2 → ℝ, Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t) uv ∈ P₇) ↔
        a₀ < t ∧ (f t - f (z 0) - z 1 * (t - z 0)) ^ 2 ≤ (ε * (t - z 0)) ^ 2 := fun ε δ t ↦ by
    change (∃ uv : Fin 2 → ℝ, (((a₀ < t ∧ a₀ < t ∧ uv 0 = f t) ∧ a₀ < z 0 ∧ uv 1 = f (z 0)) ∧
      eval (Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t) uv) _ ≤ _)) ↔ _
    simp only [map_pow, map_sub, map_mul, eval_X]
    change (∃ uv : Fin 2 → ℝ, (((a₀ < t ∧ a₀ < t ∧ uv 0 = f t) ∧ a₀ < z 0 ∧ uv 1 = f (z 0)) ∧
      (uv 0 - uv 1 - z 1 * (t - z 0)) ^ 2 ≤ (ε * (t - z 0)) ^ 2)) ↔ _
    exact ⟨fun ⟨_, ⟨⟨⟨ht, _, hu⟩, _, hv⟩, hsq⟩⟩ ↦ ⟨ht, hu ▸ hv ▸ hsq⟩,
      fun ⟨ht, hsq⟩ ↦ ⟨![f t, f (z 0)], ⟨⟨⟨ht, ht, rfl⟩, hz0, rfl⟩, hsq⟩⟩⟩
  have hH₅_iff : ∀ ε δ t, Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t ∈ H₅ ↔
      t ≠ z 0 ∧ z 0 - δ < t ∧ t < z 0 + δ := fun _ _ _ ↦ by
    simp only [H₅, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, map_sub, map_add, eval_X]
    exact and_assoc
  have hslope : ∀ t ≠ z 0, (f t - f (z 0)) / (t - z 0) - z 1 =
      (f t - f (z 0) - z 1 * (t - z 0)) / (t - z 0) := fun t hne ↦ by
    have : t - z 0 ≠ 0 := sub_ne_zero.mpr hne; field_simp
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun hall ε hε ↦ ?_, fun hderiv ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδt⟩ := hall (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t hne htd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at htd
    obtain ⟨_, hsq⟩ :=
      (hP₅_iff _ _ _).mp (hδt t ((hH₅_iff _ _ _).mpr ⟨hne, by linarith, by linarith⟩))
    have habs : |f t - f (z 0) - z 1 * (t - z 0)| ≤ ε / 2 * |t - z 0| := by
      simpa only [abs_mul, abs_of_pos (half_pos hε)] using sq_le_sq.mp hsq
    rw [Real.dist_eq, slope_def_field, hslope t hne, abs_div]
    linarith [(div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr habs]
  · obtain ⟨δ₁, hδ₁, hδ₁t⟩ := hderiv ε hε
    refine ⟨min δ₁ (z 0 - a₀), lt_min hδ₁ (sub_pos.mpr hz0), fun t htH ↦ ?_⟩
    obtain ⟨hne, hlo, hhi⟩ := (hH₅_iff _ _ _).mp htH
    have hlt := hδ₁t hne
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left δ₁ (z 0 - a₀)])
    rw [Real.dist_eq, slope_def_field, hslope t hne, abs_div,
      div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))] at hlt
    exact (hP₅_iff _ _ _).mpr ⟨by linarith [min_le_right δ₁ (z 0 - a₀)],
      sq_le_sq.mpr (by rw [abs_mul, abs_of_pos hε]; exact hlt.le)⟩

private lemma exists_definable_hasDerivAt_Ioi {D : OMinimalStructure} {f : ℝ → ℝ}
    (hf : D.IsEventuallyDefinableFun f) :
    ∃ a > (0 : ℝ), D.IsDefinableFun {x : Fin 1 → ℝ | a < x 0} (fun x ↦ deriv f (x 0)) ∧
      ∀ x > a, HasDerivAt f (deriv f x) x := by
  obtain ⟨a₀, ha₀_pos, hfa₀, _, hreg⟩ := exists_continuous_regime_Ioi_of_isEventuallyDefinableFun hf
  have hG := isDefinable_hasDerivAt_graph hfa₀
  have hSdiff : D.IsDefinable {x : Fin 1 → ℝ | a₀ < x 0 ∧ DifferentiableAt ℝ f (x 0)} :=
    hG.exists_snoc.of_eq <| Set.ext fun x ↦ ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2.differentiableAt⟩,
      fun ⟨h1, h2⟩ ↦ ⟨deriv f (x 0), h1, h2.hasDerivAt⟩⟩
  let E : Set ℝ := {t : ℝ | a₀ < t ∧ ¬ DifferentiableAt ℝ f t}
  have hE_fupi : E.IsFiniteUnionOfPointsAndIntervals := by
    have hSn : D.IsDefinable {x : Fin 1 → ℝ | a₀ < x 0 ∧ ¬ DifferentiableAt ℝ f (x 0)} :=
      ((IsDefinable.const_lt_coord D a₀ 0).sdiff hSdiff).of_eq (by ext x; simp; tauto)
    convert hSn.isFiniteUnionOfPointsAndIntervals_fin_one using 1; ext t; simp [E]
  have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioi a₀ → DifferentiableAt ℝ f x := by
    have hfrom : ∀ g, MonotoneOn g (Set.Ioi a₀) →
        ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioi a₀ → DifferentiableAt ℝ g x := fun _ hm ↦
      hm.ae_differentiableWithinAt_of_mem.mono fun _ hx h ↦
        (hx h).differentiableAt (isOpen_Ioi.mem_nhds h)
    rcases hreg with ⟨C, hC⟩ | hmono | hanti
    · exact hfrom f fun _ hx _ hy _ ↦ by rw [hC _ hx, hC _ hy]
    · exact hfrom f hmono.monotoneOn
    · exact (hfrom (fun x ↦ -f x) fun _ hx _ hy hxy ↦
        neg_le_neg (hanti.antitoneOn hx hy hxy)).mono fun _ hx h ↦ by simpa using (hx h).neg
  have hE_fin : E.Finite := by_contra fun hinf ↦ by
    obtain ⟨u, v, huv, hsub⟩ := hE_fupi.infinite_iff_exists_Ioo_subset.mp hinf
    rw [MeasureTheory.ae_iff] at hae
    have hzero := MeasureTheory.measure_mono_null hsub
      (MeasureTheory.measure_mono_null (fun t ht ↦ by simp [E] at ht; simp [ht.1, ht.2]) hae)
    rw [Real.volume_Ioo] at hzero; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne' hzero
  obtain ⟨M, hM⟩ := hE_fin.bddAbove
  let a : ℝ := max a₀ M + 1; have ha₀a : a₀ < a := (le_max_left _ _).trans_lt (lt_add_one _)
  have hdiff : ∀ x > a, DifferentiableAt ℝ f x := fun x hx ↦ by_contra fun hnd ↦ by
    linarith [hM (⟨ha₀a.trans hx, hnd⟩ : x ∈ E), le_max_right a₀ M]
  refine ⟨a, ha₀_pos.trans ha₀a,
    ((IsDefinable.const_lt_coord D a (0 : Fin 2)).inter hG).of_eq (Set.ext fun z ↦ ?_),
    fun x hx ↦ (hdiff x hx).hasDerivAt⟩
  simp only [mem_inter_iff, mem_ofPred_eq, Fin.init, Fin.castSucc_zero,
    show (Fin.last 1 : Fin 2) = 1 from rfl]
  exact ⟨fun ⟨hza, _, hd⟩ ↦ ⟨hza, hd.unique (hdiff (z 0) hza).hasDerivAt⟩,
    fun ⟨hza, hzeq⟩ ↦ ⟨hza, ha₀a.trans hza, hzeq.symm ▸ (hdiff (z 0) hza).hasDerivAt⟩⟩

private lemma log_exp_mvt {a b₁ b₂ : ℝ} {f f' : ℝ → ℝ} (ha : 0 < a) (hb₁ : a < b₁) (hb : b₁ < b₂)
    (hpos : ∀ x > a, 0 < f x) (hderiv : ∀ x > a, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo b₁ b₂,
      Real.log (f b₂) - Real.log (f b₁) = (c * f' c / f c) * (Real.log b₂ - Real.log b₁) := by
  let φ : ℝ → ℝ := fun u ↦ Real.log (f (Real.exp u))
  have hb₁_pos : 0 < b₁ := ha.trans hb₁; have hb₂_pos : 0 < b₂ := hb₁_pos.trans hb
  have hlog_lt : Real.log b₁ < Real.log b₂ := Real.log_lt_log hb₁_pos hb
  have hφ : ∀ u ∈ Set.Icc (Real.log b₁) (Real.log b₂),
      HasDerivAt φ (Real.exp u * f' (Real.exp u) / f (Real.exp u)) u := fun u hu ↦ by
    have hexp : a < Real.exp u :=
      hb₁.trans_le (Real.exp_log hb₁_pos ▸ Real.exp_le_exp.mpr hu.1)
    simpa only [φ, Function.comp_def, mul_comm] using
      ((hderiv _ hexp).comp u (Real.hasDerivAt_exp u)).log (hpos _ hexp).ne'
  obtain ⟨u₀, hu₀, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hlog_lt
    (fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hφ u (Set.Ioo_subset_Icc_self hu))
  refine ⟨Real.exp u₀, ⟨Real.exp_log hb₁_pos ▸ Real.exp_lt_exp.mpr hu₀.1,
    Real.exp_log hb₂_pos ▸ Real.exp_lt_exp.mpr hu₀.2⟩, ?_⟩
  simpa only [φ, Real.exp_log hb₁_pos, Real.exp_log hb₂_pos] using
    (div_mul_cancel₀ _ (sub_ne_zero.mpr hlog_lt.ne')).symm.trans (congrArg (· * _) hslope).symm

private lemma exp_log_add_mul_sub_log {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (r : ℝ) : Real.exp (Real.log u + r * (Real.log v - Real.log w)) = u * v ^ r / w ^ r := by
  rw [Real.exp_add, Real.exp_log hu, mul_sub, Real.exp_sub, mul_div_assoc,
    show Real.exp (r * Real.log v) = v ^ r by rw [Real.rpow_def_of_pos hv, mul_comm],
    show Real.exp (r * Real.log w) = w ^ r by rw [Real.rpow_def_of_pos hw, mul_comm]]

private lemma not_tendsto_logDeriv_atTop {D : OMinimalStructure} (hpoly : D.IsPolynomiallyBounded)
    {a : ℝ} {f f' : ℝ → ℝ} (ha : 0 < a) (hf : D.IsEventuallyDefinableFun f)
    (hpos : ∀ x > a, 0 < f x) (hderiv : ∀ x > a, HasDerivAt f (f' x) x)
    (htop : Tendsto (fun x ↦ x * f' x / f x) atTop atTop) : False := by
  obtain ⟨N, hN⟩ := hpoly f hf
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htop.eventually (eventually_ge_atTop (N + 1 : ℝ)))
  let b : ℝ := max a (max M 1) + 1
  have hab : a < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hb : 0 < b := ha.trans hab; have hfb : 0 < f b := hpos b hab
  obtain ⟨t, ht_b, ht_N, ht_big⟩ :=
    ((eventually_gt_atTop b).and (hN.and (eventually_gt_atTop (b ^ (N + 1) / f b)))).exists
  obtain ⟨c, hc, hmvt⟩ := log_exp_mvt ha hab ht_b hpos hderiv
  have hMb : M ≤ b := (le_max_left M 1).trans ((le_max_right a _).trans (lt_add_one _).le)
  have hexp := Real.exp_le_exp.mpr (show Real.log (f b) + ((N + 1 : ℕ) : ℝ) *
      (Real.log t - Real.log b) ≤ Real.log (f t) by
    have := mul_le_mul_of_nonneg_right (hM c (hMb.trans hc.1.le))
      (sub_pos.mpr (Real.log_lt_log hb ht_b)).le; push_cast; linarith)
  rw [Real.exp_log (hpos t (hab.trans ht_b)), exp_log_add_mul_sub_log hfb (hb.trans ht_b) hb,
    Real.rpow_natCast, Real.rpow_natCast] at hexp
  rw [abs_of_pos (hpos t (hab.trans ht_b))] at ht_N
  have h2 : f b * t ^ (N + 1) ≤ t ^ N * b ^ (N + 1) :=
    (div_le_iff₀ (pow_pos hb _)).mp (hexp.trans ht_N)
  have h3 : f b * t ≤ b ^ (N + 1) := le_of_mul_le_mul_left
    (by rw [pow_succ, ← mul_assoc, mul_comm (f b), mul_assoc] at h2; exact h2)
    (pow_pos (hb.trans ht_b) N)
  rw [div_lt_iff₀ hfb, mul_comm] at ht_big; linarith

private lemma not_tendsto_atTop_of_logDeriv_tendsto_zero {D : OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {b : ℝ} {g g' : ℝ → ℝ} (hb : 0 < b)
    (hg : D.IsDefinableFun {x : Fin 1 → ℝ | b < x 0} (fun x ↦ g (x 0)))
    (hpos : ∀ x > b, 0 < g x) (hcont : ContinuousOn g (Set.Ioi b))
    (hmono : StrictMonoOn g (Set.Ioi b)) (htop : Tendsto g atTop atTop)
    (hderiv : ∀ x > b, HasDerivAt g (g' x) x)
    (hlog : Tendsto (fun x ↦ x * g' x / g x) atTop (nhds 0)) : False := by
  let b₀ : ℝ := b + 1; have hb₀ : b < b₀ := lt_add_one b; let y₀ : ℝ := g b₀
  have hsurj : ∀ y > y₀, ∃ x > b₀, g x = y := fun y hy ↦ by
    obtain ⟨x₁, hx₁b, hx₁g⟩ :=
      ((eventually_gt_atTop b₀).and (htop.eventually (eventually_gt_atTop y))).exists
    obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc hx₁b.le
      (hcont.mono fun _ ht ↦ hb₀.trans_le ht.1) ⟨hy.le, hx₁g.le⟩
    exact ⟨x, lt_of_le_of_ne hxIcc.1 (fun heq ↦ hy.ne' (by rw [← hgx, ← heq])), hgx⟩
  let ginv : ℝ → ℝ := fun y ↦ if h : y > y₀ then Classical.choose (hsurj y h) else 0
  have hspec : ∀ y > y₀, b₀ < ginv y ∧ g (ginv y) = y := fun y hy ↦ by
    simp only [ginv, hy, ↓reduceDIte]; exact Classical.choose_spec (hsurj y hy)
  obtain ⟨N, hN⟩ := hpoly ginv ⟨y₀,
    (((IsDefinable.const_lt_coord D y₀ (0 : Fin 2)).inter
      (IsDefinable.const_lt_coord D b₀ (1 : Fin 2))).inter
      (hg.preimage_coord ![1, 0])).of_eq (Set.ext fun z ↦ by
        simp only [mem_inter_iff, mem_ofPred_eq, Function.comp_apply, Matrix.cons_val_zero,
          Fin.init, Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
        exact ⟨fun ⟨⟨hz0, hz1⟩, _, hgz⟩ ↦ ⟨hz0, hmono.injOn (hb₀.trans hz1)
            (hb₀.trans (hspec _ hz0).1) (hgz.symm.trans (hspec _ hz0).2.symm)⟩,
          fun ⟨hz0, hz1⟩ ↦ ⟨⟨hz0, hz1 ▸ (hspec _ hz0).1⟩, hb₀.trans (hz1 ▸ (hspec _ hz0).1),
            hz1 ▸ (hspec _ hz0).2.symm⟩⟩)⟩
  let ε : ℝ := 1 / (2 * (N + 1 : ℝ))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hlog.eventually (Iio_mem_nhds (by positivity : 0 < ε)))
  let x₀ : ℝ := max b₀ (max M 1) + 1; let C : ℝ := g x₀ / x₀ ^ ε
  have hx₀_b₀ : b₀ < x₀ := (le_max_left _ _).trans_lt (lt_add_one _)
  have hx₀_pos : 0 < x₀ := (hb.trans hb₀).trans hx₀_b₀
  have hbound : ∀ x > x₀, g x ≤ C * x ^ ε := fun x hx ↦ by
    obtain ⟨c, hc, hmvt⟩ := log_exp_mvt hb (hb₀.trans hx₀_b₀) hx hpos hderiv
    have hMx₀ : M ≤ x₀ := (le_max_left M 1).trans ((le_max_right b₀ _).trans (lt_add_one _).le)
    have hexp := Real.exp_le_exp.mpr (show Real.log (g x) ≤
        Real.log (g x₀) + ε * (Real.log x - Real.log x₀) by
      linarith [mul_le_mul_of_nonneg_right (hM c (hMx₀.trans hc.1.le)).le
        (sub_pos.mpr (Real.log_lt_log hx₀_pos hx)).le])
    rw [Real.exp_log (hpos x ((hb₀.trans hx₀_b₀).trans hx)),
      exp_log_add_mul_sub_log (hpos x₀ (hb₀.trans hx₀_b₀)) (hx₀_pos.trans hx) hx₀_pos] at hexp
    simpa only [C, div_mul_eq_mul_div] using hexp
  have hNε : (N : ℝ) * ε < 1 := by
    dsimp only [ε]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  obtain ⟨x, hx_gt, hx_N, hx_pow⟩ := ((eventually_gt_atTop x₀).and ((htop.eventually hN).and
    ((tendsto_rpow_atTop (sub_pos.mpr hNε)).eventually (eventually_gt_atTop (C ^ N))))).exists
  have hx_pos : 0 < x := hx₀_pos.trans hx_gt
  have hgx_le : (g x) ^ N ≤ C ^ N * x ^ ((N : ℝ) * ε) :=
    (pow_le_pow_left₀ (hpos x ((hb₀.trans hx₀_b₀).trans hx_gt)).le (hbound x hx_gt) N).trans_eq
      (by rw [mul_pow, ← Real.rpow_natCast (x ^ ε), ← Real.rpow_mul hx_pos.le, mul_comm ε])
  have hgx := hmono hb₀ (hb₀.trans (hx₀_b₀.trans hx_gt)) (hx₀_b₀.trans hx_gt)
  rw [hmono.injOn (hb₀.trans (hspec _ hgx).1) (hb₀.trans (hx₀_b₀.trans hx_gt)) (hspec _ hgx).2,
    abs_of_pos hx_pos] at hx_N
  have hmul := mul_lt_mul_of_pos_right hx_pow (Real.rpow_pos_of_pos hx_pos ((N : ℝ) * ε))
  rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one] at hmul; linarith

private lemma tendsto_ratio_rpow_of_logDeriv {a e : ℝ} {f f' : ℝ → ℝ} (ha : 0 < a)
    (hpos : ∀ x > a, 0 < f x) (hderiv : ∀ x > a, HasDerivAt f (f' x) x)
    (he_lim : Tendsto (fun x ↦ x * f' x / f x) atTop (nhds e)) :
    ∀ x > (0 : ℝ), Tendsto (fun y ↦ f (x * y) / f y) atTop (nhds (x ^ e)) := fun x hx ↦ by
  by_cases hx1 : x = 1
  · subst hx1; rw [Real.one_rpow]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop a).mono fun y hy ↦ by
      dsimp only; rw [one_mul, div_self (hpos y hy).ne'])
  · have hlog_ratio :
        Tendsto (fun y ↦ Real.log (f (x * y) / f y)) atTop (nhds (e * Real.log x)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hlogx_ne : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp he_lim (ε / |Real.log x|) (div_pos hε (abs_pos.mpr hlogx_ne)))
      refine (eventually_gt_atTop (max (max a M) (max a M / x) + 1)).mono fun y hy ↦ ?_
      have hy_gt : max a M < y := (le_max_left _ _).trans_lt ((lt_add_one _).trans hy)
      have hxy_gt : max a M < x * y :=
        ((div_lt_iff₀ hx).mp ((le_max_right _ _).trans_lt ((lt_add_one _).trans hy))).trans_eq
          (mul_comm y x)
      have hy_a : a < y := (le_max_left _ _).trans_lt hy_gt
      have hxy_a : a < x * y := (le_max_left _ _).trans_lt hxy_gt
      have hy_pos : 0 < y := ha.trans hy_a
      have hlog_eq : Real.log (x * y) - Real.log y = Real.log x := by
        rw [Real.log_mul hx.ne' hy_pos.ne', add_sub_cancel_right]
      rw [Real.log_div (hpos _ hxy_a).ne' (hpos y hy_a).ne', Real.dist_eq]
      obtain ⟨c, hcM, hceq⟩ : ∃ c ≥ M,
          Real.log (f (x * y)) - Real.log (f y) = (c * f' c / f c) * Real.log x := by
        rcases lt_or_gt_of_ne hx1 with hx_lt | hx_gt
        · obtain ⟨c, hc, hmvt⟩ :=
            log_exp_mvt ha hxy_a (mul_lt_of_lt_one_left hy_pos hx_lt) hpos hderiv
          exact ⟨c, ((le_max_right _ _).trans_lt hxy_gt).le.trans hc.1.le, by
            rw [show Real.log y - Real.log (x * y) = -Real.log x by linarith] at hmvt; linarith⟩
        · obtain ⟨c, hc, hmvt⟩ :=
            log_exp_mvt ha hy_a (lt_mul_of_one_lt_left hy_pos hx_gt) hpos hderiv
          exact ⟨c, ((le_max_right _ _).trans_lt hy_gt).le.trans hc.1.le, by rw [hmvt, hlog_eq]⟩
      rw [hceq, show (c * f' c / f c) * Real.log x - e * Real.log x =
        (c * f' c / f c - e) * Real.log x by ring, abs_mul]
      exact (lt_div_iff₀ (abs_pos.mpr hlogx_ne)).mp (by simpa only [Real.dist_eq] using hM c hcM)
    have hexp_lim := (Real.continuous_exp.tendsto (e * Real.log x)).comp hlog_ratio
    rw [mul_comm e, ← Real.rpow_def_of_pos hx] at hexp_lim
    refine hexp_lim.congr' ((eventually_gt_atTop (max a (a / x))).mono fun y hy ↦ Real.exp_log <|
      div_pos (hpos (x * y) (by
        linarith [(div_lt_iff₀ hx).mp ((le_max_right _ _).trans_lt hy), mul_comm x y]))
        (hpos y ((le_max_left _ _).trans_lt hy)))

private lemma mem_definableExponents_of_ratio_tendsto {D : OMinimalStructure} {a e : ℝ}
    {f : ℝ → ℝ} (hf : D.IsDefinableFun {t : Fin 1 → ℝ | a < t 0} (fun t ↦ f (t 0)))
    (hpos : ∀ x > a, 0 < f x)
    (hratio : ∀ x > (0 : ℝ), Tendsto (fun y ↦ f (x * y) / f y) atTop (nhds (x ^ e))) :
    e ∈ D.definableExponents := by
  refine ⟨0, ?_⟩
  let G : Set (Fin 2 → ℝ) :=
    {z | Fin.init z ∈ {t : Fin 1 → ℝ | a < t 0} ∧ z (Fin.last 1) = f (Fin.init z 0)}
  let Q₈ : Set (Fin 8 → ℝ) := {w | a < w 4} ∩ {w | eval w (C a) < eval w (X 0 * X 4)} ∩
    {w | w ∘ ![5, 6] ∈ G} ∩ {w | w ∘ ![4, 7] ∈ G} ∩ {w | eval w (X 5 - X 0 * X 4) = 0} ∩
    {w | eval w ((X 6 - X 1 * X 7) ^ 2) ≤ eval w ((X 2 * X 7) ^ 2)}
  have hQ₅ : D.IsDefinable {w : Fin 5 → ℝ | ∃ u : Fin 3 → ℝ, Fin.append w u ∈ Q₈} :=
    ((((((IsDefinable.const_lt_coord D a (4 : Fin 8)).inter
      ((IsDefinable.poly_le D (X 0 * X 4) (C a)).compl.of_eq (by ext w; simp))).inter
      (hf.preimage_coord ![5, 6])).inter (hf.preimage_coord ![4, 7])).inter
      (IsDefinable.poly_zero D _)).inter (IsDefinable.poly_le D _ _)).exists_append
  refine ((IsDefinable.const_lt_coord D 0 (0 : Fin 2)).inter
    (forall_pos_exists_pos_forall (IsDefinable.lt_coord D (3 : Fin 5) 4) hQ₅)).of_eq
    (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, Fin.init, Fin.castSucc_zero,
    show (Fin.last 1 : Fin 2) = 1 from rfl]
  refine and_congr_right fun hz0 ↦ ?_
  have hQ₅_iff : ∀ ε M y,
      (∃ u : Fin 3 → ℝ, Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z ε) M) y) u ∈ Q₈) ↔
        a < y ∧ a < z 0 * y ∧ (f (z 0 * y) - z 1 * f y) ^ 2 ≤ (ε * f y) ^ 2 := fun ε M y ↦ by
    change (∃ u : Fin 3 → ℝ, (((((a < y ∧ eval _ _ < eval _ _) ∧ a < u 0 ∧ u 1 = f (u 0)) ∧
      a < y ∧ u 2 = f y) ∧ eval _ _ = 0) ∧ eval _ _ ≤ eval _ _)) ↔ _
    simp only [map_pow, map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
    change (∃ u : Fin 3 → ℝ, (((((a < y ∧ a < z 0 * y) ∧ a < u 0 ∧ u 1 = f (u 0)) ∧
      a < y ∧ u 2 = f y) ∧ u 0 = z 0 * y) ∧ (u 1 - z 1 * u 2) ^ 2 ≤ (ε * u 2) ^ 2)) ↔ _
    exact ⟨fun ⟨_, ⟨⟨⟨⟨⟨hy, hxy⟩, _, hu1⟩, _, hu2⟩, hu0⟩, hsq⟩⟩ ↦
        ⟨hy, hxy, (hu0 ▸ hu1) ▸ hu2 ▸ hsq⟩,
      fun ⟨hy, hxy, hsq⟩ ↦ ⟨![z 0 * y, f (z 0 * y), f y],
        ⟨⟨⟨⟨⟨hy, hxy⟩, hxy, rfl⟩, hy, rfl⟩, rfl⟩, hsq⟩⟩⟩
  refine ⟨fun hall ↦ tendsto_nhds_unique (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) (hratio (z 0) hz0),
    fun hz1 ε hε ↦ ?_⟩
  · obtain ⟨M, _, hM⟩ := hall (ε / 2) (half_pos hε)
    refine (eventually_gt_atTop M).mono fun y hy ↦ ?_
    obtain ⟨hy_a, _, hsq⟩ := (hQ₅_iff _ _ _).mp (hM y hy); have hfy := hpos y hy_a
    have habs : |f (z 0 * y) - z 1 * f y| ≤ ε / 2 * f y := by
      simpa only [abs_of_pos (mul_pos (half_pos hε) hfy)] using sq_le_sq.mp hsq
    rw [Real.dist_eq, show f (z 0 * y) / f y - z 1 = (f (z 0 * y) - z 1 * f y) / f y by
      field_simp [hfy.ne'], abs_div, abs_of_pos hfy]
    exact ((div_le_iff₀ hfy).mpr habs).trans_lt (half_lt_self hε)
  · obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (hratio (z 0) hz0) ε hε)
    let M : ℝ := max (max M₁ 0) (max a (a / z 0)) + 1
    refine ⟨M, ((le_max_right M₁ 0).trans (le_max_left _ _)).trans_lt (lt_add_one _),
      fun y hMy ↦ ?_⟩
    change M < y at hMy
    have hy_a : a < y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ((lt_add_one _).trans hMy)
    have hxy_a : a < z 0 * y := by
      linarith [(div_lt_iff₀ hz0).mp
        (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ((lt_add_one _).trans hMy)),
        mul_comm (z 0) y]
    have hlt := hM₁ y
      (((le_max_left _ _).trans (le_max_left _ _)).trans_lt ((lt_add_one _).trans hMy)).le
    have hfy := hpos y hy_a
    rw [Real.dist_eq, show f (z 0 * y) / f y - z 0 ^ e = (f (z 0 * y) - z 0 ^ e * f y) / f y by
      field_simp [hfy.ne'], abs_div, abs_of_pos hfy, div_lt_iff₀ hfy] at hlt
    exact (hQ₅_iff _ _ _).mpr ⟨hy_a, hxy_a,
      hz1 ▸ sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hε hfy)]; exact hlt.le)⟩

private lemma exists_power_asymptotics_pos {D : OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f)
    (hpos_ev : ∀ᶠ t in atTop, 0 < f t) :
    ∃ a > (0 : ℝ), ∃ f' : ℝ → ℝ,
      D.IsDefinableFun {t : Fin 1 → ℝ | a < t 0} (fun t ↦ f' (t 0)) ∧
      (∀ x > a, HasDerivAt f (f' x) x) ∧
      ∃ e ∈ D.definableExponents, ∃ c ≠ (0 : ℝ),
        Tendsto (fun x ↦ f x * x ^ (-e)) atTop (nhds c) ∧
        Tendsto (fun x ↦ (f x - c * x ^ e) / f x) atTop (nhds 0) ∧
        Tendsto (fun x ↦ x * f' x / f x) atTop (nhds e) := by
  obtain ⟨a₁, ha₁_pos, hf'_def, hf'_deriv⟩ := exists_definable_hasDerivAt_Ioi hf
  obtain ⟨a₂, hf_def⟩ := hf; obtain ⟨a₃, ha₃⟩ := Filter.eventually_atTop.mp hpos_ev
  let a : ℝ := max a₁ (max a₂ a₃) + 1; let Ua : Set (Fin 1 → ℝ) := {t | a < t 0}
  have ha₁a : a₁ < a := (le_max_left _ _).trans_lt (lt_add_one _)
  have ha₂a : a₂ < a := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have ha_pos : 0 < a := ha₁_pos.trans ha₁a
  have hpos : ∀ x > a, 0 < f x := fun x hx ↦
    ha₃ x (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ((lt_add_one _).trans hx)).le
  have hderiv : ∀ x > a, HasDerivAt f (deriv f x) x := fun x hx ↦ hf'_deriv x (ha₁a.trans hx)
  have hUa : D.IsDefinable Ua := IsDefinable.const_lt_coord D a 0
  have hf_Ua : D.IsDefinableFun Ua (fun t ↦ f (t 0)) := hf_def.mono hUa fun _ h ↦ ha₂a.trans h
  have hf'_Ua : D.IsDefinableFun Ua (fun t ↦ deriv f (t 0)) :=
    hf'_def.mono hUa fun _ h ↦ ha₁a.trans h
  have he_exists : ∃ e : ℝ, Tendsto (fun x ↦ x * deriv f x / f x) atTop (nhds e) := by
    rcases tendsto_atTop_trichotomy_of_isEventuallyDefinableFun (f := fun x ↦ x * deriv f x / f x)
      ⟨a, ((IsDefinableFun.proj hUa 0).mul hf'_Ua).div hf_Ua fun _ ht ↦ (hpos _ ht).ne'⟩ with
      hlim | htop | hbot
    · exact hlim
    · exact False.elim (not_tendsto_logDeriv_atTop hpoly ha_pos ⟨a, hf_Ua⟩ hpos hderiv htop)
    · exact False.elim (not_tendsto_logDeriv_atTop hpoly ha_pos
        ⟨a, hf_Ua.inv fun _ ht ↦ (hpos _ ht).ne'⟩ (fun x hx ↦ inv_pos.mpr (hpos x hx))
        (fun x hx ↦ (hderiv x hx).inv (hpos x hx).ne')
        ((tendsto_neg_atBot_atTop.comp hbot).congr' ((eventually_gt_atTop a).mono fun x hx ↦ by
          dsimp only [Function.comp_apply]; field_simp [(hpos x hx).ne'])))
  obtain ⟨e, he_lim⟩ := he_exists
  have he_mem := mem_definableExponents_of_ratio_tendsto hf_Ua hpos
    (tendsto_ratio_rpow_of_logDeriv ha_pos hpos hderiv he_lim)
  let g : ℝ → ℝ := fun x ↦ f x * x ^ (-e)
  have hg_def : D.IsEventuallyDefinableFun g := ⟨a, hf_Ua.mul
    ((((isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents he_mem).mono hUa
        fun _ ht ↦ ha_pos.trans ht).inv
      fun _ ht ↦ (Real.rpow_pos_of_pos (ha_pos.trans ht) e).ne').congr
      fun _ ht ↦ (Real.rpow_neg (ha_pos.trans ht).le e).symm)⟩
  let g' : ℝ → ℝ := fun x ↦ deriv f x * x ^ (-e) + f x * (-e * x ^ (-e - 1))
  have hg_deriv : ∀ x > a, HasDerivAt g (g' x) x := fun x hx ↦
    (hderiv x hx).mul (Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hx).ne'))
  have hg_log : Tendsto (fun x ↦ x * g' x / g x) atTop (nhds 0) := by
    have hsub : Tendsto (fun x ↦ x * deriv f x / f x - e) atTop (nhds 0) := by
      simpa only [sub_self] using he_lim.sub (tendsto_const_nhds (x := e))
    refine hsub.congr' ((eventually_gt_atTop a).mono fun x hx ↦ ?_)
    have hx_pos := ha_pos.trans hx
    have hstep : x * x ^ (-e - 1) = x ^ (-e) := by
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos]; ring_nf
    dsimp only [g, g']
    rw [show x * (deriv f x * x ^ (-e) + f x * (-e * x ^ (-e - 1))) =
        (x * deriv f x - e * f x) * x ^ (-e) by
      rw [mul_add, show x * (f x * (-e * x ^ (-e - 1))) = -e * f x * (x * x ^ (-e - 1)) by ring,
        hstep]; ring,
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hx_pos (-e)).ne']
    field_simp [(hpos x hx).ne']
  obtain ⟨b, _, hg_b, hg_cont, hg_reg⟩ :=
    exists_continuous_regime_Ioi_of_isEventuallyDefinableFun hg_def
  let b₁ : ℝ := max a b + 1
  have hab₁ : a < b₁ := (le_max_left _ _).trans_lt (lt_add_one _)
  have hbb₁ : b < b₁ := (le_max_right _ _).trans_lt (lt_add_one _)
  have hb₁_pos : 0 < b₁ := ha_pos.trans hab₁
  have hg_pos : ∀ x > b₁, 0 < g x := fun x hx ↦
    mul_pos (hpos x (hab₁.trans hx)) (Real.rpow_pos_of_pos (hb₁_pos.trans hx) (-e))
  have hg_lim : ∃ c > (0 : ℝ), Tendsto g atTop (nhds c) := by
    have hnot_bot : ¬ Tendsto g atTop atBot := fun hbot ↦ by
      obtain ⟨x, hx1, hx2⟩ :=
        ((eventually_gt_atTop b₁).and (hbot.eventually (eventually_lt_atBot 0))).exists
      linarith [hg_pos x hx1]
    have hg_b₁ : D.IsDefinableFun {x : Fin 1 → ℝ | b₁ < x 0} (fun x ↦ g (x 0)) :=
      hg_b.mono (IsDefinable.const_lt_coord D b₁ 0) fun _ hx ↦ hbb₁.trans hx
    have hg_c₁ : ContinuousOn g (Set.Ioi b₁) := hg_cont.mono fun _ hx ↦ hbb₁.trans hx
    rcases hg_reg.mono (V := Set.Ioi b₁) (fun _ hx ↦ hbb₁.trans hx) with ⟨C, hC⟩ | hmono | hanti
    · exact ⟨C, hC (b₁ + 1) (lt_add_one b₁) ▸ hg_pos (b₁ + 1) (lt_add_one b₁),
        tendsto_const_nhds.congr' ((eventually_gt_atTop b₁).mono fun _ hx ↦ (hC _ hx).symm)⟩
    · rcases tendsto_atTop_trichotomy_of_isEventuallyDefinableFun hg_def with ⟨c, hc⟩ | htop | hbot
      · exact ⟨c, (hg_pos (b₁ + 1) (lt_add_one b₁)).trans_le (ge_of_tendsto hc <|
          (eventually_gt_atTop (b₁ + 1)).mono fun _ hx ↦
            (hmono (lt_add_one b₁) ((lt_add_one b₁).trans hx) hx).le), hc⟩
      · exact False.elim (not_tendsto_atTop_of_logDeriv_tendsto_zero hpoly hb₁_pos hg_b₁
          hg_pos hg_c₁ hmono htop (fun x hx ↦ hg_deriv x (hab₁.trans hx)) hg_log)
      · exact False.elim (hnot_bot hbot)
    · rcases tendsto_atTop_trichotomy_of_isEventuallyDefinableFun hg_def with ⟨c, hc⟩ | htop | hbot
      · by_cases hc0 : 0 < c
        · exact ⟨c, hc0, hc⟩
        · have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0)
            (ge_of_tendsto hc ((eventually_gt_atTop b₁).mono fun x hx ↦ (hg_pos x hx).le))
          subst hc_eq
          refine False.elim (not_tendsto_atTop_of_logDeriv_tendsto_zero hpoly hb₁_pos
            (hg_b₁.inv fun _ hx ↦ (hg_pos _ hx).ne') (fun x hx ↦ inv_pos.mpr (hg_pos x hx))
            (hg_c₁.inv₀ fun x hx ↦ (hg_pos x hx).ne')
            (fun _ hx _ hy hxy ↦ inv_strictAnti₀ (hg_pos _ hy) (hanti hx hy hxy))
            (Filter.Tendsto.inv_tendsto_nhdsGT_zero
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
                g hc ((eventually_gt_atTop b₁).mono hg_pos)))
            (fun x hx ↦ (hg_deriv x (hab₁.trans hx)).inv (hg_pos x hx).ne')
            (((by simpa only [neg_zero] using hg_log.neg) :
                Tendsto (fun x ↦ -(x * g' x / g x)) atTop (nhds 0)).congr'
              ((eventually_gt_atTop b₁).mono fun x hx ↦ by field_simp [(hg_pos x hx).ne'])))
      · obtain ⟨x, hx1, hx2⟩ := ((eventually_gt_atTop (b₁ + 1)).and
          (htop.eventually (eventually_gt_atTop (g (b₁ + 1))))).exists
        linarith [hanti (lt_add_one b₁) ((lt_add_one b₁).trans hx1) hx1]
      · exact False.elim (hnot_bot hbot)
  obtain ⟨c, hc_pos, hc_lim⟩ := hg_lim
  refine ⟨a, ha_pos, deriv f, hf'_Ua, hderiv, e, he_mem, c, hc_pos.ne', hc_lim, ?_, he_lim⟩
  have hrel : Tendsto (fun x ↦ 1 - c / g x) atTop (nhds 0) := by
    simpa only [div_self hc_pos.ne', sub_self, Pi.div_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := c)).div hc_lim hc_pos.ne')
  refine hrel.congr' ((eventually_gt_atTop a).mono fun x hx ↦ by
    dsimp only [g]; rw [Real.rpow_neg (ha_pos.trans hx).le]
    field_simp [(hpos x hx).ne', (Real.rpow_pos_of_pos (ha_pos.trans hx) e).ne'])

/-- **Miller's Power-Law Valuation Theorem (1994).** In any polynomially bounded o-minimal
structure `D` on `ℝ`, every eventually definable, eventually nonvanishing function `f : ℝ → ℝ` is
eventually differentiable with definable derivative `f'`, and admits a unique definable exponent
`e ∈ D.definableExponents` and a unique nonzero leading coefficient `c ≠ 0` such that
`f x * x ^ (-e) → c`, `(f x - c * x ^ e) / f x → 0`, and `x * f' x / f x → e` as `x → +∞`. -/
theorem exists_unique_power_asymptotics_of_isPolynomiallyBounded
    {D : OMinimalStructure} (hpoly : D.IsPolynomiallyBounded)
    {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f)
    (hne : ∀ᶠ t in Filter.atTop, f t ≠ 0) :
    ∃ a > (0 : ℝ), ∃ f' : ℝ → ℝ,
      D.IsDefinableFun {t : Fin 1 → ℝ | a < t 0} (fun t ↦ f' (t 0)) ∧
      (∀ x > a, HasDerivAt f (f' x) x) ∧
      ∃! e : ℝ, ∃! c : ℝ,
        e ∈ D.definableExponents ∧
        c ≠ 0 ∧
        Filter.Tendsto (fun x ↦ f x * x ^ (-e)) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun x ↦ (f x - c * x ^ e) / f x) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun x ↦ x * f' x / f x) Filter.atTop (nhds e) := by
  have hsign : (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, 0 < -f t) := by
    obtain ⟨b, _, _, hcont, _⟩ := exists_continuous_regime_Ioi_of_isEventuallyDefinableFun hf
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hne; let b₀ : ℝ := max b M + 1
    have hne₀ : ∀ x ∈ Set.Ioi b₀, f x ≠ 0 :=
      fun x hx ↦ hM x (((le_max_right _ _).trans_lt (lt_add_one _)).trans hx).le
    have hcont₀ : ContinuousOn f (Set.Ioi b₀) :=
      hcont.mono fun _ hx ↦ ((le_max_left _ _).trans_lt (lt_add_one _)).trans hx
    rcases lt_or_gt_of_ne (hne₀ (b₀ + 1) (lt_add_one b₀)) with hneg | hpos
    · exact Or.inr ((eventually_gt_atTop b₀).mono fun x hx ↦ neg_pos.mpr (by_contra fun hge ↦
        let ⟨y, hy, hfy⟩ := isPreconnected_Ioi.intermediate_value (lt_add_one b₀) hx hcont₀
          ⟨hneg.le, not_lt.mp hge⟩; hne₀ y hy hfy))
    · exact Or.inl ((eventually_gt_atTop b₀).mono fun x hx ↦ by_contra fun hle ↦
        let ⟨y, hy, hfy⟩ := isPreconnected_Ioi.intermediate_value hx (lt_add_one b₀) hcont₀
          ⟨not_lt.mp hle, hpos.le⟩; hne₀ y hy hfy)
  obtain ⟨a, ha, f', hf'_def, hf'_deriv, e, he, c, hc, h1, h2, h3⟩ :=
    hsign.elim (exists_power_asymptotics_pos hpoly hf) fun hneg ↦ by
      obtain ⟨a₀, ha₀⟩ := hf
      obtain ⟨a, ha, g', hg'_def, hg'_deriv, e, he, c, hc, h1, h2, h3⟩ :=
        exists_power_asymptotics_pos hpoly ⟨a₀, ha₀.neg⟩ hneg
      exact ⟨a, ha, fun x ↦ -g' x, hg'_def.neg, fun x hx ↦ by
          simpa only [show (-fun t ↦ -f t) = f from funext fun _ ↦ neg_neg _] using
            (hg'_deriv x hx).neg,
        e, he, -c, neg_ne_zero.mpr hc, by simpa only [neg_mul, neg_neg] using h1.neg,
        h2.congr fun _ ↦ by ring, h3.congr fun _ ↦ by ring⟩
  exact ⟨a, ha, f', hf'_def, hf'_deriv, e,
    ⟨c, ⟨he, hc, h1, h2, h3⟩, fun _ ⟨_, _, h1', _, _⟩ ↦ tendsto_nhds_unique h1' h1⟩,
    fun _ ⟨_, ⟨_, _, _, _, h3'⟩, _⟩ ↦ tendsto_nhds_unique h3' h3⟩

end OMinimalStructure

end Real
