/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/Semialgebraic.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/Semialgebraic.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import SVaiterLib.PaperLib.ModelTheory.OMinimality.RealClosedField
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence

/-!
# Semialgebraic Base Case and Non-Vacuity Witnesses for Geometric O-Minimal Structures

Constructs the canonical semialgebraic geometric o-minimal structure on `ℝ`
(`Real.semialgebraicOMinimalStructure`), proves that the full powerset collection fails
`Real.IsOMinimalCollection`, proves that `Real.semialgebraicOMinimalStructure` is polynomially
bounded, and shows that its definable exponent field is precisely `ℚ`.

## Main declarations

- `Real.not_isOMinimalCollection_univ`: negative non-vacuity witness showing the full powerset
  collection is not o-minimal.
- `Real.semialgebraicOMinimalStructure`: canonical o-minimal structure of semialgebraic sets on `ℝ`.
- `Real.mem_semialgebraicOMinimalStructure_definableSets_iff`: membership characterization for
  `Real.semialgebraicOMinimalStructure.definableSets`.
- `Real.isPolynomiallyBounded_semialgebraicOMinimalStructure`: polynomial boundedness of the
  semialgebraic o-minimal structure on `ℝ`.
- `Real.definableExponents_semialgebraicOMinimalStructure`: exact identification of the definable
  exponents of `Real.semialgebraicOMinimalStructure` with `Set.range (Rat.cast : ℚ → ℝ)`.
-/

@[expose] public section

namespace Real

open Set Filter MvPolynomial

/-- The full powerset family `fun _ ↦ Set.univ` is not an o-minimal collection on `ℝ`: it contains
the integer set `ℤ ⊆ ℝ` in arity `1`, which is not a finite union of points and open intervals. -/
theorem not_isOMinimalCollection_univ : ¬ IsOMinimalCollection (fun _ ↦ Set.univ) := fun h ↦
  OMinimalStructure.not_isDefinable_intCast ⟨fun _ ↦ Set.univ, h⟩ (Set.mem_univ _)

/-- The graded family of semialgebraic subsets of `Fin n → ℝ` forms an o-minimal collection
expanding the real ordered field. -/
theorem isOMinimalCollection_semialgebraic :
    IsOMinimalCollection (fun n ↦ {A : Set (Fin n → ℝ) | TauCeti.IsSemialgebraic A}) :=
  ⟨fun _ ↦ TauCeti.isSemialgebraic_empty, fun _ _ hA ↦ hA.compl,
   fun _ _ _ hA hB ↦ hA.union hB, fun _ _ hA ↦ hA.preimage_comp Fin.castSucc,
   fun _ _ hA ↦ hA.preimage_comp Fin.succ,
   fun n A hA ↦ by
     change TauCeti.IsSemialgebraic _
     let e : Fin (n + 1) → Fin (n + 1) := Fin.lastCases 0 Fin.succ
     convert TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail
       (hA.preimage_comp e) using 1
     ext x; simp only [mem_ofPred_eq, mem_image, mem_preimage]
     refine ⟨fun ⟨t, ht⟩ ↦ ⟨Fin.cons t x, ?_, by ext i; simp [Fin.tail]⟩,
       fun ⟨w, hw, hw'⟩ ↦ ⟨w 0, ?_⟩⟩
     · convert ht using 1; ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [e]
     · subst hw'; convert hw using 1; ext i
       refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [e, Fin.tail],
   fun _ i j ↦ by simpa using TauCeti.isSemialgebraic_eval_lt (X i) (X j),
   fun _ P ↦ TauCeti.isSemialgebraic_eval_eq_zero P,
   fun _ hA ↦ hA.isFiniteUnionOfPointsAndIntervals_fin_one⟩

/-- The canonical o-minimal structure on `ℝ` consisting of all semialgebraic sets
`TauCeti.IsSemialgebraic`. -/
def semialgebraicOMinimalStructure : OMinimalStructure :=
  ⟨fun n ↦ {A : Set (Fin n → ℝ) | TauCeti.IsSemialgebraic A}, isOMinimalCollection_semialgebraic⟩

/-- Membership characterization for `Real.semialgebraicOMinimalStructure.definableSets`. -/
@[simp, grind =]
theorem mem_semialgebraicOMinimalStructure_definableSets_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    A ∈ semialgebraicOMinimalStructure.definableSets n ↔ TauCeti.IsSemialgebraic A := by
  rw [OMinimalStructure.definableSets_def]
  simp [semialgebraicOMinimalStructure]

private lemma exists_ne_zero_poly_of_semialgebraic_eventuallyDefinable {f : ℝ → ℝ}
    (hf : semialgebraicOMinimalStructure.IsEventuallyDefinableFun f) :
    ∃ (a : ℝ) (P : MvPolynomial (Fin 2) ℝ),
      P ≠ 0 ∧ ∀ x > a, MvPolynomial.eval ![x, f x] P = 0 := by
  obtain ⟨a, ha⟩ := hf
  rw [OMinimalStructure.isDefinableFun_iff, OMinimalStructure.isDefinable_iff,
    mem_semialgebraicOMinimalStructure_definableSets_iff] at ha
  have hG : TauCeti.IsSemialgebraic {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = f (z 0)} := by
    convert ha using 1; ext z; simp [Fin.init, show (Fin.last 1 : Fin 2) = 1 from rfl]
  have hint : interior {z : Fin 2 → ℝ | a < z 0 ∧ z 1 = f (z 0)} = ∅ := by
    ext z; simp only [mem_empty_iff_false, iff_false]; intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hw : dist (![z 0, z 1 + ε / 2] : Fin 2 → ℝ) z < ε := (dist_pi_lt_iff hε).mpr fun i ↦ by
      fin_cases i
      · simpa using hε
      · simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε
    have h1 : z 1 = f (z 0) := (interior_subset hz).2
    have h2 : z 1 + ε / 2 = f (z 0) := (hball hw).2; linarith
  obtain ⟨P, hPne, hPzero⟩ := hG.exists_ne_zero_polynomial_of_interior_eq_empty hint
  exact ⟨a, P, hPne, fun x hx ↦ hPzero ![x, f x] ⟨hx, rfl⟩⟩

private lemma poly_abs_eval_le (q : Polynomial ℝ) :
    ∃ B > (0 : ℝ), ∀ x ≥ (1 : ℝ), |q.eval x| ≤ B * x ^ q.natDegree := by
  refine ⟨(∑ i ∈ q.support, |q.coeff i|) + 1, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Polynomial.eval_eq_sum]
  calc |∑ i ∈ q.support, q.coeff i * x ^ i|
      ≤ ∑ i ∈ q.support, |q.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ q.support, |q.coeff i| * x ^ q.natDegree := Finset.sum_le_sum fun i hi ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hx (Polynomial.le_natDegree_of_mem_supp i hi)) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; linarith

private lemma poly_abs_eval_ge {q : Polynomial ℝ} (hq : q ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in atTop, c ≤ |q.eval x| := by
  by_cases hdeg : 0 < q.degree
  · exact ⟨1, one_pos, (q.abs_tendsto_atTop hdeg).eventually (eventually_ge_atTop 1)⟩
  · have hd : q.natDegree = 0 := Nat.eq_zero_of_le_zero <| WithBot.coe_le_coe.mp <|
      not_lt.mp (by rwa [Polynomial.degree_eq_natDegree hq] at hdeg)
    exact ⟨|q.coeff 0|, abs_pos.mpr (hd ▸ Polynomial.leadingCoeff_ne_zero.mpr hq),
      Eventually.of_forall fun _ ↦ by
        conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C]⟩

/-- The semialgebraic o-minimal structure on `ℝ` is polynomially bounded. -/
theorem isPolynomiallyBounded_semialgebraicOMinimalStructure :
    semialgebraicOMinimalStructure.IsPolynomiallyBounded := by
  classical
  intro f hf
  obtain ⟨a, P, hPne, hPzero⟩ := exists_ne_zero_poly_of_semialgebraic_eventuallyDefinable hf
  let d : ℕ := P.support.sup fun α ↦ α 1
  let c : ℕ → Polynomial ℝ := fun k ↦
    ∑ α ∈ P.support.filter (fun α ↦ α 1 = k), Polynomial.monomial (α 0) (P.coeff α)
  have heval_split : ∀ x y : ℝ,
      MvPolynomial.eval ![x, y] P = ∑ k ∈ Finset.range (d + 1), (c k).eval x * y ^ k := fun x y ↦ by
    rw [MvPolynomial.eval_eq', ← Finset.sum_fiberwise_of_maps_to fun α hα ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun β : Fin 2 →₀ ℕ ↦ β 1) hα))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (c k).eval x = ∑ α ∈ P.support.filter (fun α ↦ α 1 = k), P.coeff α * x ^ α 0 by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.eval_monomial], Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      (Finset.mem_filter.mp hα).2]; ring
  have hcd_ne : c d ≠ 0 := by
    obtain ⟨α₀, hα₀, hd_eq⟩ := Finset.exists_mem_eq_sup P.support
      (MvPolynomial.support_nonempty.mpr hPne) (fun α ↦ α 1)
    intro hzero
    have hcoeff : (c d).coeff (α₀ 0) = P.coeff α₀ := by
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single α₀]
      · simp
      · intro β hβ hne
        simp [Polynomial.coeff_monomial, show β 0 ≠ α₀ 0 from fun h0 ↦ hne <| Finsupp.ext fun i ↦ by
          fin_cases i <;> [exact h0; exact (Finset.mem_filter.mp hβ).2.trans hd_eq]]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hα₀, hd_eq.symm⟩))
    exact MvPolynomial.mem_support_iff.mp hα₀ (hcoeff.symm.trans (by simp [hzero]))
  have hd_pos : 1 ≤ d := by
    by_contra hd0; have hd_eq : d = 0 := by omega
    exact (Set.Ioi_infinite a) ((c 0).roots.toFinset.finite_toSet.subset fun x hx ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hd_eq ▸ hcd_ne)]
      have h0 := hPzero x hx; rw [heval_split, hd_eq] at h0; simpa using h0)
  obtain ⟨c₀, hc₀, hcd_ge⟩ := poly_abs_eval_ge hcd_ne
  choose B hB_pos hB_le using fun k ↦ poly_abs_eval_le (c k)
  let M : ℕ := (Finset.range d).sup fun k ↦ (c k).natDegree
  let S : ℝ := ∑ k ∈ Finset.range d, B k
  refine ⟨M + 1, ?_⟩
  filter_upwards [eventually_gt_atTop a, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (S / c₀), hcd_ge] with x hxa hx1 hxS hcdx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  by_cases hfx1 : |f x| ≤ 1
  · exact hfx1.trans (one_le_pow₀ hx1)
  · have hfx_gt : 1 < |f x| := lt_of_not_ge hfx1
    have hfx_pos : 0 < |f x| := zero_lt_one.trans hfx_gt
    have heq0 := hPzero x hxa; rw [heval_split, Finset.sum_range_succ] at heq0
    have hlead : |(c d).eval x| * |f x| ^ d = |∑ k ∈ Finset.range d, (c k).eval x * f x ^ k| := by
      rw [← abs_pow, ← abs_mul,
        show (c d).eval x * f x ^ d = -(∑ k ∈ Finset.range d, (c k).eval x * f x ^ k) by linarith,
        abs_neg]
    have hrhs : |∑ k ∈ Finset.range d, (c k).eval x * f x ^ k| ≤ S * x ^ M * |f x| ^ (d - 1) := by
      calc |∑ k ∈ Finset.range d, (c k).eval x * f x ^ k|
          ≤ ∑ k ∈ Finset.range d, |(c k).eval x * f x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range d, B k * x ^ M * |f x| ^ (d - 1) := Finset.sum_le_sum fun k hk ↦ by
            rw [abs_mul, abs_pow]
            exact mul_le_mul ((hB_le k x hx1).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (Finset.le_sup (f := fun j ↦ (c j).natDegree) hk))
              (hB_pos k).le))
              (pow_le_pow_right₀ hfx_gt.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
              (pow_nonneg hfx_pos.le k) (mul_nonneg (hB_pos k).le (pow_nonneg hx0 M))
        _ = S * x ^ M * |f x| ^ (d - 1) := by simp only [S, Finset.sum_mul]
    have hdiv : c₀ * |f x| ≤ S * x ^ M := le_of_mul_le_mul_right (by
      rw [mul_assoc, show |f x| * |f x| ^ (d - 1) = |f x| ^ d by
        conv_rhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']]
      exact (mul_le_mul_of_nonneg_right hcdx (pow_nonneg hfx_pos.le d)).trans (hlead ▸ hrhs))
      (pow_pos hfx_pos (d - 1))
    calc |f x| ≤ S / c₀ * x ^ M := by rw [div_mul_eq_mul_div, le_div_iff₀ hc₀, mul_comm]; exact hdiv
      _ ≤ x * x ^ M := mul_le_mul_of_nonneg_right hxS (pow_nonneg hx0 M)
      _ = x ^ (M + 1) := by rw [pow_succ']

/-- The definable exponents of the semialgebraic o-minimal structure on `ℝ` are precisely the
rational numbers `ℚ ⊆ ℝ`. -/
theorem definableExponents_semialgebraicOMinimalStructure :
    semialgebraicOMinimalStructure.definableExponents = Set.range (Rat.cast : ℚ → ℝ) := by
  classical
  refine Subset.antisymm (fun r hr ↦ ?_) (by rintro _ ⟨q, rfl⟩; exact
    OMinimalStructure.ratCast_mem_definableExponents semialgebraicOMinimalStructure q)
  by_contra hnotq
  obtain ⟨a, P, hPne, hPzero⟩ := exists_ne_zero_poly_of_semialgebraic_eventuallyDefinable
    (OMinimalStructure.mem_definableExponents_iff.mp hr)
  let expVal : (Fin 2 →₀ ℕ) → ℝ := fun α ↦ (α 0 : ℝ) + (α 1 : ℝ) * r
  have hinj : Set.InjOn expVal (P.support : Set (Fin 2 →₀ ℕ)) := fun α _ β _ heq ↦ by
    by_cases h1 : α 1 = β 1
    · have h0 : α 0 = β 0 := by
        exact_mod_cast (by dsimp only [expVal] at heq; rw [h1] at heq; linarith : (α 0 : ℝ) = β 0)
      exact Finsupp.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1]
    · have hdiff : ((α 1 : ℤ) - (β 1 : ℤ) : ℝ) ≠ 0 := fun h0 ↦ h1 <| by
        have : (α 1 : ℤ) = (β 1 : ℤ) := sub_eq_zero.mp (by exact_mod_cast h0); exact_mod_cast this
      let q : ℚ := (((β 0 : ℤ) - (α 0 : ℤ)) : ℚ) / (((α 1 : ℤ) - (β 1 : ℤ)) : ℚ)
      refine False.elim (hnotq ⟨q, ?_⟩)
      rw [show (q : ℝ) = ((β 0 : ℝ) - (α 0 : ℝ)) / ((α 1 : ℝ) - (β 1 : ℝ)) by push_cast [q]; rfl,
        div_eq_iff (by exact_mod_cast hdiff)]; dsimp only [expVal] at heq; linarith
  obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_max_image P.support expVal
    (MvPolynomial.support_nonempty.mpr hPne)
  have hsum_zero : ∀ x > max a 0,
      P.coeff α₀ + ∑ α ∈ P.support.erase α₀, P.coeff α * x ^ (expVal α - expVal α₀) = 0 := by
    intro x hx; have hxpos : 0 < x := (le_max_right _ _).trans_lt hx
    have h0 := hPzero x ((le_max_left _ _).trans_lt hx); rw [MvPolynomial.eval_eq'] at h0
    have hrew : ∑ α ∈ P.support, P.coeff α * x ^ expVal α = 0 :=
      (Finset.sum_congr rfl fun α _ ↦ by
        rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          ← Real.rpow_natCast x, ← Real.rpow_natCast (x ^ r), ← Real.rpow_mul hxpos.le,
          ← Real.rpow_add hxpos, mul_comm r]).symm.trans h0
    have hdiv := congrArg (· * x ^ (-expVal α₀)) hrew
    simp only [zero_mul, Finset.sum_mul, mul_assoc] at hdiv
    rwa [Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.rpow_add hxpos, ← sub_eq_add_neg],
      ← Finset.add_sum_erase _ _ hα₀, sub_self, Real.rpow_zero, mul_one] at hdiv
  have hsum0 : ∀ s : Finset (Fin 2 →₀ ℕ), s ⊆ P.support.erase α₀ →
      Tendsto (fun x : ℝ ↦ ∑ α ∈ s, P.coeff α * x ^ (expVal α - expVal α₀)) atTop (nhds 0) := by
    intro s; refine Finset.induction_on s (fun _ ↦ by simp) fun α s hαs ih hs ↦ ?_
    have hα := hs (Finset.mem_insert_self α s)
    have hlt : expVal α < expVal α₀ := lt_of_le_of_ne (hmax α (Finset.mem_of_mem_erase hα))
      (fun heq ↦ (Finset.ne_of_mem_erase hα) (hinj (Finset.mem_of_mem_erase hα) hα₀ heq))
    have ht0 : Tendsto (fun x : ℝ ↦ P.coeff α * x ^ (expVal α - expVal α₀)) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).const_mul (P.coeff α)
        |>.congr fun _ ↦ by rw [neg_sub]
    simpa only [Finset.sum_insert hαs, zero_add] using
      ht0.add (ih ((Finset.subset_insert α s).trans hs))
  exact (MvPolynomial.mem_support_iff.mp hα₀) (tendsto_nhds_unique
    (by simpa only [add_zero] using tendsto_const_nhds.add (hsum0 _ Subset.rfl))
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (max a 0)).mono fun x hx ↦ (hsum_zero x hx).symm)))

end Real
