import Mathlib
import SVaiterLib.Conservative.Basic
import SVaiterLib.Conservative.Curves
import SVaiterLib.Conservative.Lemmas

/-!
# Circulations, potentials, and the chain-rule characterization of conservative fields

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §2.

## Main results

* `aestronglyMeasurable_supportMax` (Lemma 1, th:integrability): for `D` with closed graph and nonempty compact
  values and `γ` absolutely continuous on `[0, 1]`, `t ↦ max_{v ∈ D(γ t)} ⟪γ'(t), v⟫` is measurable (no local
  boundedness needed); `intervalIntegrable_supportMax`, `intervalIntegrable_supportMin` (with local boundedness).
* `IsConservativeField.integral_supportMin_eq_zero`, `IsConservativeField.ae_supportMax_eq_supportMin`
  (Remark 1, rem:min).
* `IsConservativeField.integral_supportMax_eq_integral_supportMin` (Remark 3(a)): path independence.
* `IsPotential.sub_eq_integral_supportMax`, `IsPotential.sub_eq_integral_supportMin`: `f (γ 1) - f (γ 0)` is
  the max (and the min) circulation along every absolutely continuous `γ`.
* `IsPotential.lipschitzOnWith`, `IsPotential.locallyLipschitz` (Remark 3(d)).
* `IsConservativeFieldFor.sub_eq_integral_inner`, `IsPotential.sub_eq_integral_inner` (Remark 2,
  rem:aumannIntegral): integral of `⟪γ', v⟫` along any selection `v t ∈ D (γ t)`.
* `IsPotential.chainRuleAlong`, `isPotential_iff_forall_chainRuleAlong` (Lemma 2, lem:chainRuleAC),
  `isConservativeFieldFor_iff_isPotential`.
* `IsConservativeField.isPotential_integral_segment`, `isConservativeField_iff_exists_isConservativeFieldFor`,
  `IsConservativeFieldFor.exists_eq_add_const` (existence and uniqueness of the potential).
* `IsConservativeField.mono`, `IsConservativeField.convexHull` (Remark 3(e), Definition 1 form; the primary-form
  statements are `IsConservativeFieldFor.mono`, `IsConservativeFieldFor.convexHull` in `Conservative/Lemmas`).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal Pointwise

namespace SVaiterLib.Conservative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Support functions -/

section Support

variable {K : Set E} {u v : E}

theorem supportMax_smul_of_nonneg (K : Set E) (u : E) {c : ℝ} (hc : 0 ≤ c) :
    supportMax K (c • u) = c * supportMax K u := by
  have : (fun v ↦ ⟪c • u, v⟫) '' K = c • ((fun v ↦ ⟪u, v⟫) '' K) := by
    rw [← Set.image_smul, Set.image_image]; simp [real_inner_smul_left]
  rw [supportMax, supportMax, this, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

theorem supportMin_smul_of_nonneg (K : Set E) (u : E) {c : ℝ} (hc : 0 ≤ c) :
    supportMin K (c • u) = c * supportMin K u := by
  have : (fun v ↦ ⟪c • u, v⟫) '' K = c • ((fun v ↦ ⟪u, v⟫) '' K) := by
    rw [← Set.image_smul, Set.image_image]; simp [real_inner_smul_left]
  rw [supportMin, supportMin, this, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

theorem supportMax_neg (K : Set E) (u : E) : supportMax K (-u) = -supportMin K u := by
  have : (fun v ↦ ⟪-u, v⟫) '' K = (-1 : ℝ) • ((fun v ↦ ⟪u, v⟫) '' K) := by
    rw [← Set.image_smul, Set.image_image]; simp [inner_neg_left]
  rw [supportMax, supportMin, this, Real.sSup_smul_of_nonpos (by norm_num), smul_eq_mul, neg_one_mul]

private theorem continuous_inner_left' (u : E) : Continuous fun v : E ↦ ⟪u, v⟫ := by fun_prop

/-- Same statement as `le_supportMax` in `Conservative/AEGradient` (kept private to avoid a name clash). -/
private theorem le_supportMax (hK : IsCompact K) (hv : v ∈ K) (u : E) : ⟪u, v⟫ ≤ supportMax K u :=
  le_csSup ((hK.image (continuous_inner_left' u)).bddAbove) (mem_image_of_mem _ hv)

theorem supportMin_le (hK : IsCompact K) (hv : v ∈ K) (u : E) : supportMin K u ≤ ⟪u, v⟫ :=
  csInf_le ((hK.image (continuous_inner_left' u)).bddBelow) (mem_image_of_mem _ hv)

theorem exists_supportMax_eq (hK : IsCompact K) (hne : K.Nonempty) (u : E) :
    ∃ v ∈ K, supportMax K u = ⟪u, v⟫ := by
  obtain ⟨v, hv, h⟩ := (hK.image (continuous_inner_left' u)).sSup_mem (hne.image _)
  exact ⟨v, hv, h.symm⟩

theorem supportMin_le_supportMax (hK : IsCompact K) (hne : K.Nonempty) (u : E) :
    supportMin K u ≤ supportMax K u :=
  let ⟨_, hv⟩ := hne
  (supportMin_le hK hv u).trans (le_supportMax hK hv u)

/-- If `⟪u, v⟫ = a` for all `v ∈ K` and `K` is nonempty, then `supportMax K u = a` (same statement as
`supportMax_eq_of_forall` in `Conservative/AEGradient`; kept private to avoid a name clash). -/
private theorem supportMax_eq_of_forall (hne : K.Nonempty) {a : ℝ} (h : ∀ v ∈ K, ⟪u, v⟫ = a) :
    supportMax K u = a := by
  have : (fun v ↦ ⟪u, v⟫) '' K = {a} := by
    refine (eq_singleton_iff_nonempty_unique_mem.2 ⟨hne.image _, ?_⟩)
    rintro _ ⟨v, hv, rfl⟩; exact h v hv
  rw [supportMax, this, csSup_singleton]

theorem supportMin_eq_of_forall (hne : K.Nonempty) {a : ℝ} (h : ∀ v ∈ K, ⟪u, v⟫ = a) :
    supportMin K u = a := by
  have : (fun v ↦ ⟪u, v⟫) '' K = {a} := by
    refine (eq_singleton_iff_nonempty_unique_mem.2 ⟨hne.image _, ?_⟩)
    rintro _ ⟨v, hv, rfl⟩; exact h v hv
  rw [supportMin, this, csInf_singleton]

theorem supportMax_zero (hne : K.Nonempty) : supportMax K 0 = 0 :=
  supportMax_eq_of_forall hne fun v _ ↦ inner_zero_left v

theorem abs_supportMax_le (hK : IsCompact K) (hne : K.Nonempty) {M : ℝ} (hM : ∀ v ∈ K, ‖v‖ ≤ M)
    (u : E) : |supportMax K u| ≤ M * ‖u‖ := by
  obtain ⟨v, hv, h⟩ := exists_supportMax_eq hK hne u
  rw [h]
  calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ ≤ ‖u‖ * M := by gcongr; exact hM v hv
    _ = M * ‖u‖ := mul_comm _ _

theorem abs_supportMin_le (hK : IsCompact K) (hne : K.Nonempty) {M : ℝ} (hM : ∀ v ∈ K, ‖v‖ ≤ M)
    (u : E) : |supportMin K u| ≤ M * ‖u‖ := by
  have h := abs_supportMax_le hK hne hM (-u)
  rwa [supportMax_neg, abs_neg, norm_neg] at h

theorem supportMax_le_add (hK : IsCompact K) (hne : K.Nonempty) {M : ℝ} (hM : ∀ v ∈ K, ‖v‖ ≤ M)
    (u u' : E) : supportMax K u ≤ supportMax K u' + M * ‖u - u'‖ := by
  obtain ⟨v, hv, h⟩ := exists_supportMax_eq hK hne u
  rw [h]
  have h1 : ⟪u, v⟫ = ⟪u', v⟫ + ⟪u - u', v⟫ := by rw [inner_sub_left]; ring
  have h2 : ⟪u - u', v⟫ ≤ M * ‖u - u'‖ :=
    (real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hM v hv)
  linarith [le_supportMax hK hv u']

/-- The support function of a nonempty compact set is continuous (indeed Lipschitz). -/
theorem continuous_supportMax (hK : IsCompact K) (hne : K.Nonempty) : Continuous (supportMax K) := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hM : ∀ v ∈ K, ‖v‖ ≤ (C.toNNReal : ℝ) := fun v hv ↦ (hC v hv).trans (Real.le_coe_toNNReal C)
  refine (LipschitzWith.of_le_add_mul C.toNNReal fun u u' ↦ ?_).continuous
  rw [dist_eq_norm]
  exact supportMax_le_add hK hne hM u u'

end Support

/-! ### Lemma 1: measurability of the circulation integrand -/

section Measurability

variable {D : E → Set E}

omit [InnerProductSpace ℝ E] in
/-- Local boundedness gives a uniform bound on compact sets. -/
theorem LocallyBounded.exists_norm_le_of_isCompact (hD : LocallyBounded D) {S : Set E}
    (hS : IsCompact S) : ∃ M, ∀ x ∈ S, ∀ v ∈ D x, ‖v‖ ≤ M := by
  choose U hU hB using hD
  obtain ⟨t, -, hcov⟩ := hS.elim_nhds_subcover U fun x _ ↦ hU x
  have hb : Bornology.IsBounded (⋃ x ∈ t, ⋃ y ∈ U x, D y) :=
    (Bornology.isBounded_biUnion_finset t).2 fun x _ ↦ hB x
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  refine ⟨M, fun x hx v hv ↦ hM v ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion₂.2 ⟨y, hy, mem_iUnion₂.2 ⟨x, hxy, hv⟩⟩

variable [FiniteDimensional ℝ E]

private theorem isClosed_setOf_exists_mem_norm_le (hcg : HasClosedGraph D) (u : E) (a : ℝ) (n : ℕ) :
    IsClosed {x | ∃ v ∈ D x, ‖v‖ ≤ n ∧ a ≤ ⟪u, v⟫} := by
  refine isSeqClosed_iff_isClosed.1 fun x p hx hxp ↦ ?_
  choose v hv hvn hva using hx
  obtain ⟨b, hb, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : E))
    (r := n)) (x := v) fun k ↦ by simpa using hvn k
  rw [Metric.isClosed_closedBall.closure_eq] at hb
  refine ⟨b, hcg.mem_of_tendsto (hxp.comp hφ.tendsto_atTop) hlim (.of_forall fun k ↦ hv (φ k)),
    by simpa using hb, ?_⟩
  exact ge_of_tendsto ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim)
    (.of_forall fun k ↦ hva (φ k))

private theorem measurable_supportMax_apply [MeasurableSpace E] [BorelSpace E] (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) (u : E) :
    Measurable fun x ↦ supportMax (D x) u := by
  refine measurable_of_Ici fun a ↦ ?_
  have : (fun x ↦ supportMax (D x) u) ⁻¹' Ici a = ⋃ n : ℕ, {x | ∃ v ∈ D x, ‖v‖ ≤ n ∧ a ≤ ⟪u, v⟫} := by
    ext x
    simp only [mem_preimage, mem_Ici, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨v, hv, hmax⟩ := exists_supportMax_eq (hcpt x) (hne x) u
      exact ⟨⌈‖v‖⌉₊, v, hv, Nat.le_ceil _, hmax ▸ h⟩
    · rintro ⟨n, v, hv, -, h⟩
      exact h.trans (le_supportMax (hcpt x) hv u)
  rw [this]
  exact MeasurableSet.iUnion fun n ↦ (isClosed_setOf_exists_mem_norm_le hcg u a n).measurableSet

/-- Joint measurability of `(x, u) ↦ max_{v ∈ D x} ⟪u, v⟫` (a Carathéodory function: continuous in `u`,
measurable in `x`). -/
private theorem measurable_supportMax_prod [MeasurableSpace E] [BorelSpace E] (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) :
    Measurable fun p : E × E ↦ supportMax (D p.1) p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun u x ↦ supportMax (D x) u)
    (fun x ↦ continuous_supportMax (hcpt x) (hne x)) (measurable_supportMax_apply hcg hcpt hne)
  exact h.comp measurable_swap

private theorem measurable_supportMin_prod [MeasurableSpace E] [BorelSpace E] (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) :
    Measurable fun p : E × E ↦ supportMin (D p.1) p.2 := by
  have h := ((measurable_supportMax_prod hcg hcpt hne).comp
    (measurable_fst.prodMk measurable_snd.neg)).neg
  convert h using 1
  funext p
  simp [supportMax_neg]

private theorem aestronglyMeasurable_comp_curve [MeasurableSpace E] [BorelSpace E] {G : E × E → ℝ}
    (hG : Measurable G) {γ : ℝ → E} {s : Set ℝ} (hγ : ContinuousOn γ s) (hs : MeasurableSet s) :
    AEStronglyMeasurable (fun t ↦ G (γ t, deriv γ t)) (volume.restrict s) :=
  (hG.comp_aemeasurable ((hγ.aestronglyMeasurable hs).aemeasurable.prodMk
    (measurable_deriv γ).aemeasurable)).aestronglyMeasurable

/-- **Lemma 1** (th:integrability), general form: for `D` with closed graph and nonempty compact values and
`γ` continuous on a measurable set `s`, `t ↦ max_{v ∈ D(γ t)} ⟪γ'(t), v⟫` is a.e.-strongly measurable on `s`.
No local boundedness is needed. -/
theorem aestronglyMeasurable_supportMax_of_continuousOn (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) {γ : ℝ → E} {s : Set ℝ}
    (hγ : ContinuousOn γ s) (hs : MeasurableSet s) :
    AEStronglyMeasurable (fun t ↦ supportMax (D (γ t)) (deriv γ t)) (volume.restrict s) := by
  borelize E
  exact aestronglyMeasurable_comp_curve (measurable_supportMax_prod hcg hcpt hne) hγ hs

theorem aestronglyMeasurable_supportMin_of_continuousOn (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) {γ : ℝ → E} {s : Set ℝ}
    (hγ : ContinuousOn γ s) (hs : MeasurableSet s) :
    AEStronglyMeasurable (fun t ↦ supportMin (D (γ t)) (deriv γ t)) (volume.restrict s) := by
  borelize E
  exact aestronglyMeasurable_comp_curve (measurable_supportMin_prod hcg hcpt hne) hγ hs

/-- **Lemma 1** (th:integrability) of arXiv:1909.10300v4: if `D` has closed graph and nonempty compact values
and `γ` is absolutely continuous on `[0, 1]`, then `t ↦ max_{v ∈ D(γ t)} ⟪γ'(t), v⟫` is (a.e.-strongly)
measurable on `[0, 1]`. -/
theorem aestronglyMeasurable_supportMax (hcg : HasClosedGraph D) (hcpt : ∀ x, IsCompact (D x))
    (hne : ∀ x, (D x).Nonempty) {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    AEStronglyMeasurable (fun t ↦ supportMax (D (γ t)) (deriv γ t)) (volume.restrict (Icc 0 1)) := by
  have h := hγ.continuousOn
  rw [uIcc_of_le zero_le_one] at h
  exact aestronglyMeasurable_supportMax_of_continuousOn hcg hcpt hne h measurableSet_Icc

/-- The `min` form of Lemma 1 (th:integrability). -/
theorem aestronglyMeasurable_supportMin (hcg : HasClosedGraph D) (hcpt : ∀ x, IsCompact (D x))
    (hne : ∀ x, (D x).Nonempty) {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    AEStronglyMeasurable (fun t ↦ supportMin (D (γ t)) (deriv γ t)) (volume.restrict (Icc 0 1)) := by
  have h := hγ.continuousOn
  rw [uIcc_of_le zero_le_one] at h
  exact aestronglyMeasurable_supportMin_of_continuousOn hcg hcpt hne h measurableSet_Icc

private theorem intervalIntegrable_aux (hlb : LocallyBounded D) {Φ : Set E → E → ℝ}
    (hΦ : ∀ x u M, (∀ v ∈ D x, ‖v‖ ≤ M) → |Φ (D x) u| ≤ M * ‖u‖)
    {γ : ℝ → E} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hmeas : AEStronglyMeasurable (fun t ↦ Φ (D (γ t)) (deriv γ t)) (volume.restrict (uIcc a b))) :
    IntervalIntegrable (fun t ↦ Φ (D (γ t)) (deriv γ t)) volume a b := by
  obtain ⟨M, hM⟩ := hlb.exists_norm_le_of_isCompact (isCompact_uIcc.image_of_continuousOn hγ.continuousOn)
  refine (hγ.intervalIntegrable_deriv_of_finiteDimensional.norm.const_mul M).mono_fun'
    (hmeas.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)) ?_
  refine (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
  exact hΦ _ _ M (hM _ (mem_image_of_mem γ (uIoc_subset_uIcc ht)))

/-- Under local boundedness, the circulation integrand `t ↦ max_{v ∈ D(γ t)} ⟪γ'(t), v⟫` is interval integrable
along every curve absolutely continuous on `uIcc a b` (Lemma 1 (th:integrability) and the footnote to
Definition 1 of arXiv:1909.10300v4). -/
theorem intervalIntegrable_supportMax (hlb : LocallyBounded D) (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) {γ : ℝ → E} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (fun t ↦ supportMax (D (γ t)) (deriv γ t)) volume a b :=
  intervalIntegrable_aux hlb (fun x u _ hM ↦ abs_supportMax_le (hcpt x) (hne x) hM u) hγ
    (aestronglyMeasurable_supportMax_of_continuousOn hcg hcpt hne hγ.continuousOn measurableSet_uIcc)

/-- The `min` form of `intervalIntegrable_supportMax`. -/
theorem intervalIntegrable_supportMin (hlb : LocallyBounded D) (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) {γ : ℝ → E} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (fun t ↦ supportMin (D (γ t)) (deriv γ t)) volume a b :=
  intervalIntegrable_aux hlb (fun x u _ hM ↦ abs_supportMin_le (hcpt x) (hne x) hM u) hγ
    (aestronglyMeasurable_supportMin_of_continuousOn hcg hcpt hne hγ.continuousOn measurableSet_uIcc)

end Measurability

/-! ### Circulations along reparametrised, reversed and concatenated curves -/

section Reparam

variable (D : E → Set E)

/-- Affine reparametrisation `t ↦ γ (c t + d)`, `c > 0`, of a circulation integral, for any positively
homogeneous `S` (`supportMax` or `supportMin`). -/
theorem integral_comp_mul_add_of_homogeneous (S : Set E → E → ℝ)
    (hS : ∀ K u (c : ℝ), 0 ≤ c → S K (c • u) = c * S K u) (γ : ℝ → E) {c : ℝ} (hc : 0 < c)
    (d a b : ℝ) :
    ∫ t in a..b, S (D (γ (c * t + d))) (deriv (fun s ↦ γ (c * s + d)) t) =
      ∫ t in c * a + d..c * b + d, S (D (γ t)) (deriv γ t) := by
  have hS' : ∀ K u, S K (c • u) = c * S K u := fun K u ↦ hS K u c hc.le
  simp_rw [deriv_comp_mul_add, hS']
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_mul_add (a := a) (b := b)
    (fun t ↦ S (D (γ t)) (deriv γ t)) hc.ne' d
  rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Reversal: the max circulation along `t ↦ γ (1 - t)` is minus the min circulation along `γ`
(the computation of Remark 1 (rem:min) of arXiv:1909.10300v4). -/
theorem integral_supportMax_curveReverse (γ : ℝ → E) :
    ∫ t in (0 : ℝ)..1, supportMax (D (curveReverse γ t)) (deriv (curveReverse γ) t) =
      -∫ t in (0 : ℝ)..1, supportMin (D (γ t)) (deriv γ t) := by
  simp_rw [deriv_curveReverse, supportMax_neg]
  rw [intervalIntegral.integral_neg]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t ↦ supportMin (D (γ t)) (deriv γ t)) 1
  simp only [sub_zero, sub_self] at h
  simpa [curveReverse] using h

variable {D}

/-- Concatenation: the max circulation along `curveConcat γ₁ γ₂` is the sum of the max circulations along `γ₁`
and `γ₂` (Remark 3(a) of arXiv:1909.10300v4). -/
theorem integral_supportMax_curveConcat (hlb : LocallyBounded D) (hcg : HasClosedGraph D)
    (hcpt : ∀ x, IsCompact (D x)) (hne : ∀ x, (D x).Nonempty) [FiniteDimensional ℝ E]
    {γ₁ γ₂ : ℝ → E} (h₁ : AbsolutelyContinuousOnInterval γ₁ 0 1)
    (h₂ : AbsolutelyContinuousOnInterval γ₂ 0 1) (h : γ₁ 1 = γ₂ 0) :
    ∫ t in (0 : ℝ)..1, supportMax (D (curveConcat γ₁ γ₂ t)) (deriv (curveConcat γ₁ γ₂) t) =
      (∫ t in (0 : ℝ)..1, supportMax (D (γ₁ t)) (deriv γ₁ t)) +
        ∫ t in (0 : ℝ)..1, supportMax (D (γ₂ t)) (deriv γ₂ t) := by
  have hint := intervalIntegrable_supportMax hlb hcg hcpt hne (h₁.curveConcat h₂ h)
  have hmid : (1 / 2 : ℝ) ∈ uIcc 0 1 := by rw [uIcc_of_le zero_le_one]; norm_num
  have hS : ∀ K (u : E) (c : ℝ), 0 ≤ c → supportMax K (c • u) = c * supportMax K u :=
    fun K u _ hc ↦ supportMax_smul_of_nonneg K u hc
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid))
    (hint.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc))]
  congr 1
  · have e : ∫ t in (0 : ℝ)..1 / 2, supportMax (D (curveConcat γ₁ γ₂ t)) (deriv (curveConcat γ₁ γ₂) t) =
        ∫ t in (0 : ℝ)..1 / 2, supportMax (D (γ₁ (2 * t + 0))) (deriv (fun s ↦ γ₁ (2 * s + 0)) t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with t hne' ht
      rw [uIoc_of_le (by norm_num)] at ht
      rw [curveConcat_of_le γ₁ γ₂ ht.2, deriv_curveConcat_of_lt γ₁ γ₂ (lt_of_le_of_ne ht.2 hne')]
    rw [e, integral_comp_mul_add_of_homogeneous D supportMax hS γ₁ two_pos 0 0 (1 / 2)]
    norm_num
  · have e : ∫ t in (1 / 2 : ℝ)..1, supportMax (D (curveConcat γ₁ γ₂ t)) (deriv (curveConcat γ₁ γ₂) t) =
        ∫ t in (1 / 2 : ℝ)..1, supportMax (D (γ₂ (2 * t + -1))) (deriv (fun s ↦ γ₂ (2 * s + -1)) t) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      rw [curveConcat_of_gt γ₁ γ₂ ht.1, deriv_curveConcat_of_gt γ₁ γ₂ ht.1]
    rw [e, integral_comp_mul_add_of_homogeneous D supportMax hS γ₂ two_pos (-1) (1 / 2) 1]
    norm_num

end Reparam

/-! ### Conservative fields: Remark 1 and path independence (Remark 3(a)) -/

section Conservative

variable [FiniteDimensional ℝ E] {D : E → Set E} {f : E → ℝ}

/-- **Remark 3(a)** of arXiv:1909.10300v4: for a conservative field (Definition 1) and two absolutely continuous
paths `γ₁`, `γ₂` with the same endpoints, the max circulation along `γ₁` equals the min circulation along `γ₂`.
Proof of the paper: the concatenation of `γ₁` and the reversed `γ₂` is a loop. -/
theorem IsConservativeField.integral_supportMax_eq_integral_supportMin (hD : IsConservativeField D)
    {γ₁ γ₂ : ℝ → E} (h₁ : AbsolutelyContinuousOnInterval γ₁ 0 1)
    (h₂ : AbsolutelyContinuousOnInterval γ₂ 0 1) (h0 : γ₁ 0 = γ₂ 0) (h1 : γ₁ 1 = γ₂ 1) :
    ∫ t in (0 : ℝ)..1, supportMax (D (γ₁ t)) (deriv γ₁ t) =
      ∫ t in (0 : ℝ)..1, supportMin (D (γ₂ t)) (deriv γ₂ t) := by
  have hj : γ₁ 1 = curveReverse γ₂ 0 := by simp [h1]
  have hloop := hD.circulation _ (h₁.curveConcat h₂.curveReverse hj) (by simp [h0])
  rw [integral_supportMax_curveConcat hD.locallyBounded hD.hasClosedGraph hD.isCompact hD.nonempty h₁
    h₂.curveReverse hj, integral_supportMax_curveReverse] at hloop
  linarith

/-- Max and min circulations agree along every absolutely continuous path (Remark 3(a)). -/
theorem IsConservativeField.integral_supportMax_eq_integral_supportMin_self (hD : IsConservativeField D)
    {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∫ t in (0 : ℝ)..1, supportMax (D (γ t)) (deriv γ t) =
      ∫ t in (0 : ℝ)..1, supportMin (D (γ t)) (deriv γ t) :=
  hD.integral_supportMax_eq_integral_supportMin hγ hγ rfl rfl

/-- **Path independence** (Remark 3(a) of arXiv:1909.10300v4): the max circulation only depends on the
endpoints. -/
theorem IsConservativeField.integral_supportMax_eq (hD : IsConservativeField D) {γ₁ γ₂ : ℝ → E}
    (h₁ : AbsolutelyContinuousOnInterval γ₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval γ₂ 0 1)
    (h0 : γ₁ 0 = γ₂ 0) (h1 : γ₁ 1 = γ₂ 1) :
    ∫ t in (0 : ℝ)..1, supportMax (D (γ₁ t)) (deriv γ₁ t) =
      ∫ t in (0 : ℝ)..1, supportMax (D (γ₂ t)) (deriv γ₂ t) :=
  (hD.integral_supportMax_eq_integral_supportMin h₁ h₂ h0 h1).trans
    (hD.integral_supportMax_eq_integral_supportMin_self h₂).symm

omit [FiniteDimensional ℝ E] in
/-- **Remark 1** (rem:min) of arXiv:1909.10300v4: for a conservative field, the min circulation along every
absolutely continuous loop vanishes. Proof of the paper: the reversed loop. -/
theorem IsConservativeField.integral_supportMin_eq_zero (hD : IsConservativeField D) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (hloop : γ 0 = γ 1) :
    ∫ t in (0 : ℝ)..1, supportMin (D (γ t)) (deriv γ t) = 0 := by
  have h := hD.circulation _ hγ.curveReverse (by simp [hloop])
  rw [integral_supportMax_curveReverse] at h
  linarith

/-! ### Potentials -/

/-- For a potential, `f (γ 1) - f (γ 0)` is the max circulation along any absolutely continuous `γ`, not only
along paths starting at `0` (Remark 3(a) of arXiv:1909.10300v4). -/
theorem IsPotential.sub_eq_integral_supportMax (hf : IsPotential D f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, supportMax (D (γ t)) (deriv γ t) := by
  have hD := hf.isConservativeField
  let σ : ℝ → E := fun t ↦ (0 : E) + t • (γ 0 - 0)
  have hσ : AbsolutelyContinuousOnInterval σ 0 1 := absolutelyContinuousOnInterval_segment 0 (γ 0) 0 1
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ1 : σ 1 = γ 0 := by simp [σ]
  have e1 := hf.eq_integral _ (hσ.curveConcat hγ hσ1) (by simp [hσ0])
  rw [curveConcat_one, integral_supportMax_curveConcat hD.locallyBounded hD.hasClosedGraph hD.isCompact
    hD.nonempty hσ hγ hσ1] at e1
  have e2 := hf.eq_integral σ hσ hσ0
  rw [hσ1] at e2
  linarith

/-- The min form (pot2) of `IsPotential.sub_eq_integral_supportMax`. -/
theorem IsPotential.sub_eq_integral_supportMin (hf : IsPotential D f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, supportMin (D (γ t)) (deriv γ t) := by
  rw [hf.sub_eq_integral_supportMax hγ,
    hf.isConservativeField.integral_supportMax_eq_integral_supportMin_self hγ]

omit [FiniteDimensional ℝ E] in
/-- Restriction to `[0, s]`: from the identity on `[0, 1]` for all curves to the identity on `[0, s]`. -/
private theorem sub_eq_integral_of_mem_Icc (S : Set E → E → ℝ)
    (hS : ∀ K u (c : ℝ), 0 ≤ c → S K (c • u) = c * S K u)
    (hrel : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 →
      f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, S (D (γ t)) (deriv γ t))
    {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f (γ s) - f (γ 0) = ∫ t in (0 : ℝ)..s, S (D (γ t)) (deriv γ t) := by
  rcases hs.1.eq_or_lt with rfl | hpos
  · simp
  have hγs : AbsolutelyContinuousOnInterval γ (s * 0 + 0) (s * 1 + 0) := by
    simpa using hγ.mono (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact hs))
  have h := hrel _ hγs.comp_mul_add
  rw [integral_comp_mul_add_of_homogeneous D S hS γ hpos 0 0 1] at h
  simpa using h

/-- **Lemma 2** (lem:chainRuleAC) of arXiv:1909.10300v4, direct implication: the potential of a conservative
field satisfies the chain rule along every absolutely continuous curve. Proof of the paper: `f (γ s) - f (γ 0)`
is both the max and the min circulation on `[0, s]`; differentiate (Lebesgue differentiation theorem). -/
theorem IsPotential.chainRuleAlong (hf : IsPotential D f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) : ChainRuleAlong D f γ := by
  have hD := hf.isConservativeField
  have hmax := intervalIntegrable_supportMax hD.locallyBounded hD.hasClosedGraph hD.isCompact hD.nonempty hγ
  have hmin := intervalIntegrable_supportMin hD.locallyBounded hD.hasClosedGraph hD.isCompact hD.nonempty hγ
  have eqmax : ∀ s ∈ Icc (0 : ℝ) 1,
      f (γ s) = f (γ 0) + ∫ t in (0 : ℝ)..s, supportMax (D (γ t)) (deriv γ t) := fun s hs ↦ by
    have := sub_eq_integral_of_mem_Icc supportMax (fun K u _ hc ↦ supportMax_smul_of_nonneg K u hc)
      (fun _ hγ' ↦ hf.sub_eq_integral_supportMax hγ') hγ hs
    linarith
  have eqmin : ∀ s ∈ Icc (0 : ℝ) 1,
      f (γ s) = f (γ 0) + ∫ t in (0 : ℝ)..s, supportMin (D (γ t)) (deriv γ t) := fun s hs ↦ by
    have := sub_eq_integral_of_mem_Icc supportMin (fun K u _ hc ↦ supportMin_smul_of_nonneg K u hc)
      (fun _ hγ' ↦ hf.sub_eq_integral_supportMin hγ') hγ hs
    linarith
  filter_upwards [hmax.ae_hasDerivAt_integral, hmin.ae_hasDerivAt_integral, Measure.ae_ne volume 0,
    Measure.ae_ne volume 1] with s h1 h2 hs0 hs1 hs
  have hsI : s ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 s :=
    Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (lt_of_le_of_ne hs.2 hs1)
  have d1 : HasDerivAt (f ∘ γ) (supportMax (D (γ s)) (deriv γ s)) s :=
    ((h1 hsI 0 left_mem_uIcc).const_add (f (γ 0))).congr_of_eventuallyEq
      (by filter_upwards [hnhds] with x hx using eqmax x hx)
  have d2 : HasDerivAt (f ∘ γ) (supportMin (D (γ s)) (deriv γ s)) s :=
    ((h2 hsI 0 left_mem_uIcc).const_add (f (γ 0))).congr_of_eventuallyEq
      (by filter_upwards [hnhds] with x hx using eqmin x hx)
  have heq := d1.unique d2
  refine ⟨d1.differentiableAt, fun v hv ↦ ?_⟩
  rw [d1.deriv, real_inner_comm]
  exact le_antisymm (heq ▸ supportMin_le (hD.isCompact _) hv _) (le_supportMax (hD.isCompact _) hv _)

/-- The potential along a segment: `f y - f x = ∫₀¹ max_{v ∈ D(x + t(y - x))} ⟪y - x, v⟫ dt`. -/
theorem IsPotential.sub_eq_integral_segment (hf : IsPotential D f) (x y : E) :
    f y - f x = ∫ t in (0 : ℝ)..1, supportMax (D (x + t • (y - x))) (y - x) := by
  have h := hf.sub_eq_integral_supportMax (absolutelyContinuousOnInterval_segment x y 0 1)
  simp only [deriv_segment, one_smul, zero_smul, add_zero, add_sub_cancel] at h
  exact h

/-- **Remark 3(d)** of arXiv:1909.10300v4: a potential is Lipschitz with constant `M` on any set `S` such that
`‖v‖ ≤ M` for `v ∈ D z`, `z ∈ conv S` (the paper uses the closed convex hull). -/
theorem IsPotential.lipschitzOnWith (hf : IsPotential D f) {S : Set E} {M : ℝ≥0}
    (hM : ∀ z ∈ convexHull ℝ S, ∀ v ∈ D z, ‖v‖ ≤ M) : LipschitzOnWith M f S := by
  have hD := hf.isConservativeField
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, hf.sub_eq_integral_segment y x, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M * ‖x - y‖)
    (f := fun t ↦ supportMax (D (y + t • (x - y))) (x - y)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have hz : y + t • (x - y) ∈ convexHull ℝ S :=
        segment_subset_convexHull hy hx (by rw [segment_eq_image']; exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)
      rw [Real.norm_eq_abs]
      exact abs_supportMax_le (hD.isCompact _) (hD.nonempty _) (hM _ hz) _
  simpa using h

/-- **Remark 3(d)**: a potential is Lipschitz on every bounded set. -/
theorem IsPotential.exists_lipschitzOnWith (hf : IsPotential D f) {S : Set E}
    (hS : Bornology.IsBounded S) : ∃ M : ℝ≥0, LipschitzOnWith M f S := by
  obtain ⟨M, hM⟩ := hf.isConservativeField.locallyBounded.exists_norm_le_of_isCompact
    (isBounded_convexHull.2 hS).isCompact_closure
  exact ⟨M.toNNReal, hf.lipschitzOnWith fun z hz v hv ↦
    (hM z (subset_closure hz) v hv).trans (Real.le_coe_toNNReal M)⟩

/-- **Remark 3(d)**: a potential is locally Lipschitz. -/
theorem IsPotential.locallyLipschitz (hf : IsPotential D f) : LocallyLipschitz f := fun x ↦
  let ⟨M, hM⟩ := hf.exists_lipschitzOnWith (Metric.isBounded_ball (x := x) (r := 1))
  ⟨M, Metric.ball x 1, Metric.ball_mem_nhds x one_pos, hM⟩

/-- A potential (Definition 2) is a conservative field for `f` in the primary (chain rule) sense. -/
theorem IsPotential.isConservativeFieldFor (hf : IsPotential D f) : IsConservativeFieldFor D f where
  locallyBounded := hf.isConservativeField.locallyBounded
  hasClosedGraph := hf.isConservativeField.hasClosedGraph
  nonempty := hf.isConservativeField.nonempty
  isCompact := hf.isConservativeField.isCompact
  locallyLipschitz := hf.locallyLipschitz
  chainRule _ hγ := hf.chainRuleAlong hγ

/-! ### From the chain rule to the integral forms -/

omit [FiniteDimensional ℝ E] in
/-- Integration of the chain rule: any `φ` equal a.e. on `[0, 1]` to `(f ∘ γ)'` wherever the chain rule holds
integrates to `f (γ 1) - f (γ 0)`. -/
private theorem IsConservativeFieldFor.sub_eq_integral_of_ae (hf : IsConservativeFieldFor D f)
    {γ : ℝ → E} (hγ : AbsolutelyContinuousOnInterval γ 0 1) {φ : ℝ → ℝ}
    (hφ : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 →
      (∀ v ∈ D (γ t), deriv (f ∘ γ) t = ⟪v, deriv γ t⟫) → φ t = deriv (f ∘ γ) t) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, φ t := by
  have hfγ : AbsolutelyContinuousOnInterval (f ∘ γ) 0 1 :=
    hf.locallyLipschitz.locallyLipschitzOn.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hγ
  rw [show f (γ 1) - f (γ 0) = (f ∘ γ) 1 - (f ∘ γ) 0 from rfl, ← hfγ.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.chainRule γ hγ, hφ] with t h1 h2 ht
  rw [uIoc_of_le zero_le_one] at ht
  exact (h2 ⟨ht.1.le, ht.2⟩ (h1 ⟨ht.1.le, ht.2⟩).2).symm

omit [FiniteDimensional ℝ E] in
/-- For a conservative field for `f`, `f (γ 1) - f (γ 0)` is the max circulation along `γ`. -/
theorem IsConservativeFieldFor.sub_eq_integral_supportMax (hf : IsConservativeFieldFor D f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, supportMax (D (γ t)) (deriv γ t) :=
  hf.sub_eq_integral_of_ae hγ (.of_forall fun _ _ h ↦
    supportMax_eq_of_forall (hf.nonempty _) fun v hv ↦ (real_inner_comm v _).trans (h v hv).symm)

omit [FiniteDimensional ℝ E] in
/-- For a conservative field for `f`, `f (γ 1) - f (γ 0)` is the min circulation along `γ`. -/
theorem IsConservativeFieldFor.sub_eq_integral_supportMin (hf : IsConservativeFieldFor D f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, supportMin (D (γ t)) (deriv γ t) :=
  hf.sub_eq_integral_of_ae hγ (.of_forall fun _ _ h ↦
    supportMin_eq_of_forall (hf.nonempty _) fun v hv ↦ (real_inner_comm v _).trans (h v hv).symm)

omit [FiniteDimensional ℝ E] in
/-- **Remark 2** (rem:aumannIntegral) of arXiv:1909.10300v4, usable form: for a conservative field for `f` and
any selection `v t ∈ D (γ t)` (for almost all `t ∈ [0, 1]`; no measurability needed),
`f (γ 1) - f (γ 0) = ∫₀¹ ⟪γ'(t), v t⟫ dt`. -/
theorem IsConservativeFieldFor.sub_eq_integral_inner (hf : IsConservativeFieldFor D f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (v : ℝ → E)
    (hv : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → v t ∈ D (γ t)) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, ⟪deriv γ t, v t⟫ :=
  hf.sub_eq_integral_of_ae hγ (by
    filter_upwards [hv] with t hvt ht h
    exact (real_inner_comm _ _).trans (h _ (hvt ht)).symm)

omit [FiniteDimensional ℝ E] in
/-- A conservative field for `f` (primary definition) is a conservative field (Definition 1) with potential `f`
(Definition 2). -/
theorem IsConservativeFieldFor.isPotential (hf : IsConservativeFieldFor D f) : IsPotential D f where
  isConservativeField :=
    { locallyBounded := hf.locallyBounded
      hasClosedGraph := hf.hasClosedGraph
      nonempty := hf.nonempty
      isCompact := hf.isCompact
      circulation := fun γ hγ hloop ↦ by rw [← hf.sub_eq_integral_supportMax hγ, hloop, sub_self] }
  eq_integral γ hγ h0 := by
    have := hf.sub_eq_integral_supportMax hγ
    rw [h0] at this
    linarith

/-- **Equivalence of the definitions** (arXiv:1909.10300v4, Lemma 2 (lem:chainRuleAC) together with
Definitions 1–2): `D` is a conservative field for `f` in the chain rule sense iff `f` is a potential of the
conservative field `D`. -/
theorem isConservativeFieldFor_iff_isPotential : IsConservativeFieldFor D f ↔ IsPotential D f :=
  ⟨IsConservativeFieldFor.isPotential, IsPotential.isConservativeFieldFor⟩

/-- **Lemma 2** (lem:chainRuleAC) of arXiv:1909.10300v4, in the paper's form: for `D` locally bounded with closed
graph and nonempty compact values and `f` locally Lipschitz, `D` is a conservative field for `f`
(Definition 2) iff the chain rule holds along every absolutely continuous curve. -/
theorem isPotential_iff_forall_chainRuleAlong (hlb : LocallyBounded D) (hcg : HasClosedGraph D)
    (hne : ∀ x, (D x).Nonempty) (hcpt : ∀ x, IsCompact (D x)) (hf : LocallyLipschitz f) :
    IsPotential D f ↔ ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ 0 1 → ChainRuleAlong D f γ :=
  ⟨fun h _ hγ ↦ h.chainRuleAlong hγ, fun h ↦ IsConservativeFieldFor.isPotential ⟨hlb, hcg, hne, hcpt, hf, h⟩⟩

/-- The (pot3)/Aumann form of Remark 2 for a potential. -/
theorem IsPotential.sub_eq_integral_inner (hf : IsPotential D f) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (v : ℝ → E)
    (hv : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → v t ∈ D (γ t)) :
    f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, ⟪deriv γ t, v t⟫ :=
  hf.isConservativeFieldFor.sub_eq_integral_inner hγ v hv

/-! ### Existence and uniqueness of the potential -/

/-- A conservative field (Definition 1) admits the potential `x ↦ ∫₀¹ max_{v ∈ D(t x)} ⟪x, v⟫ dt`
(Definition 2 of arXiv:1909.10300v4, with `f 0 = 0`). -/
theorem IsConservativeField.isPotential_integral_segment (hD : IsConservativeField D) :
    IsPotential D (fun x ↦ ∫ t in (0 : ℝ)..1, supportMax (D (t • x)) x) := by
  refine ⟨hD, fun γ hγ h0 ↦ ?_⟩
  have hσ := absolutelyContinuousOnInterval_segment (0 : E) (γ 1) 0 1
  have key := hD.integral_supportMax_eq hσ hγ (by simp [h0]) (by simp)
  simp only [deriv_segment] at key
  simp only [zero_add, sub_zero] at key
  simp only [smul_zero, supportMax_zero (hD.nonempty 0), intervalIntegral.integral_zero, zero_add]
  exact key

/-- `D` is a conservative field (Definition 1) iff it is a conservative field for some `f` (primary
definition). -/
theorem isConservativeField_iff_exists_isConservativeFieldFor :
    IsConservativeField D ↔ ∃ f, IsConservativeFieldFor D f :=
  ⟨fun hD ↦ ⟨_, hD.isPotential_integral_segment.isConservativeFieldFor⟩,
    fun ⟨_, hf⟩ ↦ hf.isPotential.isConservativeField⟩

/-- **Remark 1** (rem:min) of arXiv:1909.10300v4: for a conservative field, along every absolutely continuous
curve (in particular every loop), `max_{v ∈ D(γ t)} ⟪γ'(t), v⟫ = min_{v ∈ D(γ t)} ⟪γ'(t), v⟫` for almost all
`t ∈ [0, 1]`. -/
theorem IsConservativeField.ae_supportMax_eq_supportMin (hD : IsConservativeField D) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → supportMax (D (γ t)) (deriv γ t) = supportMin (D (γ t)) (deriv γ t) := by
  obtain ⟨f, hf⟩ := isConservativeField_iff_exists_isConservativeFieldFor.1 hD
  filter_upwards [hf.chainRule γ hγ] with t ht h
  have hall : ∀ v ∈ D (γ t), ⟪deriv γ t, v⟫ = deriv (f ∘ γ) t :=
    fun v hv ↦ (real_inner_comm v _).trans ((ht h).2 v hv).symm
  rw [supportMax_eq_of_forall (hD.nonempty _) hall, supportMin_eq_of_forall (hD.nonempty _) hall]

/-- **Remark 2** (rem:aumannIntegral), Definition 1 form: for a conservative field, the integral of
`⟪γ'(t), v t⟫` along any absolutely continuous loop and any selection `v t ∈ D (γ t)` vanishes. -/
theorem IsConservativeField.integral_inner_eq_zero (hD : IsConservativeField D) {γ : ℝ → E}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (hloop : γ 0 = γ 1) (v : ℝ → E)
    (hv : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → v t ∈ D (γ t)) :
    ∫ t in (0 : ℝ)..1, ⟪deriv γ t, v t⟫ = 0 := by
  obtain ⟨f, hf⟩ := isConservativeField_iff_exists_isConservativeFieldFor.1 hD
  rw [← hf.sub_eq_integral_inner hγ v hv, hloop, sub_self]

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness of the potential up to a constant** (Definition 2 of arXiv:1909.10300v4). -/
theorem IsConservativeFieldFor.exists_eq_add_const (hf : IsConservativeFieldFor D f) {g : E → ℝ}
    (hg : IsConservativeFieldFor D g) : ∃ c, ∀ x, f x = g x + c := by
  refine ⟨f 0 - g 0, fun x ↦ ?_⟩
  have h1 := hf.sub_eq_integral_supportMax (absolutelyContinuousOnInterval_segment (0 : E) x 0 1)
  have h2 := hg.sub_eq_integral_supportMax (absolutelyContinuousOnInterval_segment (0 : E) x 0 1)
  simp only [zero_add, sub_zero, one_smul, zero_smul] at h1 h2
  linarith

/-- Uniqueness of the potential up to a constant, Definition 2 form. -/
theorem IsPotential.exists_eq_add_const (hf : IsPotential D f) {g : E → ℝ} (hg : IsPotential D g) :
    ∃ c, ∀ x, f x = g x + c :=
  hf.isConservativeFieldFor.exists_eq_add_const hg.isConservativeFieldFor

/-! ### Remark 3(e), Definition 1 form -/

/-- **Remark 3(e)** of arXiv:1909.10300v4, Definition 1 form: if `D₁ ⊆ D₂` pointwise, `D₁` has closed graph and
nonempty values and `D₂` is a conservative field, then `D₁` is a conservative field (compactness of the values
and local boundedness of `D₁` are inherited from `D₂`). -/
theorem IsConservativeField.mono {D₁ D₂ : E → Set E} (hD₂ : IsConservativeField D₂)
    (hsub : ∀ x, D₁ x ⊆ D₂ x) (hG : HasClosedGraph D₁) (hne : ∀ x, (D₁ x).Nonempty) :
    IsConservativeField D₁ := by
  obtain ⟨f, hf⟩ := isConservativeField_iff_exists_isConservativeFieldFor.1 hD₂
  exact isConservativeField_iff_exists_isConservativeFieldFor.2 ⟨f, hf.mono hsub hG hne⟩

/-- **Remark 3(e)** of arXiv:1909.10300v4, Definition 1 form: if `D` is a conservative field, so is
`x ↦ conv (D x)`. -/
theorem IsConservativeField.convexHull (hD : IsConservativeField D) :
    IsConservativeField fun x ↦ convexHull ℝ (D x) := by
  obtain ⟨f, hf⟩ := isConservativeField_iff_exists_isConservativeFieldFor.1 hD
  exact isConservativeField_iff_exists_isConservativeFieldFor.2 ⟨f, hf.convexHull⟩

end Conservative

end SVaiterLib.Conservative
