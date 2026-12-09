import SVaiterLib.Conservative.Tame.KL

/-!
# Bounded subgradient curves of definable conservative fields have finite length

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §4.4, Theorem 8 (th:finiteLength).

## Main results

* `SVaiterLib.Conservative.finiteLength`: **Theorem 8.** Let `D` be a conservative field for a potential `f`,
  `D` and `f` definable, and `x : [0, ∞) → ℝ^p` absolutely continuous on every `[0, T]` with
  `ẋ t ∈ - conv D (x t)` for almost every `t ≥ 0`. If `x` is bounded, then `∫₀^∞ ‖ẋ‖ < ∞` and `x t`
  converges as `t → ∞`.

## Auxiliary results

* `mem_closure_convexHull_iff`: support-function description of the closed convex hull of a compact set.
* `IsConservativeFieldFor.closureConvexHull`, `IsDefinableSetValued.closureConvexHull`: `x ↦ cl conv D x` is a
  definable conservative field for `f` when `D` is. (The paper's proof says "assume without loss of generality
  that `D` has convex values"; this is that reduction. We use the closed convex hull since Mathlib has no
  "convex hull of a compact set is compact"; the closed hull contains `conv D x`.)
* `absolutelyContinuousOnInterval_comp_mul_left`, `chainRuleAlong_Icc`: the chain rule on `[0, T]`.
* `IsConservativeFieldFor.sub_const`: a conservative field for `f` is one for `f - c`.
* `norm_sub_le_integral_norm_deriv`, `exists_tendsto_of_integrableOn_norm_deriv`,
  `integrableOn_Ioi_of_tail_bound`: displacement is at most length; finite length implies convergence.

## Proof

As in the paper: along `x`, `(f ∘ x)' = -‖ẋ‖²` a.e. (chain rule for `cl conv D` with `v = -ẋ`), so `f ∘ x`
decreases to a limit `c`. If `f (x t₀) = c` then `ẋ = 0` a.e. after `t₀`. Otherwise the KL inequality
(`exists_KL_of_norm_le`, applied to `f - c`, `cl conv D` and the bound `R` of `x`) gives
`‖ẋ‖ ≤ -(φ (f ∘ x - c))'` a.e. on a tail, hence a bound on the length of that tail.

## Statement observation

The paper states Theorem 8 for a "definable conservative field" `D`, without a potential. Its proof takes a
potential `f` of `D` and applies the KL inequality (Theorem 7) to `f`, which needs `f` definable. By the paper's
own Remark (Definability), after Theorem 5, a definable `D` need not have a definable potential. The heading of
§4.4 ("definable conservative fields (with definable potential function)") states the assumption; we make it
explicit in the statement, as in Theorems 6 and 7.

The paper's proof also replaces `D` by its convex hull ("without loss of generality") and uses a uniformised KL
inequality on a neighbourhood of the limit set. We use `cl conv D` (`IsConservativeFieldFor.closureConvexHull`)
and the bounded form of KL (`exists_KL_of_norm_le`) on the ball containing `x`, which needs no uniformisation.
-/

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

/-! ### Closed convex hulls -/

section ClosedConvexHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closed convex hull of a nonempty compact set `K`: `w` belongs to it iff for every `u` some `v ∈ K`
has `⟪u, w⟫ ≤ ⟪u, v⟫`. -/
lemma mem_closure_convexHull_iff {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {w : E} :
    w ∈ closure (convexHull ℝ K) ↔ ∀ u, ∃ v ∈ K, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  constructor
  · intro hw u
    obtain ⟨v, hvK, hvmax⟩ := hK.exists_isMaxOn hne
      (f := fun z ↦ ⟪u, z⟫) (by fun_prop : Continuous fun z : E ↦ ⟪u, z⟫).continuousOn
    refine ⟨v, hvK, ?_⟩
    have hconv : Convex ℝ {z : E | ⟪u, z⟫ ≤ ⟪u, v⟫} := by
      intro a ha b hb s t hs ht hst
      simp only [mem_ofPred_eq, inner_add_right, inner_smul_right] at ha hb ⊢
      calc s * ⟪u, a⟫ + t * ⟪u, b⟫ ≤ s * ⟪u, v⟫ + t * ⟪u, v⟫ :=
            add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
        _ = ⟪u, v⟫ := by rw [← add_mul, hst, one_mul]
    have hcl : IsClosed {z : E | ⟪u, z⟫ ≤ ⟪u, v⟫} :=
      isClosed_le (by fun_prop) continuous_const
    exact closure_minimal (convexHull_min (fun z hz ↦ hvmax hz) hconv) hcl hw
  · intro h
    by_contra hw
    have hCne : (closure (convexHull ℝ K)).Nonempty :=
      (hne.mono (subset_convexHull ℝ K)).mono subset_closure
    obtain ⟨c, hcC, hc⟩ := exists_norm_eq_iInf_of_complete_convex hCne isClosed_closure.isComplete
      (convex_convexHull ℝ K).closure w
    have hineq := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ K).closure hcC).mp hc
    have hn : w - c ≠ 0 := fun h0 ↦ hw (by rw [sub_eq_zero.mp h0]; exact hcC)
    obtain ⟨v, hvK, hv⟩ := h (w - c)
    have h1 := hineq v (subset_closure (subset_convexHull ℝ K hvK))
    have h2 : ⟪w - c, w - c⟫ = ‖w - c‖ ^ 2 := real_inner_self_eq_norm_sq _
    have h3 := norm_pos_iff.mpr hn
    rw [inner_sub_right] at h1 h2
    nlinarith

variable {D : E → Set E} {f : E → ℝ}

/-- If `D` is a conservative field for `f`, so is `x ↦ cl conv D x`. -/
theorem IsConservativeFieldFor.closureConvexHull (hc : IsConservativeFieldFor D f) :
    IsConservativeFieldFor (fun x ↦ closure (convexHull ℝ (D x))) f where
  locallyBounded x := by
    obtain ⟨U, hU, hb⟩ := hc.locallyBounded x
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    refine ⟨U, hU, (Metric.isBounded_closedBall (x := (0 : E)) (r := r)).subset ?_⟩
    refine iUnion₂_subset fun y hy ↦ closure_minimal (convexHull_min (fun v hv ↦ hr ?_)
      (convex_closedBall 0 r)) Metric.isClosed_closedBall
    exact mem_iUnion₂.mpr ⟨y, hy, hv⟩
  hasClosedGraph := by
    refine IsSeqClosed.isClosed fun q l hq hl ↦ ?_
    simp only [mem_ofPred_eq] at hq ⊢
    rw [mem_closure_convexHull_iff (hc.isCompact _) (hc.nonempty _)]
    intro u
    have hk : ∀ n, ∃ v ∈ D (q n).1, ⟪u, (q n).2⟫ ≤ ⟪u, v⟫ := fun n ↦
      (mem_closure_convexHull_iff (hc.isCompact _) (hc.nonempty _)).mp (hq n) u
    choose v hvD hvle using hk
    obtain ⟨U, hU, hb⟩ := hc.locallyBounded l.1
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((continuous_fst.tendsto l).comp hl |>.eventually hU)
    obtain ⟨v₀, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : E) r).tendsto_subseq
      (x := fun n ↦ v (n + N)) fun n ↦
        hr (mem_iUnion₂.mpr ⟨_, hN (n + N) (Nat.le_add_left N n), hvD _⟩)
    have hsub : Tendsto (fun n ↦ ψ n + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    have hqs : Tendsto (fun n ↦ q (ψ n + N)) atTop (𝓝 l) := hl.comp hsub
    have hmem : v₀ ∈ D l.1 := by
      have := hc.hasClosedGraph.mem_of_tendsto (Tendsto.prodMk_nhds
        ((continuous_fst.tendsto l).comp hqs) hlim) (Eventually.of_forall fun n ↦ hvD (ψ n + N))
      simpa using this
    refine ⟨v₀, hmem, le_of_tendsto_of_tendsto' (b := atTop) (f := fun n ↦ ⟪u, (q (ψ n + N)).2⟫)
      (g := fun n ↦ ⟪u, v (ψ n + N)⟫) ?_ ?_ fun n ↦ hvle (ψ n + N)⟩
    · exact ((by fun_prop : Continuous fun z : E × E ↦ ⟪u, z.2⟫).tendsto l).comp hqs
    · exact ((by fun_prop : Continuous fun z : E ↦ ⟪u, z⟫).tendsto v₀).comp hlim
  nonempty x := ((hc.nonempty x).mono (subset_convexHull ℝ _)).mono subset_closure
  isCompact x := by
    obtain ⟨r, hr⟩ := (hc.isCompact x).isBounded.subset_closedBall 0
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_closedBall (x := (0 : E)) (r := r)).subset ?_)
    exact closure_minimal (convexHull_min hr (convex_closedBall 0 r)) Metric.isClosed_closedBall
  locallyLipschitz := hc.locallyLipschitz
  chainRule γ hγ := (hc.chainRule γ hγ).mono fun t ht hti ↦ by
    obtain ⟨hd, hall⟩ := ht hti
    refine ⟨hd, fun w hw ↦ ?_⟩
    have hconv : Convex ℝ {z : E | deriv (f ∘ γ) t = ⟪z, deriv γ t⟫} := by
      intro a ha b hb s u hs hu hsu
      simp only [mem_ofPred_eq, inner_add_left, inner_smul_left] at ha hb ⊢
      simp only [RCLike.conj_to_real]
      rw [← ha, ← hb]; linear_combination (deriv (f ∘ γ) t) * hsu.symm
    have hcl : IsClosed {z : E | deriv (f ∘ γ) t = ⟪z, deriv γ t⟫} :=
      isClosed_eq continuous_const (by fun_prop)
    exact closure_minimal (convexHull_min (fun v hv ↦ hall v hv) hconv) hcl hw

end ClosedConvexHull

/-! ### The chain rule on `[0, T]` -/

lemma mem_uIoc_mul_left_iff {T a b z : ℝ} (hT : 0 < T) :
    z ∈ uIoc (T * a) (T * b) ↔ z / T ∈ uIoc a b := by
  simp only [uIoc, mem_Ioc, lt_div_iff₀ hT, div_le_iff₀ hT, mul_comm T]
  rw [min_mul_of_nonneg _ _ hT.le, max_mul_of_nonneg _ _ hT.le]

/-- Absolute continuity on `[0, T]` transfers to the affine reparametrisation on `[0, 1]`. -/
lemma absolutelyContinuousOnInterval_comp_mul_left {X : Type*} [PseudoMetricSpace X] {g : ℝ → X}
    {T : ℝ} (hT : 0 < T) (hg : AbsolutelyContinuousOnInterval g 0 T) :
    AbsolutelyContinuousOnInterval (fun r ↦ g (T * r)) 0 1 := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ / T, div_pos hδ hT, fun E hE hsum ↦ ?_⟩
  have hmem : ∀ r ∈ uIcc (0 : ℝ) 1, T * r ∈ uIcc 0 T := fun r hr ↦ by
    rw [uIcc_of_le zero_le_one] at hr
    rw [uIcc_of_le hT.le]
    exact ⟨mul_nonneg hT.le hr.1, by nlinarith [hr.2]⟩
  refine h (E.1, fun i ↦ (T * (E.2 i).1, T * (E.2 i).2)) ⟨fun i hi ↦
    ⟨hmem _ (hE.1 i hi).1, hmem _ (hE.1 i hi).2⟩, fun i hi j hj hij ↦ ?_⟩ ?_
  · refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    exact Set.disjoint_left.mp (hE.2 hi hj hij) ((mem_uIoc_mul_left_iff hT).mp hzi)
      ((mem_uIoc_mul_left_iff hT).mp hzj)
  · simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hT, ← Finset.mul_sum]
    simp only [Real.dist_eq] at hsum
    calc T * ∑ i ∈ Finset.range E.1, |(E.2 i).1 - (E.2 i).2| < T * (δ / T) :=
          mul_lt_mul_of_pos_left hsum hT
      _ = δ := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : E → Set E} {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The chain rule of a conservative field along a curve absolutely continuous on `[0, T]`. -/
lemma chainRuleAlong_Icc (hc : IsConservativeFieldFor D f) {x : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hx : AbsolutelyContinuousOnInterval x 0 T) :
    ∀ᵐ t, t ∈ Icc 0 T → DifferentiableAt ℝ (f ∘ x) t ∧
      ∀ v ∈ D (x t), deriv (f ∘ x) t = ⟪v, deriv x t⟫ := by
  have h : ChainRuleAlong D f _ := hc.chainRule _ (absolutelyContinuousOnInterval_comp_mul_left hT hx)
  unfold ChainRuleAlong at h
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := (fun t ↦ T⁻¹ * t) ⁻¹' {r | ¬ (r ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (f ∘ fun r ↦ x (T * r)) r ∧ ∀ v ∈ D (x (T * r)),
        deriv (f ∘ fun r ↦ x (T * r)) r = ⟪v, deriv (fun r ↦ x (T * r)) r⟫)}) ?_ ?_
  · intro t ht
    simp only [mem_preimage, mem_ofPred_eq] at ht ⊢
    intro hr
    apply ht
    intro htI
    have hTt : T * (T⁻¹ * t) = t := by field_simp
    have hrI : T⁻¹ * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (inv_nonneg.mpr hT.le) htI.1, by rw [inv_mul_le_one₀ hT]; exact htI.2⟩
    obtain ⟨hd, hall⟩ := hr hrI
    rw [hTt] at hall
    have hcomp : (f ∘ x) = (f ∘ fun r ↦ x (T * r)) ∘ fun t ↦ T⁻¹ * t := by
      ext s; simp only [Function.comp_apply]; congr 2; field_simp
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [hcomp]
      exact hd.comp t (by fun_prop)
    · have h1 := hall v hv
      have e1 : deriv (f ∘ fun r ↦ x (T * r)) (T⁻¹ * t) = T * deriv (f ∘ x) t := by
        have := deriv_comp_mul_left T (f ∘ x) (T⁻¹ * t)
        rw [hTt] at this
        exact this
      have e2 : deriv (fun r ↦ x (T * r)) (T⁻¹ * t) = T • deriv x t := by
        have := deriv_comp_mul_left T x (T⁻¹ * t)
        rwa [hTt] at this
      rw [e1, e2, inner_smul_right] at h1
      exact mul_left_cancel₀ hT.ne' h1
  · rw [Real.volume_preimage_mul_left (inv_ne_zero hT.ne'), h, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- A conservative field for `f` is a conservative field for `f - c`. -/
theorem IsConservativeFieldFor.sub_const (hc : IsConservativeFieldFor D f) (c : ℝ) :
    IsConservativeFieldFor D (fun y ↦ f y - c) where
  locallyBounded := hc.locallyBounded
  hasClosedGraph := hc.hasClosedGraph
  nonempty := hc.nonempty
  isCompact := hc.isCompact
  locallyLipschitz := hc.locallyLipschitz.sub (LocallyLipschitz.const c)
  chainRule γ hγ := (hc.chainRule γ hγ).mono fun t ht hti ↦ by
    obtain ⟨hd, hall⟩ := ht hti
    have he : (fun y ↦ f y - c) ∘ γ = fun s ↦ (f ∘ γ) s - c := rfl
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [he]; exact hd.sub_const c
    · rw [he, deriv_sub_const]; exact hall v hv

/-! ### Length and convergence of absolutely continuous curves -/

/-- The displacement of an absolutely continuous curve is at most its length. -/
lemma norm_sub_le_integral_norm_deriv {x : ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hx : AbsolutelyContinuousOnInterval x s t)
    (hint : IntervalIntegrable (fun r ↦ ‖deriv x r‖) volume s t) :
    ‖x t - x s‖ ≤ ∫ r in s..t, ‖deriv x r‖ := by
  set u := x t - x s
  have hg : AbsolutelyContinuousOnInterval (innerSL ℝ u ∘ x) s t :=
    (innerSL ℝ u).lipschitzWith.comp_absolutelyContinuousOnInterval hx
  have hI : 0 ≤ ∫ r in s..t, ‖deriv x r‖ :=
    intervalIntegral.integral_nonneg hst fun r _ ↦ norm_nonneg _
  have hdiff := hx.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hle : ∫ r in s..t, deriv (innerSL ℝ u ∘ x) r ≤ ∫ r in s..t, ‖u‖ * ‖deriv x r‖ := by
    refine intervalIntegral.integral_mono_ae_restrict hst hg.intervalIntegrable_deriv
      (hint.const_mul _) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hdiff] with r hr hrI
    rw [uIcc_of_le hst] at hr
    have hd := ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt r (hr hrI).hasDerivAt).deriv
    rw [hd, innerSL_apply_apply]
    exact real_inner_le_norm _ _
  rw [hg.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hle
  simp only [Function.comp_apply, innerSL_apply_apply, ← inner_sub_right] at hle
  rw [real_inner_self_eq_norm_sq] at hle
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hI
  · nlinarith

/-- An absolutely continuous curve on `[0, ∞)` with integrable speed converges. -/
lemma exists_tendsto_of_integrableOn_norm_deriv {x : ℝ → E}
    (hx : ∀ T > 0, AbsolutelyContinuousOnInterval x 0 T)
    (hint : IntegrableOn (fun r ↦ ‖deriv x r‖) (Ioi 0)) : ∃ l, Tendsto x atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  have hG := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hG ε hε
  have key : ∀ m n, max N 0 ≤ m → m ≤ n → dist (x m) (x n) < ε := by
    intro m n hm hmn
    have hm0 : 0 ≤ m := le_trans (le_max_right _ _) hm
    have hii : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable (fun r ↦ ‖deriv x r‖) volume a b :=
      fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hint.mono_set fun r hr ↦ lt_of_le_of_lt ha hr.1)
    rcases hmn.eq_or_lt with rfl | hlt
    · simpa using hε
    have hn0 : 0 < n := lt_of_le_of_lt hm0 hlt
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (norm_sub_le_integral_norm_deriv hmn ((hx n hn0).mono ?_)
      (hii m n hm0 hmn)) ?_
    · rw [uIcc_of_le hmn, uIcc_of_le hn0.le]; exact Icc_subset_Icc_left hm0
    rw [← intervalIntegral.integral_interval_sub_left (hii 0 n le_rfl hn0.le) (hii 0 m le_rfl hm0)]
    have := hN n (le_trans (le_max_left _ _) (hm.trans hmn)) m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  refine ⟨max N 0, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with h | h
  · exact key m n hm h
  · rw [dist_comm]; exact key n m hn h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integrability on `(0, ∞)` from integrability on bounded intervals and a uniform bound on tails. -/
lemma integrableOn_Ioi_of_tail_bound {g : ℝ → ℝ} (hg0 : ∀ r, 0 ≤ g r)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable g volume 0 T) {t₁ B : ℝ} (ht₁ : 0 ≤ t₁)
    (hB : ∀ T, t₁ ≤ T → ∫ r in t₁..T, g r ≤ B) : IntegrableOn g (Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := fun n : ℕ ↦ (n : ℝ))
    ((∫ r in (0 : ℝ)..t₁, g r) + B) 0 (fun n ↦ (hint n n.cast_nonneg).1)
    tendsto_natCast_atTop_atTop ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge t₁
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hn' : t₁ ≤ n := hn₀.trans (by exact_mod_cast hn)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint t₁ ht₁)
    ((hint n (ht₁.trans hn')).mono_set (by
      rw [uIcc_of_le hn', uIcc_of_le (ht₁.trans hn')]; exact Icc_subset_Icc_left ht₁))]
  linarith [hB n hn']

local notation "𝔼" p => EuclideanSpace ℝ (Fin p)

/-- If `D` is definable with nonempty compact values, so is `x ↦ cl conv D x`. -/
theorem IsDefinableSetValued.closureConvexHull {p : ℕ} {S : Real.OMinimalStructure}
    {D : (𝔼 p) → Set (𝔼 p)} (hD : IsDefinableSetValued S D) (hK : ∀ x, IsCompact (D x))
    (hne : ∀ x, (D x).Nonempty) :
    IsDefinableSetValued S (fun x ↦ closure (convexHull ℝ (D x))) := by
  rw [isDefinableSetValued_iff]
  have h : DefSet S {z : ((Fin p ⊕ Fin p) ⊕ Fin p) ⊕ Fin p → ℝ |
      WithLp.toLp 2 (z ∘ Sum.inr) ∈ D (WithLp.toLp 2 (z ∘ (Sum.inl ∘ Sum.inl ∘ Sum.inl))) ∧
      ⟪(WithLp.toLp 2 (z ∘ (Sum.inl ∘ Sum.inr)) : 𝔼 p),
          WithLp.toLp 2 (z ∘ (Sum.inl ∘ Sum.inl ∘ Sum.inr))⟫ ≤
        ⟪(WithLp.toLp 2 (z ∘ (Sum.inl ∘ Sum.inr)) : 𝔼 p), WithLp.toLp 2 (z ∘ Sum.inr)⟫} :=
    (hD.defSet (DefMap.var _) (DefMap.var _)).inter
      (DefSet.le_fun (defFun_inner (DefMap.var _) (DefMap.var _))
        (defFun_inner (DefMap.var _) (DefMap.var _)))
  refine h.exists_.forall_.of_eq ?_
  ext w
  simp only [mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [mem_closure_convexHull_iff (hK _) (hne _)]
  constructor
  · intro h u
    obtain ⟨v, hv1, hv2⟩ := h u.ofLp
    exact ⟨WithLp.toLp 2 v, hv1, hv2⟩
  · intro h u
    obtain ⟨v, hv, hle⟩ := h (WithLp.toLp 2 u)
    exact ⟨v.ofLp, hv, hle⟩

/-! ### Theorem 8 -/

/-- **Finite length of bounded subgradient curves** (arXiv:1909.10300v4, Theorem 8 (th:finiteLength)).
Let `D` be a conservative field for `f` on `ℝ^p`, with `D` and `f` definable in an o-minimal structure, and let
`x : [0, ∞) → ℝ^p` be absolutely continuous on every `[0, T]` with `ẋ t ∈ - conv D (x t)` for almost every
`t ≥ 0`. If `x` is bounded, it has finite length, `∫₀^∞ ‖ẋ‖ < ∞`, and converges as `t → ∞`.

The paper assumes `D` definable only; the definability of the potential `f` is used by its proof (through
Theorem 7) and is added here, see the module docstring. -/
theorem finiteLength {p : ℕ} {S : Real.OMinimalStructure} {D : (𝔼 p) → Set (𝔼 p)}
    {f : (𝔼 p) → ℝ} (hc : IsConservativeFieldFor D f) (hD : IsDefinableSetValued S D)
    (hf : IsDefinableFunIn S f) {x : ℝ → 𝔼 p}
    (hx : ∀ T > 0, AbsolutelyContinuousOnInterval x 0 T)
    (hsub : ∀ᵐ t, 0 ≤ t → -deriv x t ∈ convexHull ℝ (D (x t)))
    (hbdd : ∃ R, ∀ t, 0 ≤ t → ‖x t‖ ≤ R) :
    IntegrableOn (fun t ↦ ‖deriv x t‖) (Ioi 0) ∧ ∃ l, Tendsto x atTop (𝓝 l) := by
  obtain ⟨R, hR⟩ := hbdd
  set D' : (𝔼 p) → Set (𝔼 p) := fun y ↦ closure (convexHull ℝ (D y)) with hD'def
  have hc' : IsConservativeFieldFor D' f := hc.closureConvexHull
  have hDd' : IsDefinableSetValued S D' := hD.closureConvexHull hc.isCompact hc.nonempty
  -- `f ∘ x` is absolutely continuous on every `[0, T]`
  obtain ⟨K, hK⟩ := (hc.locallyLipschitz.locallyLipschitzOn (s := Metric.closedBall 0 R))
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  have hmaps : ∀ a b, 0 ≤ a → 0 ≤ b → MapsTo x (uIcc a b) (Metric.closedBall 0 R) :=
    fun a b ha hb t ht ↦ mem_closedBall_zero_iff.mpr (hR t (le_trans (le_min ha hb) ht.1))
  have hfx : ∀ T > 0, AbsolutelyContinuousOnInterval (f ∘ x) 0 T := fun T hT ↦
    hK.comp_absolutelyContinuousOnInterval (hmaps 0 T le_rfl hT.le) (hx T hT)
  -- the chain rule along `x`
  have hcr : ∀ᵐ t, 0 ≤ t → DifferentiableAt ℝ (f ∘ x) t ∧
      deriv (f ∘ x) t = -‖deriv x t‖ ^ 2 ∧ -deriv x t ∈ D' (x t) := by
    have hn : ∀ n : ℕ, ∀ᵐ t, t ∈ Icc (0 : ℝ) (n + 1) → DifferentiableAt ℝ (f ∘ x) t ∧
        ∀ v ∈ D' (x t), deriv (f ∘ x) t = ⟪v, deriv x t⟫ :=
      fun n ↦ chainRuleAlong_Icc hc' (by positivity) (hx _ (by positivity))
    filter_upwards [ae_all_iff.2 hn, hsub] with t ht hst h0
    obtain ⟨n, hn⟩ := exists_nat_ge t
    obtain ⟨hd, hall⟩ := ht n ⟨h0, by linarith⟩
    have hv : -deriv x t ∈ D' (x t) := subset_closure (hst h0)
    refine ⟨hd, ?_, hv⟩
    rw [hall _ hv, inner_neg_left, real_inner_self_eq_norm_sq]
  -- `f ∘ x` is nonincreasing
  have hanti : ∀ s t, 0 ≤ s → s ≤ t → f (x t) ≤ f (x s) := by
    intro s t hs hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    have ht : 0 < t := lt_of_le_of_lt hs hlt
    have hAC := (hfx t ht).mono (by
      rw [uIcc_of_le hst, uIcc_of_le ht.le]; exact Icc_subset_Icc_left hs)
    have h := hAC.integral_deriv_eq_sub
    have hle : ∫ r in s..t, deriv (f ∘ x) r ≤ ∫ r in s..t, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict hst hAC.intervalIntegrable_deriv
        intervalIntegrable_const ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hcr] with r hr hrI
      rw [(hr (hs.trans hrI.1)).2.1]
      exact neg_nonpos.mpr (by positivity)
    simp only [intervalIntegral.integral_zero, h, Function.comp_apply] at hle
    linarith
  -- the speed is integrable on bounded intervals
  have hint0 : ∀ T, 0 ≤ T → IntervalIntegrable (fun r ↦ ‖deriv x r‖) volume 0 T := by
    intro T hT
    rcases hT.eq_or_lt with rfl | hT
    · exact IntervalIntegrable.refl
    refine ((intervalIntegrable_const (c := (1 : ℝ))).sub
      (hfx T hT).intervalIntegrable_deriv).mono_fun
      (measurable_deriv x).norm.aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hcr] with r hr hrI
    rw [uIoc_of_le hT.le] at hrI
    rw [(hr hrI.1.le).2.1, norm_norm, Real.norm_eq_abs]
    have := sq_nonneg (‖deriv x r‖ - 1)
    exact le_trans (by nlinarith) (le_abs_self _)
  -- the limit value of `f` along `x`
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ Metric.closedBall (0 : 𝔼 p) R, m ≤ f y :=
    ((isCompact_closedBall (0 : 𝔼 p) R).bddBelow_image hc.locallyLipschitz.continuous.continuousOn)
      |>.imp fun m hm y hy ↦ hm (mem_image_of_mem f hy)
  set F : ℝ → ℝ := fun t ↦ f (x (max t 0)) with hFdef
  have hFanti : Antitone F := fun s t hst ↦
    hanti _ _ (le_max_right _ _) (max_le_max hst le_rfl)
  have hFbdd : BddBelow (range F) := ⟨m, by
    rintro _ ⟨t, rfl⟩; exact hm _ (mem_closedBall_zero_iff.mpr (hR _ (le_max_right _ _)))⟩
  set c := ⨅ t, F t with hcdef
  have hFc : Tendsto F atTop (𝓝 c) := tendsto_atTop_ciInf hFanti hFbdd
  have hcle : ∀ t, 0 ≤ t → c ≤ f (x t) := fun t ht ↦ by
    have := ciInf_le hFbdd t
    simpa [F, max_eq_left ht] using this
  -- a bound on the length of a tail of `x`
  obtain ⟨t₁, ht₁, B, hB⟩ : ∃ t₁, 0 ≤ t₁ ∧ ∃ B, ∀ T, t₁ ≤ T → ∫ r in t₁..T, ‖deriv x r‖ ≤ B := by
    by_cases hcase : ∃ t₀, 0 ≤ t₀ ∧ f (x t₀) = c
    · -- `f ∘ x` is eventually constant: `x` is eventually stationary
      obtain ⟨t₀, ht₀, hft₀⟩ := hcase
      refine ⟨t₀, ht₀, 0, fun T hT ↦ le_of_eq ?_⟩
      have hconst : ∀ t, t₀ ≤ t → f (x t) = c := fun t ht ↦
        le_antisymm (hft₀ ▸ hanti _ _ ht₀ ht) (hcle t (ht₀.trans ht))
      rw [← intervalIntegral.integral_zero (a := t₀) (b := T) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hcr] with r hr hrI
      rw [uIoc_of_le hT] at hrI
      have hev : (f ∘ x) =ᶠ[𝓝 r] fun _ ↦ c :=
        eventually_of_mem (Ioi_mem_nhds hrI.1) fun t ht ↦ hconst t (le_of_lt ht)
      have h2 := (hr (ht₀.trans hrI.1.le)).2.1
      rw [hev.deriv_eq, deriv_const] at h2
      have : ‖deriv x r‖ ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · push Not at hcase
      have hlt : ∀ t, 0 ≤ t → c < f (x t) := fun t ht ↦
        lt_of_le_of_ne (hcle t ht) (hcase t ht).symm
      -- the KL inequality for `f - c` and the closed convex hull of `D`
      have hfc' : IsDefinableFunIn S (fun y ↦ f y - c) :=
        isDefinableFunIn_iff.mpr ((isDefinableFunIn_iff.mp hf).sub (DefFun.const c))
      obtain ⟨ρ, hρ, φ, -, hφ0, -, hφmono, hφC, hKL⟩ :=
        exists_KL_of_norm_le (hc'.sub_const c) hDd' hfc' R
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hFc.eventually (gt_mem_nhds (by linarith : c < c + ρ)))
      set t₂ := max N 0
      have ht₂ : f (x t₂) - c < ρ := by
        have := hN t₂ (le_max_left _ _)
        simp only [F] at this
        rw [max_eq_left (show (0 : ℝ) ≤ t₂ from le_max_right _ _)] at this
        linarith
      have hrange : ∀ t, t₂ ≤ t → f (x t) - c ∈ Ioo 0 ρ := fun t ht ↦
        ⟨by linarith [hlt t ((le_max_right _ _).trans ht)],
          by linarith [hanti _ _ (le_max_right _ _) ht]⟩
      refine ⟨t₂, le_max_right _ _, φ (f (x t₂) - c), fun T hT ↦ ?_⟩
      have hφnn : ∀ y ∈ Ioo 0 ρ, 0 ≤ φ y := fun y hy ↦
        hφ0 ▸ (hφmono ⟨le_rfl, hρ⟩ ⟨hy.1.le, hy.2⟩ hy.1).le
      rcases hT.eq_or_lt with rfl | hTlt
      · rw [intervalIntegral.integral_same]; exact hφnn _ (hrange _ le_rfl)
      have hT0 : 0 < T := lt_of_le_of_lt (le_max_right _ _) hTlt
      -- `φ (f (x t) - c)` is absolutely continuous on `[t₂, T]`
      set J := Icc (f (x T)) (f (x t₂))
      have hJ : ∀ y ∈ J, y - c ∈ Ioo 0 ρ := fun y hy ↦
        ⟨by linarith [(hrange T hT).1, hy.1], by linarith [(hrange t₂ le_rfl).2, hy.2]⟩
      have hIsub : Icc (f (x T) - c) (f (x t₂) - c) ⊆ Ioo 0 ρ := fun y hy ↦
        ⟨lt_of_lt_of_le (hrange T hT).1 hy.1, lt_of_le_of_lt hy.2 (hrange t₂ le_rfl).2⟩
      obtain ⟨Kφ, hKφ⟩ := (hφC.mono hIsub).exists_lipschitzOnWith (by decide) (convex_Icc _ _)
        isCompact_Icc
      have hψ : LipschitzOnWith Kφ (fun y ↦ φ (y - c)) J := fun a ha b hb ↦ by
        have := hKφ (x := a - c) ⟨by linarith [ha.1], by linarith [ha.2]⟩
          (y := b - c) ⟨by linarith [hb.1], by linarith [hb.2]⟩
        rwa [edist_sub_right] at this
      have hfxT : AbsolutelyContinuousOnInterval (f ∘ x) t₂ T := (hfx T hT0).mono (by
        rw [uIcc_of_le hT, uIcc_of_le hT0.le]; exact Icc_subset_Icc_left (le_max_right _ _))
      have hgAC : AbsolutelyContinuousOnInterval ((fun y ↦ φ (y - c)) ∘ (f ∘ x)) t₂ T := by
        refine hψ.comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_) hfxT
        rw [uIcc_of_le hT] at ht
        exact ⟨hanti _ _ ((le_max_right _ _).trans ht.1) ht.2, hanti _ _ (le_max_right _ _) ht.1⟩
      -- the speed is dominated by the decrease of `φ (f (x t) - c)`
      have hdom : ∫ r in t₂..T, ‖deriv x r‖ ≤
          ∫ r in t₂..T, -deriv ((fun y ↦ φ (y - c)) ∘ (f ∘ x)) r := by
        refine intervalIntegral.integral_mono_ae_restrict hT ((hint0 T hT0.le).mono_set (by
          rw [uIcc_of_le hT, uIcc_of_le hT0.le]; exact Icc_subset_Icc_left (le_max_right _ _)))
          hgAC.intervalIntegrable_deriv.neg ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hcr] with r hr hrI
        obtain ⟨hd, hder, hv⟩ := hr ((le_max_right _ _).trans hrI.1)
        have hr' := hrange r hrI.1
        have hφd : DifferentiableAt ℝ φ (f (x r) - c) :=
          (hφC.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds hr'.1 hr'.2)
        have hgd : deriv ((fun y ↦ φ (y - c)) ∘ (f ∘ x)) r =
            deriv φ (f (x r) - c) * deriv (f ∘ x) r := by
          have := (hφd.hasDerivAt.comp r (hd.hasDerivAt.sub_const c)).deriv
          exact this
        have hk := hKL (x r) (hR r ((le_max_right _ _).trans hrI.1))
          (by rw [abs_of_pos hr'.1]; exact hr'.1) (by rw [abs_of_pos hr'.1]; exact hr'.2) _ hv
        rw [abs_of_pos hr'.1, norm_neg] at hk
        rw [hgd, hder]
        have ha := norm_nonneg (deriv x r)
        nlinarith [mul_le_mul_of_nonneg_left hk ha]
      rw [intervalIntegral.integral_neg, hgAC.integral_deriv_eq_sub] at hdom
      simp only [Function.comp_apply] at hdom
      linarith [hφnn _ (hrange T hT)]
  have hlen : IntegrableOn (fun t ↦ ‖deriv x t‖) (Ioi 0) :=
    integrableOn_Ioi_of_tail_bound (fun _ ↦ norm_nonneg _) hint0 ht₁ hB
  exact ⟨hlen, exists_tendsto_of_integrableOn_norm_deriv hx hlen⟩

end SVaiterLib.Conservative
