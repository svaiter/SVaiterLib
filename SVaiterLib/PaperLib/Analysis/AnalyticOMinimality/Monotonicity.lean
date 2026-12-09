/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/Monotonicity.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/Monotonicity.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.DefinableMap
public import SVaiterLib.PaperLib.ModelTheory.OMinimality.RealClosedField
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.LocalMonotonicity

/-!
# The O-Minimal Monotonicity Theorem and Real Closed O-Minimality

This module establishes the global Pillay–Steinhorn–van den Dries monotonicity and
piecewise-continuity theorem on open intervals in densely ordered o-minimal structures, proves the
existence of one-sided limits in the order topology for bounded unary definable functions, and
connects abstract o-minimality to concrete real algebraic geometry via Tarski–Seidenberg
o-minimality of real closed fields and `ℝ` alongside the trigonometric expansion counterexample
`(ℝ, ≤, {x | sin x = 0})`.

## Main declarations

- `FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On`: global monotonicity and
  order-continuity partition of `Set.Ioo a b` for unary `M`-definable functions.
- `FirstOrder.Language.exists_tendsto_nhdsWithin_Ioi_of_isDefinable₁On`,
  `FirstOrder.Language.exists_tendsto_nhdsWithin_Iio_of_isDefinable₁On`: existence of right-hand and
  left-hand limits for bounded unary `M`-definable functions.
- `TauCeti.IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_image_unit`,
  `TauCeti.IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_image_fin_one`: unary semialgebraic
  sets over real closed fields are finite unions of points and open intervals.
- `TauCeti.isSemialgebraicOn_iff_isDefinableOn_ring`,
  `TauCeti.isSemialgebraicOn_iff_isDefinableOn_orderedRing`,
  `FirstOrder.Language.instIsOMinimalRing`, `FirstOrder.Language.instIsOMinimalOrderedRing`
  (together with `FirstOrder.Language.isOMinimal_real_ring` and
  `FirstOrder.Language.isOMinimal_real_orderedRing`, re-exported from
  `PaperLib.ModelTheory.OMinimality.RealClosedField`): Tarski–Seidenberg o-minimality of real
  closed fields (under projection closure) and of `ℝ`.
- `TauCeti.IsSemialgebraicOn.exists_strictMono_partition_Ioo_real`,
  `TauCeti.IsSemialgebraicMap.exists_strictMono_partition_Ioo_real`,
  `TauCeti.IsSemialgebraicOn.exists_tendsto_nhdsWithin_Ioi_real`,
  `TauCeti.IsSemialgebraicOn.exists_tendsto_nhdsWithin_Iio_real`: piecewise monotonicity,
  continuity, and one-sided limits of semialgebraic functions on `ℝ`.
- `Real.setOf_sin_eq_zero`, `Real.infinite_setOf_sin_eq_zero`,
  `Real.not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero`,
  `FirstOrder.Language.realOrderSinZeroStructure`,
  `FirstOrder.Language.orderedStructure_realOrderSinZeroStructure`,
  `FirstOrder.Language.not_isOMinimal_realOrderSinZero`: failure of o-minimality for the
  trigonometric zero-locus expansion of `(ℝ, ≤)`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section PartitionSortHelper

private lemma strictMono_extend_endpoints {M : Type*} [LinearOrder M] {a b : M} (hab : a < b)
    (F : Finset M) (hF : ∀ x ∈ F, x ∈ Set.Ioo a b) :
    ∃ c : Fin (F.card + 2) → M, StrictMono c ∧ c 0 = a ∧ c (Fin.last (F.card + 1)) = b ∧
      Set.Ioo a b = (⋃ j : Fin F.card, {c j.succ.castSucc}) ∪
        (⋃ i : Fin (F.card + 1), Set.Ioo (c i.castSucc) (c i.succ)) ∧
      ∀ i : Fin (F.card + 1), Disjoint (Set.Ioo (c i.castSucc) (c i.succ)) (F : Set M) := by
  let k := F.card
  let e : Fin k ≃o F := F.orderIsoOfFin rfl
  let c : Fin (k + 2) → M := Fin.cases a (Fin.lastCases b fun j ↦ (e j).1)
  have hc0 : c 0 = a := Fin.cases_zero
  have hclast : c (Fin.last (k + 1)) = b := by
    change Fin.cases a (Fin.lastCases b fun j ↦ (e j).1) (Fin.last k).succ = b
    rw [Fin.cases_succ, Fin.lastCases_last]
  have hcmid : ∀ j : Fin k, c j.succ.castSucc = (e j).1 := fun j ↦ by
    change Fin.cases a (Fin.lastCases b fun j ↦ (e j).1) j.castSucc.succ = (e j).1
    rw [Fin.cases_succ, Fin.lastCases_castSucc]
  have hc_mono : StrictMono c := Fin.strictMono_iff_lt_succ.mpr fun i ↦ Fin.cases (by
    rw [Fin.castSucc_zero, hc0]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [show Fin.succ (0 : Fin (k + 1)) = Fin.last (k + 1) from Fin.ext (by simp [hk0]), hclast]
      exact hab
    · rw [show Fin.succ (0 : Fin (k + 1)) = (⟨0, hkpos⟩ : Fin k).succ.castSucc from Fin.ext rfl,
        hcmid]
      exact (hF _ (e ⟨0, hkpos⟩).2).1) (fun j ↦ by
    rw [hcmid j]
    by_cases hlast : j.1 + 1 = k
    · rw [show j.succ.succ = Fin.last (k + 1) from Fin.ext (by simp [hlast]), hclast]
      exact (hF _ (e j).2).2
    · rw [show j.succ.succ = (⟨j.1 + 1, by omega⟩ : Fin k).succ.castSucc from Fin.ext rfl, hcmid]
      exact e.strictMono (Nat.lt_succ_self j.1)) i
  refine ⟨c, hc_mono, hc0, hclast, Subset.antisymm (fun x hx ↦ ?_) ?_,
    fun i ↦ Set.disjoint_left.mpr fun x hx hxF ↦ ?_⟩
  · by_cases hxF : x ∈ F
    · let j := e.symm ⟨x, hxF⟩
      exact Or.inl (mem_iUnion.mpr ⟨j, mem_singleton_iff.mpr
        ((hcmid j).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hxF⟩))).symm⟩)
    · right; rw [mem_iUnion]
      let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ c i.castSucc < x
      have h0S : (0 : Fin (k + 1)) ∈ S := by simp [S, hc0, hx.1]
      let i₀ : Fin (k + 1) := S.max' ⟨0, h0S⟩
      refine ⟨i₀, (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2, ?_⟩
      by_cases hi₀_last : i₀.1 = k
      · rw [show i₀.succ = Fin.last (k + 1) from Fin.ext (by simp [hi₀_last]), hclast]; exact hx.2
      · let i₁ : Fin (k + 1) := ⟨i₀.1 + 1, by omega⟩
        have hle_c : x ≤ c i₀.succ := by
          rw [show i₀.succ = i₁.castSucc from Fin.ext rfl]
          refine le_of_not_gt fun hlt ↦ ?_
          have hle := Finset.le_max' S i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          change i₀.1 + 1 ≤ i₀.1 at hle; omega
        refine lt_of_le_of_ne hle_c fun heq ↦ hxF ?_
        rw [heq, show i₀.succ = (⟨i₀.1, by omega⟩ : Fin k).succ.castSucc from Fin.ext rfl, hcmid]
        exact (e _).2
  · exact union_subset (iUnion_subset fun j ↦ singleton_subset_iff.mpr (hcmid j ▸ hF _ (e j).2))
      (iUnion_subset fun i _ hx ↦ ⟨(hc0 ▸ hc_mono.monotone (Fin.zero_le i.castSucc)).trans_lt hx.1,
        hx.2.trans_le (hclast ▸ hc_mono.monotone (Fin.le_last i.succ))⟩)
  · let j : Fin k := e.symm ⟨x, hxF⟩
    have hcj : c j.succ.castSucc = x :=
      (hcmid j).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hxF⟩))
    rcases lt_or_ge j.succ.castSucc i.succ with hlt | hge
    · have hle : j.succ.castSucc ≤ i.castSucc := Nat.le_of_lt_succ hlt
      exact lt_irrefl x ((hcj ▸ hc_mono.monotone hle).trans_lt hx.1)
    · exact lt_irrefl x (hx.2.trans_le (hcj ▸ hc_mono.monotone hge))

private lemma tendsto_nhdsWithin_Ioi_of_strictMonoOn_isGLB
    {M N : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
    [LinearOrder N] [TopologicalSpace N] [OrderTopology N]
    {f : M → N} {a c₁ : M} {l : N} (hac₁ : a < c₁) (hmono : StrictMonoOn f (Set.Ioo a c₁))
    (hglb : IsGLB (f '' Set.Ioo a c₁) l) :
    Filter.Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds l) := by
  refine tendsto_order.mpr ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hac₁] with x hx using hm.trans_le (hglb.1 ⟨x, hx, rfl⟩)
  · have hnot_lb : u ∉ lowerBounds (f '' Set.Ioo a c₁) := fun hlb ↦
      lt_irrefl l (hu.trans_le (hglb.2 hlb))
    simp only [lowerBounds, mem_ofPred_eq, not_forall, mem_image] at hnot_lb
    rcases hnot_lb with ⟨_, ⟨y, hy, rfl⟩, hnotle⟩
    filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
    exact (hmono ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2).trans (lt_of_not_ge hnotle)

private lemma tendsto_nhdsWithin_Iio_of_strictMonoOn_isLUB
    {M N : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
    [LinearOrder N] [TopologicalSpace N] [OrderTopology N]
    {f : M → N} {c_k b : M} {l : N} (hckb : c_k < b) (hmono : StrictMonoOn f (Set.Ioo c_k b))
    (hlub : IsLUB (f '' Set.Ioo c_k b) l) :
    Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds l) := by
  refine tendsto_order.mpr ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩
  · have hnot_ub : m ∉ upperBounds (f '' Set.Ioo c_k b) := fun hub ↦
      lt_irrefl l ((hlub.2 hub).trans_lt hm)
    simp only [upperBounds, mem_ofPred_eq, not_forall, mem_image] at hnot_ub
    rcases hnot_ub with ⟨_, ⟨y, hy, rfl⟩, hnotle⟩
    filter_upwards [Ioo_mem_nhdsLT hy.2] with x hx
    exact (lt_of_not_ge hnotle).trans (hmono hy ⟨hy.1.trans hx.1, hx.2⟩ hx.1)
  · filter_upwards [Ioo_mem_nhdsLT hckb] with x hx using (hlub.1 ⟨x, hx, rfl⟩).trans_lt hu

end PartitionSortHelper

section GlobalMonotonicityHelper

private abbrev localConstLocus {M : Type*} [Preorder M] (f : M → M) (a b : M) : Set M :=
  {x : M | x ∈ Set.Ioo a b ∧ ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b, ∀ y ∈ Set.Ioo p q, f y = f x}

private abbrev localMonoLocus {M : Type*} [Preorder M] (f : M → M) (a b : M) : Set M :=
  {x : M | x ∈ Set.Ioo a b ∧ ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b,
    ∀ y ∈ Set.Ioo p q, ∀ z ∈ Set.Ioo p q, y < z → f y < f z}

private abbrev localAntiLocus {M : Type*} [Preorder M] (f : M → M) (a b : M) : Set M :=
  {x : M | x ∈ Set.Ioo a b ∧ ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b,
    ∀ y ∈ Set.Ioo p q, ∀ z ∈ Set.Ioo p q, y < z → f z < f y}

private abbrev localLowerContLocus {M : Type*} [Preorder M] (f : M → M) (a b : M) : Set M :=
  {x : M | x ∈ Set.Ioo a b ∧ ∀ y₁ < f x, ∃ p₁ ∈ Set.Ioo a x, ∃ q₁ ∈ Set.Ioo x b,
    ∀ z ∈ Set.Ioo p₁ q₁, y₁ < f z}

private abbrev localUpperContLocus {M : Type*} [Preorder M] (f : M → M) (a b : M) : Set M :=
  {x : M | x ∈ Set.Ioo a b ∧ ∀ y₂ > f x, ∃ p₂ ∈ Set.Ioo a x, ∃ q₂ ∈ Set.Ioo x b,
    ∀ z ∈ Set.Ioo p₂ q₂, f z < y₂}

variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [L.Structure M] [L.IsOMinimal M]

private lemma exists_mem_Ucont_of_strictMono_or_anti {f : M → M} {a b u₁ v₁ : M}
    (ha_u₁ : a ≤ u₁) (hu₁v₁ : u₁ < v₁) (hv₁_b : v₁ ≤ b)
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo u₁ v₁))
    (hreg : StrictMonoOn f (Set.Ioo u₁ v₁) ∨ StrictAntiOn f (Set.Ioo u₁ v₁)) :
    ∃ x₀ ∈ Set.Ioo u₁ v₁,
      (∀ y₁ < f x₀, ∃ p₁ ∈ Set.Ioo a x₀, ∃ q₁ ∈ Set.Ioo x₀ b, ∀ z ∈ Set.Ioo p₁ q₁, y₁ < f z) ∧
      (∀ y₂ > f x₀, ∃ p₂ ∈ Set.Ioo a x₀, ∃ q₂ ∈ Set.Ioo x₀ b, ∀ z ∈ Set.Ioo p₂ q₂, f z < y₂) := by
  obtain ⟨r₁, r₂, hr₁r₂, hr_sub⟩ :=
    (infinite_iff_exists_Ioo_subset_of_definable₁ (hf.image hf.1 Subset.rfl)).mp
      ((Set.Ioo_infinite hu₁v₁).image (hreg.elim StrictMonoOn.injOn StrictAntiOn.injOn))
  obtain ⟨w₀, hw₀⟩ := exists_between hr₁r₂
  obtain ⟨x₀, hx₀, hfx₀⟩ := hr_sub hw₀
  refine ⟨x₀, hx₀, fun y₁ hy₁ ↦ ?_, fun y₂ hy₂ ↦ ?_⟩
  · obtain ⟨z₁, hz₁_lo, hz₁_hi⟩ := exists_between (max_lt (hfx₀ ▸ hw₀.1) hy₁)
    obtain ⟨w₁, hw₁, hfw₁⟩ :=
      hr_sub ⟨(le_max_left r₁ y₁).trans_lt hz₁_lo, hz₁_hi.trans (hfx₀ ▸ hw₀.2)⟩
    rcases hreg with hmono | hanti
    · obtain ⟨q₁, hx₀q₁, hq₁v₁⟩ := exists_between hx₀.2
      exact ⟨w₁, ⟨ha_u₁.trans_lt hw₁.1, (hmono.lt_iff_lt hw₁ hx₀).mp (hfw₁.symm ▸ hz₁_hi)⟩,
        q₁, ⟨hx₀q₁, hq₁v₁.trans_le hv₁_b⟩, fun z hz ↦
          ((le_max_right r₁ y₁).trans_lt (hfw₁ ▸ hz₁_lo)).trans
            (hmono hw₁ ⟨hw₁.1.trans hz.1, hz.2.trans hq₁v₁⟩ hz.1)⟩
    · obtain ⟨p₁, hu₁p₁, hp₁x₀⟩ := exists_between hx₀.1
      exact ⟨p₁, ⟨ha_u₁.trans_lt hu₁p₁, hp₁x₀⟩,
        w₁, ⟨(hanti.lt_iff_gt hw₁ hx₀).mp (hfw₁.symm ▸ hz₁_hi), hw₁.2.trans_le hv₁_b⟩, fun z hz ↦
          ((le_max_right r₁ y₁).trans_lt (hfw₁ ▸ hz₁_lo)).trans
            (hanti ⟨hu₁p₁.trans hz.1, hz.2.trans hw₁.2⟩ hw₁ hz.2)⟩
  · obtain ⟨z₂, hz₂_lo, hz₂_hi⟩ := exists_between (lt_min (hfx₀ ▸ hw₀.2) hy₂)
    obtain ⟨w₂, hw₂, hfw₂⟩ :=
      hr_sub ⟨(hfx₀ ▸ hw₀.1).trans hz₂_lo, hz₂_hi.trans_le (min_le_left r₂ y₂)⟩
    rcases hreg with hmono | hanti
    · obtain ⟨p₂, hu₁p₂, hp₂x₀⟩ := exists_between hx₀.1
      exact ⟨p₂, ⟨ha_u₁.trans_lt hu₁p₂, hp₂x₀⟩,
        w₂, ⟨(hmono.lt_iff_lt hx₀ hw₂).mp (hfw₂.symm ▸ hz₂_lo), hw₂.2.trans_le hv₁_b⟩, fun z hz ↦
          (hmono ⟨hu₁p₂.trans hz.1, hz.2.trans hw₂.2⟩ hw₂ hz.2).trans
            (hfw₂ ▸ hz₂_hi.trans_le (min_le_right r₂ y₂))⟩
    · obtain ⟨q₂, hx₀q₂, hq₂v₁⟩ := exists_between hx₀.2
      exact ⟨w₂, ⟨ha_u₁.trans_lt hw₂.1, (hanti.lt_iff_gt hx₀ hw₂).mp (hfw₂.symm ▸ hz₂_lo)⟩,
        q₂, ⟨hx₀q₂, hq₂v₁.trans_le hv₁_b⟩, fun z hz ↦
          (hanti hw₂ ⟨hw₂.1.trans hz.1, hz.2.trans hq₂v₁⟩ hz.1).trans
            (hfw₂ ▸ hz₂_hi.trans_le (min_le_right r₂ y₂))⟩

private lemma finite_sdiff_local_regimes_and_cont [L.IsOrdered] [L.OrderedStructure M]
    {f : M → M} {a b : M} (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    ((Set.Ioo a b \ (localConstLocus f a b ∪ localMonoLocus f a b ∪ localAntiLocus f a b)) ∪
      (Set.Ioo a b \ (localLowerContLocus f a b ∩ localUpperContLocus f a b))).Finite := by
  refine Set.Finite.union ?_ ?_
  · by_contra hinf
    have hdef : (Set.univ : Set M).Definable₁ L
        (Set.Ioo a b \ (localConstLocus f a b ∪ localMonoLocus f a b ∪ localAntiLocus f a b)) :=
      hf.1.sdiff (((definable₁_setOf_local_const hf).union
        (definable₁_setOf_local_strictMono hf)).union (definable₁_setOf_local_strictAnti hf))
    obtain ⟨u, v, huv, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hdef).mp hinf
    have hbnd := (Set.Ioo_subset_Ioo_iff huv).mp fun x hx ↦ (hsub hx).1
    obtain ⟨u₁, v₁, huu₁, hu₁v₁, hv₁v, hreg⟩ := exists_Ioo_subset_hasStrictMonotonicityRegimeOn
      huv (hf.mono (definable₁_Ioo (mem_univ u) (mem_univ v)) fun x hx ↦ (hsub hx).1)
    obtain ⟨x₀, hx₀⟩ := exists_between hu₁v₁
    have hx₀_uv : x₀ ∈ Set.Ioo u v := ⟨huu₁.trans_lt hx₀.1, hx₀.2.trans_le hv₁v⟩
    obtain ⟨p, hu₁p, hpx₀⟩ := exists_between hx₀.1
    obtain ⟨q, hx₀q, hqv₁⟩ := exists_between hx₀.2
    have hp_ax₀ : p ∈ Set.Ioo a x₀ := ⟨(hbnd.1.trans huu₁).trans_lt hu₁p, hpx₀⟩
    have hq_x₀b : q ∈ Set.Ioo x₀ b := ⟨hx₀q, hqv₁.trans_le (hv₁v.trans hbnd.2)⟩
    have hpq : Set.Ioo p q ⊆ Set.Ioo u₁ v₁ := fun z hz ↦ ⟨hu₁p.trans hz.1, hz.2.trans hqv₁⟩
    rcases hreg with ⟨c, hc⟩ | hmono | hanti
    · exact (hsub hx₀_uv).2 (Or.inl (Or.inl ⟨(hsub hx₀_uv).1, p, hp_ax₀, q, hq_x₀b,
        fun y hy ↦ (hc y (hpq hy)).trans (hc x₀ hx₀).symm⟩))
    · exact (hsub hx₀_uv).2 (Or.inl (Or.inr ⟨(hsub hx₀_uv).1, p, hp_ax₀, q, hq_x₀b,
        fun _ hy _ hz hyz ↦ hmono (hpq hy) (hpq hz) hyz⟩))
    · exact (hsub hx₀_uv).2 (Or.inr ⟨(hsub hx₀_uv).1, p, hp_ax₀, q, hq_x₀b,
        fun _ hy _ hz hyz ↦ hanti (hpq hy) (hpq hz) hyz⟩)
  · by_contra hinf
    have hdef : (Set.univ : Set M).Definable₁ L
        (Set.Ioo a b \ (localLowerContLocus f a b ∩ localUpperContLocus f a b)) :=
      hf.1.sdiff ((definable₁_setOf_local_lowerCont hf).inter (definable₁_setOf_local_upperCont hf))
    obtain ⟨u, v, huv, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hdef).mp hinf
    have hbnd := (Set.Ioo_subset_Ioo_iff huv).mp fun x hx ↦ (hsub hx).1
    obtain ⟨u₁, v₁, huu₁, hu₁v₁, hv₁v, hreg⟩ := exists_Ioo_subset_hasStrictMonotonicityRegimeOn
      huv (hf.mono (definable₁_Ioo (mem_univ u) (mem_univ v)) fun x hx ↦ (hsub hx).1)
    have hsub₁ : Set.Ioo u₁ v₁ ⊆ Set.Ioo u v := fun z hz ↦ ⟨huu₁.trans_lt hz.1, hz.2.trans_le hv₁v⟩
    rcases hreg with ⟨c, hc⟩ | hmono | hanti
    · obtain ⟨x₀, hx₀⟩ := exists_between hu₁v₁
      obtain ⟨p, hu₁p, hpx₀⟩ := exists_between hx₀.1
      obtain ⟨q, hx₀q, hqv₁⟩ := exists_between hx₀.2
      exact (hsub (hsub₁ hx₀)).2 ⟨⟨(hsub (hsub₁ hx₀)).1,
        fun _ hy₁ ↦ ⟨p, ⟨(hbnd.1.trans huu₁).trans_lt hu₁p, hpx₀⟩,
          q, ⟨hx₀q, hqv₁.trans_le (hv₁v.trans hbnd.2)⟩,
          fun z hz ↦ (hc x₀ hx₀ ▸ hy₁).trans_eq (hc z ⟨hu₁p.trans hz.1, hz.2.trans hqv₁⟩).symm⟩⟩,
        ⟨(hsub (hsub₁ hx₀)).1, fun _ hy₂ ↦ ⟨p, ⟨(hbnd.1.trans huu₁).trans_lt hu₁p, hpx₀⟩,
          q, ⟨hx₀q, hqv₁.trans_le (hv₁v.trans hbnd.2)⟩,
          fun z hz ↦ (hc z ⟨hu₁p.trans hz.1, hz.2.trans hqv₁⟩).trans_lt (hc x₀ hx₀ ▸ hy₂)⟩⟩⟩
    · obtain ⟨x₀, hx₀, h1, h2⟩ := exists_mem_Ucont_of_strictMono_or_anti (hbnd.1.trans huu₁)
        hu₁v₁ (hv₁v.trans hbnd.2)
        (hf.mono (definable₁_Ioo (mem_univ u₁) (mem_univ v₁)) fun z hz ↦ (hsub (hsub₁ hz)).1)
        (Or.inl hmono)
      exact (hsub (hsub₁ hx₀)).2 ⟨⟨(hsub (hsub₁ hx₀)).1, h1⟩, ⟨(hsub (hsub₁ hx₀)).1, h2⟩⟩
    · obtain ⟨x₀, hx₀, h1, h2⟩ := exists_mem_Ucont_of_strictMono_or_anti (hbnd.1.trans huu₁)
        hu₁v₁ (hv₁v.trans hbnd.2)
        (hf.mono (definable₁_Ioo (mem_univ u₁) (mem_univ v₁)) fun z hz ↦ (hsub (hsub₁ hz)).1)
        (Or.inr hanti)
      exact (hsub (hsub₁ hx₀)).2 ⟨⟨(hsub (hsub₁ hx₀)).1, h1⟩, ⟨(hsub (hsub₁ hx₀)).1, h2⟩⟩

end GlobalMonotonicityHelper

section GlobalMonotonicityTheorem

variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [TopologicalSpace M] [OrderTopology M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

private lemma subset_single_open_definable₁_of_cover_Ioo {u v : M} {U₁ U₂ U₃ : Set M}
    (h1 : (Set.univ : Set M).Definable₁ L U₁) (h2 : (Set.univ : Set M).Definable₁ L U₂)
    (h3 : (Set.univ : Set M).Definable₁ L U₃) (ho1 : IsOpen U₁) (ho2 : IsOpen U₂) (ho3 : IsOpen U₃)
    (hd12 : Disjoint U₁ U₂) (hd13 : Disjoint U₁ U₃) (hd23 : Disjoint U₂ U₃)
    (hcov : Set.Ioo u v ⊆ U₁ ∪ U₂ ∪ U₃) :
    Set.Ioo u v ⊆ U₁ ∨ Set.Ioo u v ⊆ U₂ ∨ Set.Ioo u v ⊆ U₃ := by
  have hsingle : ∀ {x y : M} {A B : Set M}, x ≤ y → Set.Icc x y ⊆ A ∪ B →
      (Set.univ : Set M).Definable₁ L A → (Set.univ : Set M).Definable₁ L B →
      IsOpen A → IsOpen B → Disjoint A B → x ∈ A → y ∈ A := by
    intro x y A B hxy hsubAB hAdef hBdef hAo hBo hAB hxA; by_contra hy_notA
    have hpre : ∀ W : Set M,
        ((Subtype.val : Set.Icc x y → M) ⁻¹' (W ∩ Set.Icc x y)) = Subtype.val ⁻¹' W :=
      fun W ↦ Set.ext fun z ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, z.2⟩⟩
    exact not_exists_definable₁_open_partition_Icc (L := L) hxy
      ⟨A ∩ Set.Icc x y, B ∩ Set.Icc x y,
        hAdef.inter (definable₁_Icc (mem_univ x) (mem_univ y)),
        hBdef.inter (definable₁_Icc (mem_univ x) (mem_univ y)),
        inter_subset_right, inter_subset_right,
        ⟨x, hxA, left_mem_Icc.mpr hxy⟩,
        ⟨y, (hsubAB (right_mem_Icc.mpr hxy)).resolve_left hy_notA, right_mem_Icc.mpr hxy⟩,
        hAB.mono inter_subset_left inter_subset_left,
        by rw [← union_inter_distrib_right, inter_eq_self_of_subset_right hsubAB],
        (hpre A).symm ▸ hAo.preimage continuous_subtype_val,
        (hpre B).symm ▸ hBo.preimage continuous_subtype_val⟩
  rcases (Set.Ioo u v).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact Or.inl (empty_subset _)
  · have hsame : ∀ {A B : Set M}, Set.Ioo u v ⊆ A ∪ B →
        (Set.univ : Set M).Definable₁ L A → (Set.univ : Set M).Definable₁ L B →
        IsOpen A → IsOpen B → Disjoint A B → x₀ ∈ A → Set.Ioo u v ⊆ A :=
      fun hABcov hAdef hBdef hAo hBo hAB hx₀A y hy ↦ (le_total x₀ y).elim
        (fun hle ↦ hsingle hle (fun z hz ↦ hABcov ⟨hx₀.1.trans_le hz.1, hz.2.trans_lt hy.2⟩)
          hAdef hBdef hAo hBo hAB hx₀A)
        (fun hge ↦ by by_contra hy_notA; exact hAB.le_bot ⟨hx₀A, hsingle hge
          (fun z hz ↦ Or.symm (hABcov ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx₀.2⟩))
          hBdef hAdef hBo hAo hAB.symm ((hABcov hy).resolve_left hy_notA)⟩)
    rcases hcov hx₀ with (hx₀1 | hx₀2) | hx₀3
    · exact Or.inl (hsame (B := U₂ ∪ U₃) (fun z hz ↦ by rcases hcov hz with (h | h) | h <;> tauto)
        h1 (h2.union h3) ho1 (ho2.union ho3) (hd12.union_right hd13) hx₀1)
    · exact Or.inr (Or.inl (hsame (B := U₁ ∪ U₃)
        (fun z hz ↦ by rcases hcov hz with (h | h) | h <;> tauto)
        h2 (h1.union h3) ho2 (ho1.union ho3) (hd12.symm.union_right hd23) hx₀2))
    · exact Or.inr (Or.inr (hsame (B := U₁ ∪ U₂)
        (fun z hz ↦ by rcases hcov hz with (h | h) | h <;> tauto)
        h3 (h1.union h2) ho3 (ho1.union ho2) (hd13.symm.union_right hd23.symm) hx₀3))

/-- **Pillay–Steinhorn–van den Dries Monotonicity and Piecewise Continuity Theorem.** Every unary
`M`-definable function `f` on `Set.Ioo a b` (`a < b`) admits a strictly increasing partition
`a = c 0 < ⋯ < c (k + 1) = b` into points and open cells on each of which `f` is continuous and has
a strict monotonicity regime. -/
theorem exists_strictMono_partition_Ioo_of_isDefinable₁On {f : M → M} {a b : M} (hab : a < b)
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    ∃ (k : ℕ) (c : Fin (k + 2) → M),
      StrictMono c ∧ c 0 = a ∧ c (Fin.last (k + 1)) = b ∧
        Set.Ioo a b =
          (⋃ j : Fin k, {c j.succ.castSucc}) ∪
            (⋃ i : Fin (k + 1), Set.Ioo (c i.castSucc) (c i.succ)) ∧
        ∀ i : Fin (k + 1),
          ContinuousOn f (Set.Ioo (c i.castSucc) (c i.succ)) ∧
            Set.HasStrictMonotonicityRegimeOn f (Set.Ioo (c i.castSucc) (c i.succ)) := by
  classical
  let hP_fin := finite_sdiff_local_regimes_and_cont hf
  let F : Finset M := hP_fin.toFinset
  obtain ⟨c, hc_mono, hc0, hclast, hpart, hdisjF⟩ := strictMono_extend_endpoints hab F fun x hx ↦
    (hP_fin.mem_toFinset.mp hx).elim And.left And.left
  refine ⟨F.card, c, hc_mono, hc0, hclast, hpart, fun i ↦ ?_⟩
  let J := Set.Ioo (c i.castSucc) (c i.succ)
  have hJ_ab : J ⊆ Set.Ioo a b := fun x hx ↦
    ⟨(hc0 ▸ hc_mono.monotone (Fin.zero_le i.castSucc)).trans_lt hx.1,
     hx.2.trans_le (hclast ▸ hc_mono.monotone (Fin.le_last i.succ))⟩
  have hJ_good : ∀ x ∈ J,
      x ∈ localConstLocus f a b ∪ localMonoLocus f a b ∪ localAntiLocus f a b ∧
      x ∈ localLowerContLocus f a b ∩ localUpperContLocus f a b := fun x hx ↦ by
    have hx_not : x ∉ _ := fun h ↦ Set.disjoint_left.mp (hdisjF i) hx (hP_fin.mem_toFinset.mpr h)
    exact ⟨by by_contra h1; exact hx_not (Or.inl ⟨hJ_ab hx, h1⟩),
      by by_contra h2; exact hx_not (Or.inr ⟨hJ_ab hx, h2⟩)⟩
  refine ⟨fun x hx ↦ ContinuousAt.continuousWithinAt (tendsto_order.mpr ⟨fun y₁ hy₁ ↦ ?_,
    fun y₂ hy₂ ↦ ?_⟩), ?_⟩
  · obtain ⟨p₁, hp₁, q₁, hq₁, hall⟩ := (hJ_good x hx).2.1.2 y₁ hy₁
    filter_upwards [Ioo_mem_nhds hp₁.2 hq₁.1] with z hz using hall z hz
  · obtain ⟨p₂, hp₂, q₂, hq₂, hall⟩ := (hJ_good x hx).2.2.2 y₂ hy₂
    filter_upwards [Ioo_mem_nhds hp₂.2 hq₂.1] with z hz using hall z hz
  · have ho_c : IsOpen (localConstLocus f a b) :=
      isOpen_iff_mem_nhds.mpr fun x ⟨_, p, hp, q, hq, hall⟩ ↦ by
        filter_upwards [Ioo_mem_nhds hp.2 hq.1] with z hz
        exact ⟨⟨hp.1.trans hz.1, hz.2.trans hq.2⟩, p, ⟨hp.1, hz.1⟩, q, ⟨hz.2, hq.2⟩,
          fun y hy ↦ (hall y hy).trans (hall z hz).symm⟩
    have ho_i : IsOpen (localMonoLocus f a b) :=
      isOpen_iff_mem_nhds.mpr fun x ⟨_, p, hp, q, hq, hall⟩ ↦ by
        filter_upwards [Ioo_mem_nhds hp.2 hq.1] with z hz
        exact ⟨⟨hp.1.trans hz.1, hz.2.trans hq.2⟩, p, ⟨hp.1, hz.1⟩, q, ⟨hz.2, hq.2⟩, hall⟩
    have ho_d : IsOpen (localAntiLocus f a b) :=
      isOpen_iff_mem_nhds.mpr fun x ⟨_, p, hp, q, hq, hall⟩ ↦ by
        filter_upwards [Ioo_mem_nhds hp.2 hq.1] with z hz
        exact ⟨⟨hp.1.trans hz.1, hz.2.trans hq.2⟩, p, ⟨hp.1, hz.1⟩, q, ⟨hz.2, hq.2⟩, hall⟩
    have hd_ci : Disjoint (localConstLocus f a b) (localMonoLocus f a b) :=
      Set.disjoint_left.mpr fun x ⟨_, p₁, hp₁, q₁, hq₁, hc⟩ ⟨_, p₂, hp₂, q₂, hq₂, hi⟩ ↦
        let ⟨y, hy1, hy2⟩ := exists_between (max_lt hp₁.2 hp₂.2)
        (hi y ⟨(le_max_right p₁ p₂).trans_lt hy1, hy2.trans hq₂.1⟩ x ⟨hp₂.2, hq₂.1⟩ hy2).ne
          (hc y ⟨(le_max_left p₁ p₂).trans_lt hy1, hy2.trans hq₁.1⟩)
    have hd_cd : Disjoint (localConstLocus f a b) (localAntiLocus f a b) :=
      Set.disjoint_left.mpr fun x ⟨_, p₁, hp₁, q₁, hq₁, hc⟩ ⟨_, p₂, hp₂, q₂, hq₂, hd⟩ ↦
        let ⟨y, hy1, hy2⟩ := exists_between (max_lt hp₁.2 hp₂.2)
        (hd y ⟨(le_max_right p₁ p₂).trans_lt hy1, hy2.trans hq₂.1⟩ x ⟨hp₂.2, hq₂.1⟩ hy2).ne'
          (hc y ⟨(le_max_left p₁ p₂).trans_lt hy1, hy2.trans hq₁.1⟩)
    have hd_id : Disjoint (localMonoLocus f a b) (localAntiLocus f a b) :=
      Set.disjoint_left.mpr fun x ⟨_, p₁, hp₁, q₁, hq₁, hi⟩ ⟨_, p₂, hp₂, q₂, hq₂, hd⟩ ↦
        let ⟨y, hy1, hy2⟩ := exists_between (max_lt hp₁.2 hp₂.2)
        lt_irrefl (f y) ((hi y ⟨(le_max_left p₁ p₂).trans_lt hy1, hy2.trans hq₁.1⟩
          x ⟨hp₁.2, hq₁.1⟩ hy2).trans
          (hd y ⟨(le_max_right p₁ p₂).trans_lt hy1, hy2.trans hq₂.1⟩ x ⟨hp₂.2, hq₂.1⟩ hy2))
    have hf_J := hf.mono (definable₁_Ioo (mem_univ (c i.castSucc)) (mem_univ (c i.succ))) hJ_ab
    rcases subset_single_open_definable₁_of_cover_Ioo (definable₁_setOf_local_const hf)
        (definable₁_setOf_local_strictMono hf) (definable₁_setOf_local_strictAnti hf)
        ho_c ho_i ho_d hd_ci hd_cd hd_id (fun x hx ↦ (hJ_good x hx).1) with
      hJc | hJi | hJd
    · obtain ⟨x₀, hx₀⟩ := exists_between (hc_mono (Fin.castSucc_lt_succ (i := i)))
      refine .const (f x₀) fun z hz ↦ ?_
      let E_eq := {w : M | w ∈ J ∧ f w = f x₀}
      let E_ne := {w : M | w ∈ J ∧ f w ≠ f x₀}
      have hE_eq_def : (Set.univ : Set M).Definable₁ L E_eq := hf_J.fiber (mem_univ (f x₀))
      have hE_ne_def : (Set.univ : Set M).Definable₁ L E_ne :=
        (show E_ne = J \ E_eq by ext w; simp [E_ne, E_eq]) ▸ hf_J.1.sdiff hE_eq_def
      have ho_eq : IsOpen E_eq := isOpen_iff_mem_nhds.mpr fun w hw ↦ by
        obtain ⟨_, p, hp, q, hq, hall⟩ := hJc hw.1
        filter_upwards [Ioo_mem_nhds (max_lt hw.1.1 hp.2) (lt_min hw.1.2 hq.1)] with y hy
        exact ⟨⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩,
          (hall y ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩).trans hw.2⟩
      have ho_ne : IsOpen E_ne := isOpen_iff_mem_nhds.mpr fun w hw ↦ by
        obtain ⟨_, p, hp, q, hq, hall⟩ := hJc hw.1
        filter_upwards [Ioo_mem_nhds (max_lt hw.1.1 hp.2) (lt_min hw.1.2 hq.1)] with y hy
        exact ⟨⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩, fun hfy ↦ hw.2
          ((hall y ⟨(le_max_right _ _).trans_lt hy.1,
            hy.2.trans_le (min_le_right _ _)⟩).symm.trans hfy)⟩
      have hemp_def : (Set.univ : Set M).Definable₁ L ∅ := definable_empty
      rcases subset_single_open_definable₁_of_cover_Ioo hE_eq_def hE_ne_def hemp_def
          ho_eq ho_ne isOpen_empty (Set.disjoint_left.mpr fun _ hw1 hw2 ↦ hw2.2 hw1.2)
          (disjoint_empty _) (disjoint_empty _)
          (fun w hw ↦ by by_cases h : f w = f x₀ <;>
            [exact Or.inl (Or.inl ⟨hw, h⟩); exact Or.inl (Or.inr ⟨hw, h⟩)]) with h1 | h2 | h3
      exacts [(h1 hz).2, False.elim ((h2 hx₀).2 rfl), False.elim (h3 hx₀)]
    · exact .strictMonoOn <| strictMonoOn_Ioo_of_local_lt hf_J
        (fun x hx ↦ let ⟨_, p, hp, _, hq, hall⟩ := hJi hx
          ⟨p, hp.2, fun y hy _ ↦ hall y ⟨hy.1, hy.2.trans hq.1⟩ x ⟨hp.2, hq.1⟩ hy.2⟩)
        (fun x hx ↦ let ⟨_, _, hp, q, hq, hall⟩ := hJi hx
          ⟨q, hq.1, fun y hy _ ↦ hall x ⟨hp.2, hq.1⟩ y ⟨hp.2.trans hy.1, hy.2⟩ hy.1⟩)
    · exact .strictAntiOn <| strictAntiOn_Ioo_of_local_gt hf_J
        (fun x hx ↦ let ⟨_, p, hp, _, hq, hall⟩ := hJd hx
          ⟨p, hp.2, fun y hy _ ↦ hall y ⟨hy.1, hy.2.trans hq.1⟩ x ⟨hp.2, hq.1⟩ hy.2⟩)
        (fun x hx ↦ let ⟨_, _, hp, q, hq, hall⟩ := hJd hx
          ⟨q, hq.1, fun y hy _ ↦ hall x ⟨hp.2, hq.1⟩ y ⟨hp.2.trans hy.1, hy.2⟩ hy.1⟩)

/-- **Existence of right-hand limits.** If `f` is unary `M`-definable on `Set.Ioo a b` and bounded
below and above on `Set.Ioo a a'` (`a' ∈ Set.Ioc a b`), then `f` has a right-hand limit at `a`. -/
theorem exists_tendsto_nhdsWithin_Ioi_of_isDefinable₁On {f : M → M} {a b a' : M}
    (ha' : a' ∈ Set.Ioc a b) (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b))
    (hbelow : BddBelow (f '' Set.Ioo a a')) (habove : BddAbove (f '' Set.Ioo a a')) :
    ∃ l : M, Filter.Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds l) := by
  have hf_aa' := hf.mono (definable₁_Ioo (mem_univ a) (mem_univ a'))
    fun x hx ↦ ⟨hx.1, hx.2.trans_le ha'.2⟩
  obtain ⟨k, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    exists_strictMono_partition_Ioo_of_isDefinable₁On ha'.1 hf_aa'
  let c₁ := c (Fin.succ 0)
  have hac₁ : a < c₁ := by
    have hlt := hc_mono (Fin.castSucc_lt_succ (i := (0 : Fin (k + 1))))
    rwa [Fin.castSucc_zero, hc0] at hlt
  have hsub_c₁ : Set.Ioo a c₁ ⊆ Set.Ioo a a' :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_le (hclast ▸ hc_mono.monotone (Fin.le_last (Fin.succ 0)))⟩
  have hreg : Set.HasStrictMonotonicityRegimeOn f (Set.Ioo a c₁) := by
    simpa only [Fin.castSucc_zero, hc0] using (hcells 0).2
  obtain ⟨x₀, hx₀⟩ := exists_between hac₁
  have himg_def := hf_aa'.image (definable₁_Ioo (mem_univ a) (mem_univ c₁)) hsub_c₁
  rcases hreg with ⟨l, hl⟩ | hmono | hanti
  · refine ⟨l, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hac₁] with x hx using (hl x hx).symm
  · obtain ⟨l, hlGLB⟩ := exists_isGLB_of_definable₁ himg_def ⟨f x₀, x₀, hx₀, rfl⟩
      (hbelow.mono (Set.image_mono hsub_c₁))
    exact ⟨l, tendsto_nhdsWithin_Ioi_of_strictMonoOn_isGLB hac₁ hmono hlGLB⟩
  · obtain ⟨l, hlLUB⟩ := exists_isLUB_of_definable₁ himg_def ⟨f x₀, x₀, hx₀, rfl⟩
      (habove.mono (Set.image_mono hsub_c₁))
    refine ⟨l, tendsto_nhdsWithin_Ioi_of_strictMonoOn_isGLB (N := Mᵒᵈ)
      (f := fun x ↦ OrderDual.toDual (f x)) (l := OrderDual.toDual l) hac₁
      (fun _ hx _ hy hxy ↦ hanti hx hy hxy) ⟨?_, fun u hu ↦ hlLUB.2 ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hlLUB.1 ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hu ⟨x, hx, rfl⟩

/-- **Existence of left-hand limits.** If `f` is unary `M`-definable on `Set.Ioo a b` and bounded
below and above on `Set.Ioo b' b` (`b' ∈ Set.Ico a b`), then `f` has a left-hand limit at `b`. -/
theorem exists_tendsto_nhdsWithin_Iio_of_isDefinable₁On {f : M → M} {a b b' : M}
    (hb' : b' ∈ Set.Ico a b) (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b))
    (hbelow : BddBelow (f '' Set.Ioo b' b)) (habove : BddAbove (f '' Set.Ioo b' b)) :
    ∃ l : M, Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds l) := by
  have hf_b'b := hf.mono (definable₁_Ioo (mem_univ b') (mem_univ b))
    fun x hx ↦ ⟨hb'.1.trans_lt hx.1, hx.2⟩
  obtain ⟨k, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    exists_strictMono_partition_Ioo_of_isDefinable₁On hb'.2 hf_b'b
  let i_last : Fin (k + 1) := Fin.last k
  let c_k := c i_last.castSucc
  have hsucc_last : i_last.succ = Fin.last (k + 1) := Fin.ext (by simp [i_last])
  have hckb : c_k < b := by
    have hlt := hc_mono (Fin.castSucc_lt_succ (i := i_last)); rwa [hsucc_last, hclast] at hlt
  have hsub_ck : Set.Ioo c_k b ⊆ Set.Ioo b' b :=
    fun x hx ↦ ⟨(hc0 ▸ hc_mono.monotone (Fin.zero_le i_last.castSucc)).trans_lt hx.1, hx.2⟩
  have hreg : Set.HasStrictMonotonicityRegimeOn f (Set.Ioo c_k b) := by
    have hl := (hcells i_last).2; rwa [hsucc_last, hclast] at hl
  obtain ⟨x₀, hx₀⟩ := exists_between hckb
  have himg_def := hf_b'b.image (definable₁_Ioo (mem_univ c_k) (mem_univ b)) hsub_ck
  rcases hreg with ⟨l, hl⟩ | hmono | hanti
  · refine ⟨l, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hckb] with x hx using (hl x hx).symm
  · obtain ⟨l, hlLUB⟩ := exists_isLUB_of_definable₁ himg_def ⟨f x₀, x₀, hx₀, rfl⟩
      (habove.mono (Set.image_mono hsub_ck))
    exact ⟨l, tendsto_nhdsWithin_Iio_of_strictMonoOn_isLUB hckb hmono hlLUB⟩
  · obtain ⟨l, hlGLB⟩ := exists_isGLB_of_definable₁ himg_def ⟨f x₀, x₀, hx₀, rfl⟩
      (hbelow.mono (Set.image_mono hsub_ck))
    refine ⟨l, tendsto_nhdsWithin_Iio_of_strictMonoOn_isLUB (N := Mᵒᵈ)
      (f := fun x ↦ OrderDual.toDual (f x)) (l := OrderDual.toDual l) hckb
      (fun _ hx _ hy hxy ↦ hanti hx hy hxy) ⟨?_, fun u hu ↦ hlGLB.2 ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hlGLB.1 ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hu ⟨x, hx, rfl⟩

end GlobalMonotonicityTheorem

end FirstOrder.Language

namespace TauCeti

open FirstOrder FirstOrder.Language Set

section RealClosedSemialgebraic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Every unary semialgebraic subset `s ⊆ Unit → R` over a real closed field `R` pushes forward
under evaluation `v ↦ v ()` to a finite union of points and open intervals in `R`. -/
theorem IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_image_unit
    {s : Set (Unit → R)} (hs : IsSemialgebraic s) :
    ((fun v : Unit → R ↦ v ()) '' s).IsFiniteUnionOfPointsAndIntervals := by
  convert (hs.preimage_comp (fun _ : Unit ↦ (0 : Fin 1))).isFiniteUnionOfPointsAndIntervals_fin_one
    using 1
  ext x; simp only [mem_image, mem_ofPred_eq, mem_preimage]
  exact ⟨fun ⟨v, hv, hvx⟩ ↦ by convert hv; ext ⟨⟩; exact hvx.symm,
    fun hx ↦ ⟨fun _ ↦ x, hx, rfl⟩⟩

/-- Every unary semialgebraic subset `s ⊆ Fin 1 → R` over a real closed field `R` pushes forward
under evaluation `v ↦ v 0` to a finite union of points and open intervals in `R`. -/
theorem IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_image_fin_one
    {s : Set (Fin 1 → R)} (hs : IsSemialgebraic s) :
    ((fun v : Fin 1 → R ↦ v 0) '' s).IsFiniteUnionOfPointsAndIntervals := by
  convert hs.isFiniteUnionOfPointsAndIntervals_fin_one using 1
  ext x; simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hvx⟩ ↦ by convert hv; ext i; fin_cases i; exact hvx.symm,
    fun hx ↦ ⟨![x], hx, rfl⟩⟩

/-- **Bridge between `TauCeti.IsSemialgebraicOn` and `FirstOrder.Language.IsDefinableOn` in the
language of rings.** Over a real closed field with semialgebraic projection closure, a map is
semialgebraic on `D` if and only if it is `R`-definable on `D` in `Language.ring`. -/
theorem isSemialgebraicOn_iff_isDefinableOn_ring [HasSemialgebraicProjections R]
    [Ring.CompatibleRing R] {σ τ : Type*} {f : (σ → R) → (τ → R)} {D : Set (σ → R)} :
    IsSemialgebraicOn f D ↔ Language.ring.IsDefinableOn Set.univ f D := by
  rw [isSemialgebraicOn_def, isDefinableOn_iff, isSemialgebraic_iff_definable_ring,
    isSemialgebraic_iff_definable_ring]

end RealClosedSemialgebraic

section OrderedRingSemialgebraic

/-- **Bridge between `TauCeti.IsSemialgebraicOn` and `FirstOrder.Language.IsDefinableOn` in the
language of ordered rings.** Over a linearly ordered commutative ring with semialgebraic projection
closure, a map is semialgebraic on `D` if and only if it is `R`-definable on `D` in
`Language.ring.sum Language.order`. -/
theorem isSemialgebraicOn_iff_isDefinableOn_orderedRing
    {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]
    [HasSemialgebraicProjections R] [Ring.CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] {σ τ : Type*}
    {f : (σ → R) → (τ → R)} {D : Set (σ → R)} :
    IsSemialgebraicOn f D ↔ (Language.ring.sum Language.order).IsDefinableOn Set.univ f D := by
  rw [isSemialgebraicOn_def, isDefinableOn_iff, isSemialgebraic_iff_definable,
    isSemialgebraic_iff_definable]

end OrderedRingSemialgebraic

end TauCeti

namespace Real

/-- Exact characterization of the global zero locus of `Real.sin` as `π ℤ`. -/
theorem setOf_sin_eq_zero :
    {x : ℝ | Real.sin x = 0} = Set.range (fun k : ℤ ↦ (k : ℝ) * Real.pi) := by
  ext x
  simp [Real.sin_eq_zero_iff]

/-- The global zero locus `{x : ℝ | Real.sin x = 0} = π ℤ` is infinite. -/
theorem infinite_setOf_sin_eq_zero : ({x : ℝ | Real.sin x = 0}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ ↦ (k : ℝ) * Real.pi) ?_ ?_
  · intro m n hmn
    exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmn)
  · intro k
    exact Real.sin_eq_zero_iff.mpr ⟨k, rfl⟩

/-- The trigonometric zero locus `{x : ℝ | Real.sin x = 0}` is not a finite union of points and
open intervals or rays in `ℝ`. -/
theorem not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero :
    ¬ {x : ℝ | Real.sin x = 0}.IsFiniteUnionOfPointsAndIntervals := by
  intro hfin
  obtain ⟨u, v, huv, hsub⟩ :=
    hfin.infinite_iff_exists_Ioo_subset.mp infinite_setOf_sin_eq_zero
  obtain ⟨x, hx⟩ := exists_between huv
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (hsub hx)
  obtain ⟨y, huy, hyx⟩ := exists_between hx.1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsub ⟨huy, hyx.trans hx.2⟩)
  have hkm : (k : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right (by linarith) Real.pi_pos.le
  have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_lt.mp hkm)
  let q : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  have hyq : y < q := by rw [← hk]; exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  have hqx : q < x := by rw [← hm]; exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  obtain ⟨r, hr⟩ := Real.sin_eq_zero_iff.mp (hsub ⟨huy.trans hyq, hqx.trans hx.2⟩)
  have hreq : (r : ℝ) = (k : ℝ) + 1 / 2 := mul_right_cancel₀ Real.pi_ne_zero hr
  have h2z : 2 * r = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * r : ℝ) = 2 * (k : ℝ) + 1)
  omega

end Real

namespace FirstOrder.Language

open FirstOrder Structure Set TauCeti

section RealClosedOMinimality

/-- **Tarski–Seidenberg o-minimality in the language of rings.** Every real closed field with
semialgebraic projection closure is o-minimal in `FirstOrder.Language.ring`. -/
instance instIsOMinimalRing (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [HasSemialgebraicProjections R] [Ring.CompatibleRing R] :
    Language.ring.IsOMinimal R :=
  isOMinimal_ring_of_isRealClosed R

/-- **Tarski–Seidenberg o-minimality in the language of ordered rings.** Every real closed field
with semialgebraic projection closure is o-minimal in `Language.ring.sum Language.order`. -/
instance instIsOMinimalOrderedRing (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [HasSemialgebraicProjections R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R] :
    (Language.ring.sum Language.order).IsOMinimal R :=
  isOMinimal_orderedRing_of_isRealClosed R

/-- Structure on `ℝ` in `FirstOrder.Language.orderWithUnaryPred` interpreting `≤` as the standard
order and the unary predicate symbol as `{x : ℝ | Real.sin x = 0}`. -/
@[instance_reducible]
def realOrderSinZeroStructure : orderWithUnaryPred.Structure ℝ where
  RelMap
    | .le, x => x 0 ≤ x 1
    | .pred, x => Real.sin (x 0) = 0

/-- Compatibility of `FirstOrder.Language.realOrderSinZeroStructure` with `≤` on `ℝ`. -/
theorem orderedStructure_realOrderSinZeroStructure :
    @OrderedStructure orderWithUnaryPred ℝ _ _ realOrderSinZeroStructure :=
  @OrderedStructure.mk _ _ _ _ realOrderSinZeroStructure fun _ ↦ Iff.rfl

/-- Expanding `(ℝ, ≤)` by `{x : ℝ | Real.sin x = 0}` yields a non-o-minimal ordered structure. -/
theorem not_isOMinimal_realOrderSinZero :
    ¬ @IsOMinimal orderWithUnaryPred ℝ _ realOrderSinZeroStructure := by
  let := realOrderSinZeroStructure
  intro _
  have hdef0 : (∅ : Set ℝ).Definable₁ orderWithUnaryPred {x : ℝ | Real.sin x = 0} :=
    Set.empty_definable_iff.mpr ⟨Relations.formula₁ OrderUnaryPredRel.pred (Term.var 0), rfl⟩
  exact Real.not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero
    hdef0.isFiniteUnionOfPointsAndIntervals

end RealClosedOMinimality

end FirstOrder.Language

namespace TauCeti

open FirstOrder FirstOrder.Language Set

/-- **Semialgebraic monotonicity and piecewise continuity on `ℝ`.** Every function `f : ℝ → ℝ`
whose induced coordinate map `(Unit → ℝ) → (Unit → ℝ)` is semialgebraic on
`{v | v () ∈ Set.Ioo a b}` (`a < b`) admits a finite partition of `Set.Ioo a b` into points and
open intervals on each of which `f` is continuous and has a strict monotonicity regime. -/
theorem IsSemialgebraicOn.exists_strictMono_partition_Ioo_real {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsSemialgebraicOn (fun (v : Unit → ℝ) (_ : Unit) ↦ f (v ()))
      {v : Unit → ℝ | v () ∈ Set.Ioo a b}) :
    ∃ (k : ℕ) (c : Fin (k + 2) → ℝ),
      StrictMono c ∧ c 0 = a ∧ c (Fin.last (k + 1)) = b ∧
        Set.Ioo a b =
          (⋃ j : Fin k, {c j.succ.castSucc}) ∪
            (⋃ i : Fin (k + 1), Set.Ioo (c i.castSucc) (c i.succ)) ∧
        ∀ i : Fin (k + 1),
          ContinuousOn f (Set.Ioo (c i.castSucc) (c i.succ)) ∧
            Set.HasStrictMonotonicityRegimeOn f (Set.Ioo (c i.castSucc) (c i.succ)) := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  exact exists_strictMono_partition_Ioo_of_isDefinable₁On hab
    (isDefinable₁On_iff_isDefinableOn_unit.mpr
      (isSemialgebraicOn_iff_isDefinableOn_orderedRing.mp hf))

/-- Every global semialgebraic map `(Unit → ℝ) → (Unit → ℝ)` induced by `f : ℝ → ℝ` admits a
piecewise continuous and strictly-monotone-or-constant partition on every open interval
`Set.Ioo a b` (`a < b`). -/
theorem IsSemialgebraicMap.exists_strictMono_partition_Ioo_real {f : ℝ → ℝ}
    (hf : IsSemialgebraicMap (fun (v : Unit → ℝ) (_ : Unit) ↦ f (v ())))
    {a b : ℝ} (hab : a < b) :
    ∃ (k : ℕ) (c : Fin (k + 2) → ℝ),
      StrictMono c ∧ c 0 = a ∧ c (Fin.last (k + 1)) = b ∧
        Set.Ioo a b =
          (⋃ j : Fin k, {c j.succ.castSucc}) ∪
            (⋃ i : Fin (k + 1), Set.Ioo (c i.castSucc) (c i.succ)) ∧
        ∀ i : Fin (k + 1),
          ContinuousOn f (Set.Ioo (c i.castSucc) (c i.succ)) ∧
            Set.HasStrictMonotonicityRegimeOn f (Set.Ioo (c i.castSucc) (c i.succ)) := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have hdef : (Language.ring.sum Language.order).IsDefinable₁Map Set.univ f := by
    rw [← isDefinable₁On_univ, isDefinable₁On_iff_isDefinableOn_unit]
    convert isSemialgebraicOn_iff_isDefinableOn_orderedRing.mp (isSemialgebraicOn_univ.mpr hf)
      using 1
    ext; simp
  exact exists_strictMono_partition_Ioo_of_isDefinable₁On hab
    ((isDefinable₁On_univ.mpr hdef).mono (definable₁_Ioo (mem_univ a) (mem_univ b)) (subset_univ _))

/-- **Existence of right-hand limits for bounded semialgebraic functions on `ℝ`.** -/
theorem IsSemialgebraicOn.exists_tendsto_nhdsWithin_Ioi_real {f : ℝ → ℝ} {a b a' : ℝ}
    (ha' : a' ∈ Set.Ioc a b)
    (hf : IsSemialgebraicOn (fun (v : Unit → ℝ) (_ : Unit) ↦ f (v ()))
      {v : Unit → ℝ | v () ∈ Set.Ioo a b})
    (hbelow : BddBelow (f '' Set.Ioo a a')) (habove : BddAbove (f '' Set.Ioo a a')) :
    ∃ l : ℝ, Filter.Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds l) := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  exact exists_tendsto_nhdsWithin_Ioi_of_isDefinable₁On ha'
    (isDefinable₁On_iff_isDefinableOn_unit.mpr
      (isSemialgebraicOn_iff_isDefinableOn_orderedRing.mp hf)) hbelow habove

/-- **Existence of left-hand limits for bounded semialgebraic functions on `ℝ`.** -/
theorem IsSemialgebraicOn.exists_tendsto_nhdsWithin_Iio_real {f : ℝ → ℝ} {a b b' : ℝ}
    (hb' : b' ∈ Set.Ico a b)
    (hf : IsSemialgebraicOn (fun (v : Unit → ℝ) (_ : Unit) ↦ f (v ()))
      {v : Unit → ℝ | v () ∈ Set.Ioo a b})
    (hbelow : BddBelow (f '' Set.Ioo b' b)) (habove : BddAbove (f '' Set.Ioo b' b)) :
    ∃ l : ℝ, Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds l) := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  exact exists_tendsto_nhdsWithin_Iio_of_isDefinable₁On hb'
    (isDefinable₁On_iff_isDefinableOn_unit.mpr
      (isSemialgebraicOn_iff_isDefinableOn_orderedRing.mp hf)) hbelow habove

end TauCeti
