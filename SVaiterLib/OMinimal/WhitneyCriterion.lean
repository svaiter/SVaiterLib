import Mathlib
import SVaiterLib.OMinimal.Whitney
import SVaiterLib.OMinimal.TangentProjection

/-!
# A first-order criterion for Whitney (a), definability of the bad set

The sequential Whitney (a) condition `WhitneyAt X Y y` (limits of tangent spaces of `X` along sequences
tending to `y` contain `T_y Y`) is equivalent to the first-order condition: for every `v ∈ T_y Y`, the
distance `‖v - P_{T_u X} v‖` tends to `0` as `u → y` in `X` (`whitneyAt_iff`). The direction `⇒` uses the
compactness of the unit ball of `E →L[ℝ] E` and the closedness of the set of orthogonal projections.

Consequently, for definable `C¹` submanifolds `X`, `Y` of `ℝⁿ` the bad set `whitneyBad X Y` is definable
(`isDefinableEuclidean_whitneyBad`), using `SVaiterLib.OMinimal.TangentProjection`.
-/

open Set Filter Topology Metric
open Real.OMinimalStructure
open SVaiterLib.Conservative hiding graphOn

namespace SVaiterLib.OMinimal

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A limit of orthogonal projections is an orthogonal projection. -/
theorem exists_eq_starProjection_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → Submodule ℝ E} {P : E →L[ℝ] E} (h : Tendsto (fun i ↦ (K i).starProjection) l (𝓝 P)) :
    ∃ 𝒯 : Submodule ℝ E, P = 𝒯.starProjection := by
  have hidem : IsIdempotentElem P := by
    have h2 : Tendsto (fun i ↦ (K i).starProjection * (K i).starProjection) l (𝓝 (P * P)) := h.mul h
    have h3 : (fun i ↦ (K i).starProjection * (K i).starProjection) =
        fun i ↦ (K i).starProjection := funext fun i ↦ (K i).isIdempotentElem_starProjection
    rw [h3] at h2
    exact tendsto_nhds_unique h2 h
  have hsa : IsSelfAdjoint P :=
    isClosed_setOfPred_isSelfAdjoint.mem_of_tendsto h
      (Eventually.of_forall fun i ↦ isSelfAdjoint_starProjection (K i))
  obtain ⟨K', hK', hP⟩ := isStarProjection_iff_eq_starProjection.mp ⟨hidem, hsa⟩
  exact ⟨K', hP⟩

/-- **First-order form of Whitney (a)**: `(X, Y)` is Whitney-(a) regular at `y` iff for every `v ∈ T_y Y`,
`‖v - P_{T_u X} v‖ → 0` as `u → y` in `X`. -/
theorem whitneyAt_iff {X Y : Set E} {y : E} :
    WhitneyAt X Y y ↔ ∀ v ∈ tangentSpace Y y, ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ X,
      ‖u - y‖ < ε → ‖v - (tangentSpace X u).starProjection v‖ < η := by
  constructor
  · intro hW
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv, η, hη, hbad⟩ := hcon
    have hε : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ by positivity
    choose u hu hud hun using fun k ↦ hbad _ (hε k)
    set P : ℕ → E →L[ℝ] E := fun k ↦ (tangentSpace X (u k)).starProjection
    have hPb : ∀ k, P k ∈ closedBall (0 : E →L[ℝ] E) 1 := fun k ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact Submodule.starProjection_norm_le _
    obtain ⟨Q, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).tendsto_subseq hPb
    obtain ⟨𝒯, rfl⟩ := exists_eq_starProjection_of_tendsto hlim
    have hulim : Tendsto u atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hud k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hT := hW (u ∘ φ) 𝒯 (fun k ↦ hu (φ k)) (hulim.comp hφ.tendsto_atTop) hlim
    have hv𝒯 : 𝒯.starProjection v = v := (Submodule.starProjection_eq_self_iff).mpr (hT hv)
    have hPv : Tendsto (fun k ↦ P (φ k) v) atTop (𝓝 (𝒯.starProjection v)) :=
      ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp hlim
    rw [hv𝒯] at hPv
    have hn : Tendsto (fun k ↦ ‖v - P (φ k) v‖) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := v)).sub hPv
      rw [sub_self] at this
      simpa using this.norm
    obtain ⟨k, hk⟩ := (hn.eventually (gt_mem_nhds hη)).exists
    exact absurd (hun (φ k)) (not_le.mpr hk)
  · intro h u 𝒯 hu hlim hP v hv
    have hPv : Tendsto (fun k ↦ (tangentSpace X (u k)).starProjection v) atTop
        (𝓝 (𝒯.starProjection v)) :=
      ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp hP
    have hPv' : Tendsto (fun k ↦ (tangentSpace X (u k)).starProjection v) atTop (𝓝 v) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨ε, hε, hεu⟩ := h v hv η hη
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 := hεu (u k) (hu k) (by rw [← dist_eq_norm]; exact hN k hk)
      rw [dist_zero_right, norm_norm, ← norm_neg, neg_sub]
      exact h1
    have := tendsto_nhds_unique hPv hPv'
    exact (Submodule.starProjection_eq_self_iff).mp this

end General

/-! ### Definability of the bad set -/

section Definability

variable {S : Real.OMinimalStructure} {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem mem_whitneyBad_iff {X Y : Set (𝔼 n)} (y : 𝔼 n) :
    y ∈ whitneyBad X Y ↔ y ∈ Y ∧ ∃ v, (y ∈ Y ∧ v ∈ tangentSpace Y y) ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ε : ℝ, 0 < ε → ∃ u, u ∈ X ∧ ‖u - y‖ < ε ∧ η ≤ ‖v - tangentProj X u v‖ := by
  rw [whitneyBad, mem_ofPred_eq, whitneyAt_iff]
  constructor
  · rintro ⟨hy, h⟩
    push Not at h
    obtain ⟨v, hv, η, hη, h⟩ := h
    refine ⟨hy, v, ⟨hy, hv⟩, η, hη, fun ε hε ↦ ?_⟩
    obtain ⟨u, hu, hud, hun⟩ := h ε hε
    exact ⟨u, hu, hud, by rwa [tangentProj_of_mem hu]⟩
  · rintro ⟨hy, v, ⟨-, hv⟩, η, hη, h⟩
    refine ⟨hy, fun hall ↦ ?_⟩
    obtain ⟨ε, hε, hεu⟩ := hall v hv η hη
    obtain ⟨u, hu, hud, hun⟩ := h ε hε
    have := hεu u hu hud
    rw [tangentProj_of_mem hu] at hun
    exact absurd this (not_lt.mpr hun)

/-- **Definability of the Whitney bad set.** For definable `C¹` submanifolds `X`, `Y` of `ℝⁿ`, the set of
points of `Y` where `(X, Y)` is not Whitney-(a) regular is definable. -/
theorem isDefinableEuclidean_whitneyBad {X Y : Set (𝔼 n)} (hXd : S.IsDefinableEuclidean X)
    (hYd : S.IsDefinableEuclidean Y) (hX : IsSubmanifold 1 X) (hY : IsSubmanifold 1 Y) :
    S.IsDefinableEuclidean (whitneyBad X Y) := by
  have hXd' : IsDefinableIn S X := hXd
  have hYd' : IsDefinableIn S Y := hYd
  have h : DefSet S {z : Fin n → ℝ | WithLp.toLp 2 z ∈ Y ∧ ∃ v : 𝔼 n,
      (WithLp.toLp 2 z ∈ Y ∧ v ∈ tangentSpace Y (WithLp.toLp 2 z)) ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ε : ℝ, 0 < ε → ∃ u : 𝔼 n, u ∈ X ∧ ‖u - WithLp.toLp 2 z‖ < ε ∧
        η ≤ ‖v - tangentProj X u v‖} := by
    refine defSet_and (hYd'.defSet DefMap.id) (defSet_exists_vec (defSet_and
      (defSet_mem_tangentSpace hY hYd' (DefMap.var Sum.inl) (DefMap.var Sum.inr)) ?_))
    refine defSet_exists_real (defSet_and (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
    refine defSet_forall_real (defSet_imp (DefSet.lt_fun (DefFun.const 0) (DefFun.proj _)) ?_)
    refine defSet_exists_vec (defSet_and (hXd'.defSet (DefMap.var Sum.inr)) ?_)
    refine defSet_and (DefSet.lt_fun ?_ (DefFun.proj _)) (DefSet.le_fun (DefFun.proj _) ?_)
    · exact (defFun_norm ((DefMap.var Sum.inr).sub
        (DefMap.var (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl)))).congr fun w ↦ by
          simp [Function.comp_def]
    · have hP := defMap_tangentProj (α := (((Fin n ⊕ Fin n) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin n) hX hXd' (DefMap.var (S := S) Sum.inr)
        (DefMap.var (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr))
      exact (defFun_norm ((DefMap.var (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)).sub hP)).congr
        fun w ↦ by simp [Function.comp_def]
  refine (defSet_iff_isDefinable.mp h).of_eq ?_
  ext z
  simp only [mem_ofPred_eq]
  exact (mem_whitneyBad_iff _).symm

end Definability

end SVaiterLib.OMinimal
