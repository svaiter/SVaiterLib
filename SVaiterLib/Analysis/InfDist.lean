import Mathlib
import SVaiterLib.Matrix.Norms

/-!
# Distance from a point to a subspace

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

Generic facts on `Metric.infDist v W` for a submodule `W` of a normed space (the shape of the criteria `IC` and
`RC` of sparse analysis regularization): the inner `min`
is attained, the outer `max` over a compact set is attained and bounded, and the function
`q ↦ infDist (M q) W` is a convex, `‖M‖`-Lipschitz seminorm-like function.

Arbitrary real normed spaces, finite-dimensional where attainment is needed.
-/

open Metric Set

namespace SVaiterLib

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `infDist v W ≤ ‖v‖` (take `u = 0`). -/
theorem infDist_submodule_le_norm (v : E) (W : Submodule ℝ E) : infDist v (W : Set E) ≤ ‖v‖ := by
  simpa using infDist_le_dist_of_mem (x := v) (W.zero_mem : (0 : E) ∈ (W : Set E))

/-- `infDist v W ≤ ‖v - u‖` for `u ∈ W`. -/
theorem infDist_submodule_le_norm_sub {v u : E} (W : Submodule ℝ E) (hu : u ∈ W) :
    infDist v (W : Set E) ≤ ‖v - u‖ := by
  simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := v) (show u ∈ (W : Set E) from hu)

/-- The distance to a fixed set is `1`-Lipschitz in the point. -/
theorem abs_infDist_sub_le (v v' : E) (W : Submodule ℝ E) :
    |infDist v (W : Set E) - infDist v' (W : Set E)| ≤ ‖v - v'‖ := by
  rw [← dist_eq_norm, abs_sub_le_iff]
  constructor
  · linarith [infDist_le_infDist_add_dist (x := v) (y := v') (s := (W : Set E))]
  · linarith [infDist_le_infDist_add_dist (x := v') (y := v) (s := (W : Set E)), dist_comm v v']

/-- Translation invariance: `infDist (v + u) W = infDist v W` for `u ∈ W`. -/
theorem infDist_add_mem (v : E) {u : E} (W : Submodule ℝ E) (hu : u ∈ W) :
    infDist (v + u) (W : Set E) = infDist v (W : Set E) := by
  have key : ∀ v u : E, u ∈ W → infDist (v + u) (W : Set E) ≤ infDist v (W : Set E) := by
    intro v u hu
    refine (le_infDist (nonempty_of_mem W.zero_mem)).2 fun w hw => ?_
    calc infDist (v + u) (W : Set E) ≤ dist (v + u) (w + u) :=
          infDist_le_dist_of_mem (W.add_mem hw hu)
      _ = dist v w := by simp [dist_eq_norm]
  refine le_antisymm (key v u hu) ?_
  simpa using key (v + u) (-u) (W.neg_mem hu)

/-- `infDist (M x) W ≤ ‖M‖ ‖x‖` for a continuous linear map `M`. -/
theorem infDist_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : E →L[ℝ] F) (x : E)
    (W : Submodule ℝ F) : infDist (M x) (W : Set F) ≤ ‖M‖ * ‖x‖ :=
  (infDist_submodule_le_norm _ W).trans (M.le_opNorm x)

end General

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The distance from a point to a subspace of a finite-dimensional space is attained:
`∃ u ∈ W, infDist v W = ‖v - u‖`. -/
theorem exists_infDist_submodule_eq (v : E) (W : Submodule ℝ E) :
    ∃ u ∈ W, infDist v (W : Set E) = ‖v - u‖ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨u, hu, h⟩ := (W.closed_of_finiteDimensional).exists_infDist_eq_dist
    (nonempty_of_mem W.zero_mem) v
  exact ⟨u, hu, by rw [h, dist_eq_norm]⟩

/-- In finite dimension, `infDist v W = 0 ↔ v ∈ W`. -/
theorem infDist_submodule_eq_zero_iff (v : E) (W : Submodule ℝ E) :
    infDist v (W : Set E) = 0 ↔ v ∈ W :=
  ((W.closed_of_finiteDimensional).mem_iff_infDist_zero (nonempty_of_mem W.zero_mem)).symm

/-- Subadditivity of the distance to a subspace. -/
theorem infDist_add_le (v w : E) (W : Submodule ℝ E) :
    infDist (v + w) (W : Set E) ≤ infDist v (W : Set E) + infDist w (W : Set E) := by
  obtain ⟨u, hu, hv⟩ := exists_infDist_submodule_eq v W
  obtain ⟨u', hu', hw⟩ := exists_infDist_submodule_eq w W
  rw [hv, hw]
  calc infDist (v + w) (W : Set E) ≤ ‖v + w - (u + u')‖ :=
        infDist_submodule_le_norm_sub W (W.add_mem hu hu')
    _ = ‖(v - u) + (w - u')‖ := by congr 1; abel
    _ ≤ ‖v - u‖ + ‖w - u'‖ := norm_add_le _ _

/-- Absolute homogeneity of the distance to a subspace. -/
theorem infDist_smul (c : ℝ) (v : E) (W : Submodule ℝ E) :
    infDist (c • v) (W : Set E) = |c| * infDist v (W : Set E) := by
  have le : ∀ (c : ℝ) (v : E), infDist (c • v) (W : Set E) ≤ |c| * infDist v (W : Set E) := by
    intro c v
    obtain ⟨u, hu, hv⟩ := exists_infDist_submodule_eq v W
    rw [hv, ← Real.norm_eq_abs, ← norm_smul, smul_sub]
    exact infDist_submodule_le_norm_sub W (W.smul_mem c hu)
  rcases eq_or_ne c 0 with rfl | hc
  · simp [infDist_submodule_eq_zero_iff]
  refine le_antisymm (le c v) ?_
  have h := le c⁻¹ (c • v)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [inv_mul_eq_div, le_div_iff₀ hc'] at h
  linarith

omit [FiniteDimensional ℝ E] in
/-- `q ↦ infDist (M q) W` is convex for a linear map `M`. -/
theorem convexOn_infDist_linearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (M : E →ₗ[ℝ] F) (W : Submodule ℝ F) :
    ConvexOn ℝ univ fun q => infDist (M q) (W : Set F) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  calc infDist (a • M x + b • M y) (W : Set F)
      ≤ infDist (a • M x) (W : Set F) + infDist (b • M y) (W : Set F) := infDist_add_le _ _ W
    _ = a * infDist (M x) (W : Set F) + b * infDist (M y) (W : Set F) := by
        rw [infDist_smul, infDist_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The outer `max` of `RC`-type quantities: for a linear map `M` and a subspace `S`,
`⨆ q ∈ S, ‖q‖ ≤ 1, infDist (M q) W` is attained (and the family is bounded above). -/
theorem exists_iSup_infDist_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (M : E →ₗ[ℝ] F) (S : Submodule ℝ E) (W : Submodule ℝ F) :
    BddAbove (range fun q : {q : E // q ∈ S ∧ ‖q‖ ≤ 1} => infDist (M q.1) (W : Set F)) ∧
    ∃ q₀ : {q : E // q ∈ S ∧ ‖q‖ ≤ 1},
      (⨆ q : {q : E // q ∈ S ∧ ‖q‖ ≤ 1}, infDist (M q.1) (W : Set F)) = infDist (M q₀.1) (W : Set F) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set K : Set E := (S : Set E) ∩ closedBall 0 1 with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 1).inter_left (S.closed_of_finiteDimensional)
  have hK0 : K.Nonempty := ⟨0, S.zero_mem, by simp⟩
  have hf : Continuous fun q => infDist (M q) (W : Set F) :=
    (continuous_infDist_pt _).comp (LinearMap.continuous_of_finiteDimensional M)
  obtain ⟨x, hxK, hx⟩ := hKc.exists_isMaxOn hK0 hf.continuousOn
  have hmem : ∀ q : {q : E // q ∈ S ∧ ‖q‖ ≤ 1}, q.1 ∈ K := fun q =>
    ⟨q.2.1, by simpa using q.2.2⟩
  have hbdd : BddAbove (range fun q : {q : E // q ∈ S ∧ ‖q‖ ≤ 1} => infDist (M q.1) (W : Set F)) := by
    refine ⟨infDist (M x) (W : Set F), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hx (hmem q)
  refine ⟨hbdd, ⟨x, hxK.1, by simpa using hxK.2⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty {q : E // q ∈ S ∧ ‖q‖ ≤ 1} := ⟨⟨0, S.zero_mem, by simp⟩⟩
    exact ciSup_le fun q => hx (hmem q)
  · exact le_ciSup hbdd ⟨x, hxK.1, by simpa using hxK.2⟩

end FiniteDim

/-! ### Matrix forms on `ι → ℝ` with the sup norm (the form used by `IC`, `RC`) -/

section Matrix

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `infDist (M x) W ≤ ‖M‖_{∞,∞} ‖x‖∞` for a matrix acting on `ι → ℝ` with the sup norm. -/
theorem infDist_mulVec_le [DecidableEq ι] (M : Matrix κ ι ℝ) (x : ι → ℝ) (W : Submodule ℝ (κ → ℝ)) :
    infDist (M *ᵥ x) (W : Set (κ → ℝ)) ≤ opNorm ⊤ ⊤ M * ‖x‖ :=
  (infDist_submodule_le_norm _ W).trans (norm_mulVec_le_opNorm_top M x)

/-- The `RC`-shaped supremum `⨆ q ∈ S, ‖q‖∞ ≤ 1, infDist (M q) W` is
bounded and attained, in `*ᵥ` form. -/
theorem exists_iSup_infDist_mulVec_eq (M : Matrix κ ι ℝ) (S : Submodule ℝ (ι → ℝ))
    (W : Submodule ℝ (κ → ℝ)) :
    BddAbove (range fun q : {q : ι → ℝ // q ∈ S ∧ ‖q‖ ≤ 1} => infDist (M *ᵥ q.1) (W : Set (κ → ℝ))) ∧
    ∃ q₀ : {q : ι → ℝ // q ∈ S ∧ ‖q‖ ≤ 1},
      (⨆ q : {q : ι → ℝ // q ∈ S ∧ ‖q‖ ≤ 1}, infDist (M *ᵥ q.1) (W : Set (κ → ℝ))) =
        infDist (M *ᵥ q₀.1) (W : Set (κ → ℝ)) :=
  exists_iSup_infDist_eq M.mulVecLin S W

/-- Each term is below the supremum (bundled form of `le_ciSup` for the `RC`-shaped supremum). -/
theorem infDist_mulVec_le_iSup (M : Matrix κ ι ℝ) (S : Submodule ℝ (ι → ℝ)) (W : Submodule ℝ (κ → ℝ))
    {q : ι → ℝ} (hq : q ∈ S) (hq1 : ‖q‖ ≤ 1) :
    infDist (M *ᵥ q) (W : Set (κ → ℝ)) ≤
      ⨆ q : {q : ι → ℝ // q ∈ S ∧ ‖q‖ ≤ 1}, infDist (M *ᵥ q.1) (W : Set (κ → ℝ)) :=
  le_ciSup (f := fun q : {q : ι → ℝ // q ∈ S ∧ ‖q‖ ≤ 1} => infDist (M *ᵥ q.1) (W : Set (κ → ℝ)))
    (exists_iSup_infDist_mulVec_eq M S W).1 ⟨q, hq, hq1⟩

/-- The `RC`-shaped supremum is nonnegative. -/
theorem iSup_infDist_mulVec_nonneg (M : Matrix κ ι ℝ) (S : Submodule ℝ (ι → ℝ))
    (W : Submodule ℝ (κ → ℝ)) :
    0 ≤ ⨆ q : {q : ι → ℝ // q ∈ S ∧ ‖q‖ ≤ 1}, infDist (M *ᵥ q.1) (W : Set (κ → ℝ)) :=
  infDist_nonneg.trans (infDist_mulVec_le_iSup M S W S.zero_mem (by simp))

/-- `q ↦ infDist (M q) W` is convex (matrix form). -/
theorem convexOn_infDist_mulVec (M : Matrix κ ι ℝ) (W : Submodule ℝ (κ → ℝ)) :
    ConvexOn ℝ univ fun q => infDist (M *ᵥ q) (W : Set (κ → ℝ)) :=
  convexOn_infDist_linearMap M.mulVecLin W

/-- Maximum principle on the cube: a convex function on `ι → ℝ` is bounded, at any `q` with
`|q i| ≤ 1` on `I` and `q = 0` off `I`, by its value at some sign vector `s ∈ {±1}^I` (zero off `I`). -/
theorem exists_sign_vertex_ge {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ univ f) (I : Finset ι) {q : ι → ℝ}
    (hq : ∀ i ∉ I, q i = 0) (hq1 : ‖q‖ ≤ 1) :
    ∃ s : ι → ℝ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧ f q ≤ f s := by
  classical
  have key : ∀ T : Finset ι, ∀ q : ι → ℝ, (∀ i ∈ T, |q i| ≤ 1) →
      ∃ s : ι → ℝ, (∀ i ∈ T, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ T, s i = q i) ∧ f q ≤ f s := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun q _ => ⟨q, by simp, by simp, le_rfl⟩
    | @insert a T haT ih =>
      intro q hq
      have hqa := hq a (Finset.mem_insert_self a T)
      rw [abs_le] at hqa
      set q₁ := Function.update q a 1
      set q₂ := Function.update q a (-1)
      have hseg : q ∈ segment ℝ q₂ q₁ := by
        refine ⟨(1 - q a) / 2, (1 + q a) / 2, by linarith, by linarith, by ring, ?_⟩
        funext i
        by_cases hi : i = a
        · subst hi; simp [q₁, q₂]; ring
        · simp [q₁, q₂, Function.update_of_ne hi]; ring
      have hmax := hf.le_max_of_mem_segment (mem_univ _) (mem_univ _) hseg
      have hT : ∀ c : ℝ, ∀ i ∈ T, |Function.update q a c i| ≤ 1 := by
        intro c i hi
        have hia : i ≠ a := fun h => haT (h ▸ hi)
        rw [Function.update_of_ne hia]
        exact hq i (Finset.mem_insert_of_mem hi)
      have finish : ∀ c : ℝ, (c = 1 ∨ c = -1) → f q ≤ f (Function.update q a c) →
          ∃ s : ι → ℝ, (∀ i ∈ insert a T, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ insert a T, s i = q i) ∧
            f q ≤ f s := by
        intro c hc hle
        obtain ⟨s, hs1, hs2, hs3⟩ := ih (Function.update q a c) (hT c)
        refine ⟨s, ?_, ?_, hle.trans hs3⟩
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hs2 i haT]; simpa using hc
          · exact hs1 i hi
        · intro i hi
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a T)
          rw [hs2 i (fun h => hi (Finset.mem_insert_of_mem h)), Function.update_of_ne hia]
      rcases le_total (f q₂) (f q₁) with h | h
      · exact finish 1 (Or.inl rfl) (hmax.trans (max_le h le_rfl))
      · exact finish (-1) (Or.inr rfl) (hmax.trans (max_le le_rfl h))
  obtain ⟨s, hs1, hs2, hs3⟩ := key I q fun i _ => (norm_le_pi_norm q i).trans hq1
  exact ⟨s, hs1, fun i hi => (hs2 i hi).trans (hq i hi), hs3⟩

/-- The `RC`-shaped supremum over the unit `ℓ∞` ball of the coordinate subspace `S` of vectors
vanishing off `I` is attained at a sign vector `s ∈ {±1}^I` (zero off `I`), since `q ↦ infDist (M q) W` is convex.
The subspace is given abstractly with `hS` (e.g. the vectors supported on a set `I`). -/
theorem exists_sign_iSup_infDist_mulVec_eq (M : Matrix κ ι ℝ) (I : Finset ι) (S : Submodule ℝ (ι → ℝ))
    (hS : ∀ q, q ∈ S ↔ ∀ i ∉ I, q i = 0) (W : Submodule ℝ (κ → ℝ)) :
    ∃ s : ι → ℝ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧
      (⨆ q : {q : ι → ℝ // q ∈ S ∧ ‖q‖ ≤ 1}, infDist (M *ᵥ q.1) (W : Set (κ → ℝ))) =
        infDist (M *ᵥ s) (W : Set (κ → ℝ)) := by
  obtain ⟨-, q₀, hq₀⟩ := exists_iSup_infDist_mulVec_eq M S W
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_sign_vertex_ge (convexOn_infDist_mulVec M W) I
    ((hS q₀.1).1 q₀.2.1) q₀.2.2
  refine ⟨s, hs1, hs2, le_antisymm (hq₀ ▸ hs3) (infDist_mulVec_le_iSup M S W ((hS s).2 hs2) ?_)⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases hi : i ∈ I
  · rcases hs1 i hi with h | h <;> simp [h]
  · simp [hs2 i hi]

end Matrix

end SVaiterLib
