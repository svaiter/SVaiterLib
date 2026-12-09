import Mathlib
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.EuclideanDefinable

/-!
# Dimension of definable sets in an o-minimal structure

General o-minimal geometry over an o-minimal expansion `D : Real.OMinimalStructure` of the real field
(ported PaperLib API, sets in `Fin n → ℝ`), transported to `EuclideanSpace ℝ (Fin n)` at the end.

## Definition

`dim A` (`WithBot ℕ`, `⊥` for `∅`) is Coste's dimension (*An introduction to o-minimal geometry*, §3.3): the
largest `k` such that some projection of `A` onto `k` distinct coordinates has nonempty interior
(`HasOpenShadow A k`). It needs no definability, so it is well defined and monotone for free; all the
other properties use definability, through one measure-theoretic fact:

* `volume_eq_zero_of_interior_eq_empty`: a definable set with empty interior is Lebesgue-null
  (a `C¹` cell of dimension `< n` is the image of an open subset of `ℝ^d`, `d < n`, by a `C¹` map).

## Main results

* `coe_le_dim_iff`, `dim_mono`, `dim_le_ambient`, `dim_eq_bot_iff`.
* `dim_eq_ambient_iff`: `dim A = n ↔ (interior A).Nonempty`; `dim_lt_ambient_iff_volume`: for definable
  `A`, `dim A < n ↔ volume A = 0`.
* `dim_union`, `dim_biUnion_finset`: `dim (A ∪ B) = max (dim A) (dim B)` for definable `A`, `B`.
* `dim_isSmoothCell`: a `C^k` cell (`k ≥ 1`) of type `τ` has dimension `τ.dim`; `dim_eq_sup_cells`: the
  dimension of `A` is the largest dimension of the cells of an adapted `C¹` cell decomposition (the other
  usual definition).
* `dim_le_of_subset_iUnion_image`: a set covered by countably many images of subsets of `ℝ^{d_i}`, `d_i ≤ e`,
  by maps differentiable on them, has dimension `≤ e`.
* `dim_image_le`: `dim (f '' A) ≤ dim A` for every definable map `f` (no continuity assumed);
  `dim_image_eq_of_injOn`: **invariance under definable bijections** (hence under linear isomorphisms and
  definable `C¹` diffeomorphisms); `isDefinableMap_inv`.
* `dim_closure_diff_lt`: **`dim (cl A \ A) < dim A`** for nonempty definable `A` (Coste, Thm. 3.22;
  van den Dries, *Tame topology and o-minimal structures*, Ch. 4, (1.8)); `dim_closure`.
* Euclidean versions: `dimE`, `dimE_eq_ambient_iff`, `dimE_lt_ambient_iff_volume`, `dimE_union`,
  `dimE_closure_diff_lt`, `dimE_closure`, `dimE_image_le`, `dimE_image_eq_of_injOn`.

## Proof of the frontier inequality

It differs from Coste's (fiber-dimension formula) and from lean-OMIN's formalization of it: we only use the
cell structure. With `d = dim A`, if a coordinate projection of `cl A \ A` (after permuting the coordinates,
the projection `π` on the first `d`) contained a nonempty open set `W`, take a `C¹` cell decomposition
adapted to `A`; by `cell_splitLeft_dichotomy` each cell `C ⊆ A` has either a null projection `π(C)`, or an
open projection over which `C` is closed. The frontiers of the sets `π(C)` are then null
(`interior_closure_eq_empty`), and they cover `W`.
-/

open Set MeasureTheory Filter Topology
open Real.OMinimalStructure

namespace SVaiterLib.OMinimal

variable {D : Real.OMinimalStructure}

/-! ### Coordinate projections -/

/-- The coordinate projection `x ↦ (x (σ 0), …, x (σ (k-1)))`. -/
def projCoords {n k : ℕ} (σ : Fin k → Fin n) (x : Fin n → ℝ) : Fin k → ℝ := x ∘ σ

@[simp] theorem projCoords_apply {n k : ℕ} (σ : Fin k → Fin n) (x : Fin n → ℝ) (i : Fin k) :
    projCoords σ x i = x (σ i) := rfl

/-- The coordinate projection as a continuous linear map. -/
noncomputable def projCoordsL {n k : ℕ} (σ : Fin k → Fin n) : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
  (LinearMap.funLeft ℝ ℝ σ).toContinuousLinearMap

@[simp] theorem coe_projCoordsL {n k : ℕ} (σ : Fin k → Fin n) :
    (projCoordsL σ : (Fin n → ℝ) → (Fin k → ℝ)) = projCoords σ := rfl

theorem continuous_projCoords {n k : ℕ} (σ : Fin k → Fin n) : Continuous (projCoords σ) :=
  (projCoordsL σ).continuous

/-- A coordinate projection along an injective map of coordinates is open. -/
theorem isOpenMap_projCoords {n k : ℕ} {σ : Fin k → Fin n} (hσ : σ.Injective) :
    IsOpenMap (projCoords σ) :=
  LinearMap.isOpenMap_of_finiteDimensional (LinearMap.funLeft ℝ ℝ σ)
    (LinearMap.funLeft_surjective_of_injective ℝ ℝ σ hσ)

theorem projCoords_comp {n k j : ℕ} (σ : Fin k → Fin n) (τ : Fin j → Fin k) (x : Fin n → ℝ) :
    projCoords τ (projCoords σ x) = projCoords (σ ∘ τ) x := rfl

theorem isDefinableMap_projCoords (D : Real.OMinimalStructure) {n k : ℕ} (σ : Fin k → Fin n) :
    D.IsDefinableMap univ (projCoords σ) :=
  ⟨IsDefinable.univ D n, fun j ↦ IsDefinableFun.proj (IsDefinable.univ D n) (σ j)⟩

theorem image_projCoords {n k : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A)
    (σ : Fin k → Fin n) : D.IsDefinable (projCoords σ '' A) :=
  IsDefinable.image_map (isDefinableMap_projCoords D σ) hA (subset_univ A)

/-! ### Null sets: images of lower-dimensional spaces -/

/-- The image of a subset of `ℝ^d` by a map differentiable on it is Lebesgue-null in `ℝ^k` when
`d < k`. -/
theorem volume_image_eq_zero_of_lt {d k : ℕ} (hdk : d < k) {s : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : DifferentiableOn ℝ f s) : volume (f '' s) = 0 := by
  set tr := projCoordsL (Fin.castLE hdk.le)
  set i₀ : Fin k := ⟨d, hdk⟩
  set S : Set (Fin k → ℝ) := tr ⁻¹' s ∩ {y | y i₀ = 0}
  have hF : DifferentiableOn ℝ (f ∘ tr) S :=
    hf.comp tr.differentiableOn fun y hy ↦ hy.1
  have hS : volume S = 0 := by
    let K : Submodule ℝ (Fin k → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i₀)
    have hK : K ≠ ⊤ := by
      intro h
      have : (Pi.single i₀ (1 : ℝ) : Fin k → ℝ) ∈ K := h ▸ Submodule.mem_top
      simp [K] at this
    refine measure_mono_null (fun y hy ↦ ?_) (Measure.addHaar_submodule volume K hK)
    simpa [K] using hy.2
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hF hS)
  rintro _ ⟨x, hx, rfl⟩
  set y : Fin k → ℝ := fun i ↦ if hi : (i : ℕ) < d then x ⟨i, hi⟩ else 0
  have hy : tr y = x := by
    ext i
    simp [tr, y, projCoords, i.2]
  refine ⟨y, ⟨show tr y ∈ s from hy ▸ hx, by simp [y, i₀]⟩, ?_⟩
  simp only [Function.comp_apply, hy]

/-- A `C¹` cell of dimension `< n` in `ℝ^n` is Lebesgue-null. -/
theorem volume_eq_zero_of_isSmoothCell {n k : ℕ} (hk : 1 ≤ k) {τ : CellType n}
    {C : Set (Fin n → ℝ)} (hC : D.IsSmoothCell k τ C) (hdim : τ.dim < n) : volume C = 0 := by
  obtain ⟨_, Ψ, _, hΨ, -, hinv⟩ := hC.exists_param
  refine measure_mono_null (t := Ψ '' (τ.openProj '' C))
    (fun z hz ↦ ⟨τ.openProj z, ⟨z, hz, rfl⟩, hinv z hz⟩)
    (volume_image_eq_zero_of_lt hdim (hΨ.differentiableOn ?_))
  exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)

/-- A null set has empty interior. -/
theorem interior_eq_empty_of_volume_eq_zero {n : ℕ} {A : Set (Fin n → ℝ)} (hA : volume A = 0) :
    interior A = ∅ := by
  by_contra h
  have := isOpen_interior.measure_pos volume (nonempty_iff_ne_empty.mpr h)
  exact this.ne' (measure_mono_null interior_subset hA)

/-- **A definable set with empty interior is Lebesgue-null.** -/
theorem volume_eq_zero_of_interior_eq_empty {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : D.IsDefinable A) (hint : interior A = ∅) : volume A = 0 := by
  classical
  obtain ⟨𝒟, ⟨hcell, -, hcov⟩, hadapt⟩ :=
    exists_cellPartition_smooth (D := D) (k := 1) (by norm_num) {A} (by simpa using hA)
  have hAeq : A = ⋃ C ∈ 𝒟, A ∩ C := by
    rw [← inter_iUnion₂, hcov, inter_univ]
  rw [hAeq]
  refine le_antisymm ((measure_biUnion_finset_le 𝒟 _).trans
    (le_of_eq (Finset.sum_eq_zero fun C hC ↦ ?_))) zero_le
  rcases hadapt C hC A (by simp) with hCA | hCA
  · obtain ⟨τ, hτ⟩ := hcell C hC
    rcases (τ.dim_le).lt_or_eq with hlt | heq
    · exact measure_mono_null inter_subset_right (volume_eq_zero_of_isSmoothCell le_rfl hτ hlt)
    · exfalso
      have hsub : C ⊆ interior A := interior_maximal hCA (hτ.isOpen_of_dim_eq heq)
      rw [hint] at hsub
      exact hτ.nonempty.ne_empty (subset_empty_iff.mp hsub)
  · rw [hCA.symm.inter_eq, measure_empty]

/-- For a definable set, nonempty interior is equivalent to positive Lebesgue measure. -/
theorem interior_nonempty_iff {n : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) :
    (interior A).Nonempty ↔ volume A ≠ 0 := by
  refine ⟨fun h hA0 ↦ ?_, fun h ↦ ?_⟩
  · exact h.ne_empty (interior_eq_empty_of_volume_eq_zero hA0)
  · by_contra h'
    exact h (volume_eq_zero_of_interior_eq_empty hA (not_nonempty_iff_eq_empty.mp h'))

/-! ### Dimension -/

/-- `A ⊆ ℝ^n` has a `k`-dimensional open shadow: some projection of `A` onto `k` distinct coordinates
has nonempty interior in `ℝ^k`. -/
def HasOpenShadow {n : ℕ} (A : Set (Fin n → ℝ)) (k : ℕ) : Prop :=
  ∃ σ : Fin k → Fin n, σ.Injective ∧ (interior (projCoords σ '' A)).Nonempty

open Classical in
/-- **Dimension** of `A ⊆ ℝ^n` (Coste, *An introduction to o-minimal geometry*, §3.3): the largest `k`
such that some projection of `A` onto `k` coordinates has nonempty interior; `⊥` for the empty set. -/
noncomputable def dim {n : ℕ} (A : Set (Fin n → ℝ)) : WithBot ℕ :=
  if A.Nonempty then (Nat.findGreatest (HasOpenShadow A) n : WithBot ℕ) else ⊥

theorem HasOpenShadow.le {n k : ℕ} {A : Set (Fin n → ℝ)} (h : HasOpenShadow A k) : k ≤ n := by
  obtain ⟨σ, hσ, -⟩ := h
  simpa using Fintype.card_le_of_injective σ hσ

theorem HasOpenShadow.nonempty {n k : ℕ} {A : Set (Fin n → ℝ)} (h : HasOpenShadow A k) :
    A.Nonempty := by
  obtain ⟨σ, -, x, hx⟩ := h
  obtain ⟨y, hy, -⟩ := interior_subset hx
  exact ⟨y, hy⟩

theorem hasOpenShadow_zero {n : ℕ} {A : Set (Fin n → ℝ)} : HasOpenShadow A 0 ↔ A.Nonempty := by
  refine ⟨HasOpenShadow.nonempty, fun ⟨x, hx⟩ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩⟩
  have : projCoords Fin.elim0 '' A = univ :=
    eq_univ_of_forall fun y ↦ ⟨x, hx, funext fun i ↦ i.elim0⟩
  simp [this]

theorem HasOpenShadow.mono {n k : ℕ} {A B : Set (Fin n → ℝ)} (h : HasOpenShadow A k)
    (hAB : A ⊆ B) : HasOpenShadow B k := by
  obtain ⟨σ, hσ, hint⟩ := h
  exact ⟨σ, hσ, hint.mono (interior_mono (image_mono hAB))⟩

theorem HasOpenShadow.comp {n k j : ℕ} {A : Set (Fin n → ℝ)} (h : HasOpenShadow A k)
    {τ : Fin j → Fin k} (hτ : τ.Injective) : HasOpenShadow A j := by
  obtain ⟨σ, hσ, hint⟩ := h
  refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
  have himg : projCoords (σ ∘ τ) '' A = projCoords τ '' (projCoords σ '' A) := by
    rw [image_image]; rfl
  rw [himg]
  exact (hint.image _).mono ((isOpenMap_projCoords hτ).image_interior_subset _)

theorem HasOpenShadow.of_le {n k j : ℕ} {A : Set (Fin n → ℝ)} (h : HasOpenShadow A k) (hjk : j ≤ k) :
    HasOpenShadow A j :=
  h.comp (Fin.castLE_injective hjk)

theorem coe_le_dim_iff {n k : ℕ} {A : Set (Fin n → ℝ)} : (k : WithBot ℕ) ≤ dim A ↔ HasOpenShadow A k := by
  classical
  unfold dim
  split_ifs with hne
  · rw [Nat.cast_le]
    have h0 : HasOpenShadow A 0 := hasOpenShadow_zero.mpr hne
    refine ⟨fun h ↦ (Nat.findGreatest_spec (Nat.zero_le n) h0).of_le h, fun h ↦ ?_⟩
    exact Nat.le_findGreatest h.le h
  · exact ⟨fun h ↦ absurd h (WithBot.not_coe_le_bot _), fun h ↦ absurd h.nonempty hne⟩

theorem dim_lt_coe_iff {n k : ℕ} {A : Set (Fin n → ℝ)} : dim A < k ↔ ¬ HasOpenShadow A k := by
  rw [← coe_le_dim_iff, not_le]

@[simp] theorem dim_empty {n : ℕ} : dim (∅ : Set (Fin n → ℝ)) = ⊥ := by
  classical
  simp [dim]

theorem dim_eq_bot_iff {n : ℕ} {A : Set (Fin n → ℝ)} : dim A = ⊥ ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dim_empty⟩
  by_contra hA
  have : ((0 : ℕ) : WithBot ℕ) ≤ dim A :=
    coe_le_dim_iff.mpr (hasOpenShadow_zero.mpr (nonempty_iff_ne_empty.mpr hA))
  rw [h] at this
  exact WithBot.not_coe_le_bot _ this

theorem dim_le_ambient {n : ℕ} (A : Set (Fin n → ℝ)) : dim A ≤ n := by
  classical
  unfold dim
  split_ifs
  · exact Nat.cast_le.mpr (Nat.findGreatest_le n)
  · exact bot_le

theorem dim_mono {n : ℕ} {A B : Set (Fin n → ℝ)} (hAB : A ⊆ B) : dim A ≤ dim B := by
  rcases eq_or_ne (dim A) ⊥ with h | h
  · rw [h]; exact bot_le
  · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp h
    rw [← hk] at h ⊢
    exact coe_le_dim_iff.mpr ((coe_le_dim_iff.mp (le_of_eq hk)).mono hAB)

/-- Two sets have the same dimension iff they have the same open shadows. -/
theorem dim_le_dim_of_forall {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (h : ∀ k, HasOpenShadow A k → HasOpenShadow B k) : dim A ≤ dim B := by
  rcases eq_or_ne (dim A) ⊥ with hA | hA
  · rw [hA]; exact bot_le
  · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hA
    rw [← hk]
    exact coe_le_dim_iff.mpr (h k (coe_le_dim_iff.mp (le_of_eq hk)))

/-- A projection onto all `n` coordinates is a linear isomorphism. -/
theorem hasOpenShadow_ambient_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    HasOpenShadow A n ↔ (interior A).Nonempty := by
  refine ⟨fun ⟨σ, hσ, hint⟩ ↦ ?_, fun h ↦ ⟨id, Function.injective_id, ?_⟩⟩
  swap
  · rw [show projCoords (id : Fin n → Fin n) = id from rfl, image_id]
    exact h
  let e : Fin n ≃ Fin n := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  let L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv
  have hL : (L : (Fin n → ℝ) → (Fin n → ℝ)) = projCoords σ := rfl
  rw [← hL] at hint
  have h2 : interior (L '' A) = L '' interior A := (L.toHomeomorph.image_interior A).symm
  rw [h2] at hint
  exact hint.of_image

/-- `dim A = n` iff `A` has nonempty interior. -/
theorem dim_eq_ambient_iff {n : ℕ} {A : Set (Fin n → ℝ)} : dim A = n ↔ (interior A).Nonempty := by
  rw [← hasOpenShadow_ambient_iff, ← coe_le_dim_iff]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (dim_le_ambient A) h⟩

/-- `dim A < n` iff `A` has empty interior. -/
theorem dim_lt_ambient_iff {n : ℕ} {A : Set (Fin n → ℝ)} : dim A < n ↔ interior A = ∅ := by
  rw [dim_lt_coe_iff, hasOpenShadow_ambient_iff, not_nonempty_iff_eq_empty]

/-- **A definable set has dimension `< n` iff it is Lebesgue-null.** -/
theorem dim_lt_ambient_iff_volume {n : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) :
    dim A < n ↔ volume A = 0 := by
  rw [dim_lt_ambient_iff]
  exact ⟨volume_eq_zero_of_interior_eq_empty hA, interior_eq_empty_of_volume_eq_zero⟩

/-- A definable set in `ℝ^n` has dimension `n` iff it has positive Lebesgue measure. -/
theorem dim_eq_ambient_iff_volume {n : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) :
    dim A = n ↔ volume A ≠ 0 := by
  rw [dim_eq_ambient_iff, interior_nonempty_iff hA]

theorem hasOpenShadow_union {n k : ℕ} {A B : Set (Fin n → ℝ)} (hA : D.IsDefinable A)
    (hB : D.IsDefinable B) (h : HasOpenShadow (A ∪ B) k) : HasOpenShadow A k ∨ HasOpenShadow B k := by
  obtain ⟨σ, hσ, hint⟩ := h
  rw [image_union] at hint
  by_contra! hc
  have hA0 : volume (projCoords σ '' A) = 0 :=
    volume_eq_zero_of_interior_eq_empty (image_projCoords hA σ)
      (not_nonempty_iff_eq_empty.mp fun h ↦ hc.1 ⟨σ, hσ, h⟩)
  have hB0 : volume (projCoords σ '' B) = 0 :=
    volume_eq_zero_of_interior_eq_empty (image_projCoords hB σ)
      (not_nonempty_iff_eq_empty.mp fun h ↦ hc.2 ⟨σ, hσ, h⟩)
  exact hint.ne_empty (interior_eq_empty_of_volume_eq_zero (measure_union_null hA0 hB0))

/-- **Dimension of a union** of two definable sets: `dim (A ∪ B) = max (dim A) (dim B)`. -/
theorem dim_union {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : D.IsDefinable A)
    (hB : D.IsDefinable B) : dim (A ∪ B) = max (dim A) (dim B) := by
  refine le_antisymm ?_ (max_le (dim_mono subset_union_left) (dim_mono subset_union_right))
  rcases eq_or_ne (dim (A ∪ B)) ⊥ with h | h
  · rw [h]; exact bot_le
  · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp h
    rw [← hk]
    rcases hasOpenShadow_union hA hB (coe_le_dim_iff.mp (le_of_eq hk)) with h' | h'
    · exact le_max_of_le_left (coe_le_dim_iff.mpr h')
    · exact le_max_of_le_right (coe_le_dim_iff.mpr h')

/-- Dimension of a finite union of definable sets. -/
theorem dim_biUnion_finset {ι : Type*} {n : ℕ} (s : Finset ι) {A : ι → Set (Fin n → ℝ)}
    (hA : ∀ i ∈ s, D.IsDefinable (A i)) : dim (⋃ i ∈ s, A i) = s.sup fun i ↦ dim (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert,
      dim_union (hA a (Finset.mem_insert_self a s))
        (IsDefinable.biUnion_finset s fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)]

theorem dim_le_coe_iff {n e : ℕ} {A : Set (Fin n → ℝ)} : dim A ≤ e ↔ ¬ HasOpenShadow A (e + 1) := by
  refine ⟨fun h h' ↦ ?_, fun h ↦ ?_⟩
  · have := (coe_le_dim_iff.mpr h').trans h
    exact absurd (Nat.cast_le.mp this) (by omega)
  · rcases eq_or_ne (dim A) ⊥ with hb | hb
    · rw [hb]; exact bot_le
    · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hb
      rw [← hk]
      refine Nat.cast_le.mpr (not_lt.mp fun hlt ↦ h ?_)
      exact (coe_le_dim_iff.mp hk.le).of_le hlt

/-! ### Upper bounds: images of lower-dimensional sets -/

/-- `NullAbove e B`: every projection of `B` onto more than `e` coordinates is Lebesgue-null. -/
def NullAbove {n : ℕ} (e : ℕ) (B : Set (Fin n → ℝ)) : Prop :=
  ∀ k, e < k → ∀ σ : Fin k → Fin n, volume (projCoords σ '' B) = 0

theorem NullAbove.mono {n e : ℕ} {B B' : Set (Fin n → ℝ)} (h : NullAbove e B) (hB : B' ⊆ B) :
    NullAbove e B' :=
  fun k hk σ ↦ measure_mono_null (image_mono hB) (h k hk σ)

theorem NullAbove.iUnion {ι : Type*} [Countable ι] {n e : ℕ} {B : ι → Set (Fin n → ℝ)}
    (h : ∀ i, NullAbove e (B i)) : NullAbove e (⋃ i, B i) := by
  intro k hk σ
  rw [image_iUnion]
  exact measure_iUnion_null fun i ↦ h i k hk σ

theorem NullAbove.biUnion_finset {ι : Type*} (s : Finset ι) {n e : ℕ} {B : ι → Set (Fin n → ℝ)}
    (h : ∀ i ∈ s, NullAbove e (B i)) : NullAbove e (⋃ i ∈ s, B i) := by
  intro k hk σ
  simp only [image_iUnion]
  refine le_antisymm ((measure_biUnion_finset_le s _).trans
    (le_of_eq (Finset.sum_eq_zero fun i hi ↦ h i hi k hk σ))) zero_le

/-- The image of a subset of `ℝ^d`, `d ≤ e`, by a map differentiable on it. -/
theorem nullAbove_image {n d e : ℕ} (hde : d ≤ e) {s : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin n → ℝ)} (hf : DifferentiableOn ℝ f s) : NullAbove e (f '' s) := by
  intro k hk σ
  rw [image_image]
  exact volume_image_eq_zero_of_lt (hde.trans_lt hk)
    ((projCoordsL σ).differentiable.comp_differentiableOn hf)

theorem NullAbove.dim_le {n e : ℕ} {B : Set (Fin n → ℝ)} (h : NullAbove e B) : dim B ≤ e := by
  rw [dim_le_coe_iff]
  rintro ⟨σ, -, hint⟩
  exact hint.ne_empty (interior_eq_empty_of_volume_eq_zero (h (e + 1) (Nat.lt_succ_self e) σ))

/-- **Dimension of images.** A set covered by countably many images of subsets of `ℝ^{d_i}`,
`d_i ≤ e`, under maps differentiable on them has dimension `≤ e` (no definability needed). -/
theorem dim_le_of_subset_iUnion_image {ι : Type*} [Countable ι] {n e : ℕ} {A : Set (Fin n → ℝ)}
    (d : ι → ℕ) (hd : ∀ i, d i ≤ e) (s : ∀ i, Set (Fin (d i) → ℝ))
    (f : ∀ i, (Fin (d i) → ℝ) → (Fin n → ℝ)) (hf : ∀ i, DifferentiableOn ℝ (f i) (s i))
    (hA : A ⊆ ⋃ i, f i '' s i) : dim A ≤ e :=
  ((NullAbove.iUnion fun i ↦ nullAbove_image (hd i) (hf i)).mono hA).dim_le

/-! ### Dimension of cells -/

theorem _root_.Real.OMinimalStructure.CellType.coordIdx_injective :
    ∀ {n : ℕ} (τ : CellType n), τ.coordIdx.Injective
  | _, .nil => fun i ↦ i.elim0
  | _, .graph τ => (Fin.castSucc_injective _).comp τ.coordIdx_injective
  | _, .band τ => by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [CellType.coordIdx, Fin.lastCases_last, Fin.lastCases_castSucc,
          Function.comp_apply] at hij
        exact absurd hij.symm (Fin.castSucc_ne_last _)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [CellType.coordIdx, Fin.lastCases_last, Fin.lastCases_castSucc,
          Function.comp_apply] at hij
        exact absurd hij (Fin.castSucc_ne_last _)
      | cast j =>
        simp only [CellType.coordIdx, Fin.lastCases_castSucc, Function.comp_apply] at hij
        exact congrArg _ (τ.coordIdx_injective (Fin.castSucc_injective _ hij))

theorem projCoords_coordIdx {n : ℕ} (τ : CellType n) : projCoords τ.coordIdx = τ.openProj := rfl

/-- A `C^k` cell (`k ≥ 1`) of type `τ` is the image of the open set `τ.openProj '' C ⊆ ℝ^{dim τ}`
under a map differentiable on it. -/
theorem exists_differentiableOn_param {n k : ℕ} (hk : 1 ≤ k) {τ : CellType n}
    {C : Set (Fin n → ℝ)} (hC : D.IsSmoothCell k τ C) :
    ∃ Ψ : (Fin τ.dim → ℝ) → (Fin n → ℝ), DifferentiableOn ℝ Ψ (τ.openProj '' C) ∧
      Ψ '' (τ.openProj '' C) = C := by
  obtain ⟨_, Ψ, _, hΨ, hin, hinv⟩ := hC.exists_param
  refine ⟨Ψ, hΨ.differentiableOn (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)), ?_⟩
  ext z
  exact ⟨fun ⟨u, hu, hz⟩ ↦ hz ▸ (hin u hu).1, fun hz ↦ ⟨τ.openProj z, ⟨z, hz, rfl⟩, hinv z hz⟩⟩

/-- **The dimension of a `C^k` cell (`k ≥ 1`) is the number of its band coordinates.** -/
theorem dim_isSmoothCell {n k : ℕ} (hk : 1 ≤ k) {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : dim C = τ.dim := by
  refine le_antisymm ?_ (coe_le_dim_iff.mpr ⟨τ.coordIdx, τ.coordIdx_injective, ?_⟩)
  · obtain ⟨Ψ, hΨ, himg⟩ := exists_differentiableOn_param hk hC
    exact (nullAbove_image le_rfl hΨ).dim_le.trans_eq' (by rw [himg])
  · rw [projCoords_coordIdx, hC.isOpen_openProj_image.interior_eq]
    exact hC.nonempty.image _

open Classical in
/-- **Dimension via a cell decomposition**: if `𝒟` is a finite family of `C^k` cells (`k ≥ 1`) whose
members contained in `A` cover `A`, then `dim A` is the largest dimension of these cells. -/
theorem dim_eq_sup_cells {n k : ℕ} (hk : 1 ≤ k) {A : Set (Fin n → ℝ)} {𝒟 : Finset (Set (Fin n → ℝ))}
    (τ : Set (Fin n → ℝ) → CellType n) (hcell : ∀ C ∈ 𝒟, D.IsSmoothCell k (τ C) C)
    (hcov : A = ⋃ C ∈ 𝒟.filter (· ⊆ A), C) :
    dim A = (𝒟.filter (· ⊆ A)).sup fun C ↦ ((τ C).dim : WithBot ℕ) := by
  classical
  rw [hcov, dim_biUnion_finset _ fun C hC ↦ (hcell C (Finset.mem_filter.mp hC).1).isDefinable,
    ← hcov]
  refine Finset.sup_congr rfl fun C hC ↦ ?_
  exact dim_isSmoothCell hk (hcell C (Finset.mem_filter.mp hC).1)

open Classical in
/-- A cell partition adapted to `A` covers `A` by the cells contained in `A`. -/
theorem eq_biUnion_cells_of_adapted {n : ℕ} {A : Set (Fin n → ℝ)} {𝒟 : Finset (Set (Fin n → ℝ))}
    (hcov : ⋃ C ∈ 𝒟, C = univ) (hadapt : ∀ C ∈ 𝒟, C ⊆ A ∨ Disjoint C A) :
    A = ⋃ C ∈ 𝒟.filter (· ⊆ A), C := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun C hC ↦ (Finset.mem_filter.mp hC).2)
  obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃ C ∈ 𝒟, C)
  rcases hadapt C hC with h | h
  · exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, h⟩, hxC⟩
  · exact absurd hx (disjoint_left.mp h hxC)

/-! ### Invariance under definable maps -/

/-- **Definable images do not increase dimension**: for a definable map `f` on a definable set `A`,
`dim (f '' A) ≤ dim A` (van den Dries, *Tame topology*, Ch. 4, (1.3)). The proof makes `f` `C¹` on
the cells of a `C¹` cell decomposition adapted to `A`. -/
theorem dim_image_le {n m : ℕ} {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : D.IsDefinableMap A f) : dim (f '' A) ≤ dim A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨e, he⟩ : ∃ e : ℕ, dim A = e := by
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
      (mt dim_eq_bot_iff.mp (nonempty_iff_ne_empty.mp hne))
    exact ⟨e, he.symm⟩
  rw [he]
  obtain ⟨𝒟, ⟨hcell, -, hcov⟩, hadapt, -, hfun⟩ :=
    exists_cellPartition_smooth_fin (D := D) (k := 1) (by norm_num) {A} (by simpa using hf.1)
      (fun _ : Fin m ↦ A) (fun j x ↦ f x j) hf.2
  have hA := eq_biUnion_cells_of_adapted hcov fun C hC ↦ hadapt C hC A (by simp)
  rw [hA, image_iUnion₂]
  refine (NullAbove.biUnion_finset _ fun C hC ↦ ?_).dim_le
  obtain ⟨hC𝒟, hCA⟩ := Finset.mem_filter.mp hC
  obtain ⟨τ, hτ⟩ := hcell C hC𝒟
  have hg : ∀ j : Fin m, ∃ g : (Fin τ.dim → ℝ) → ℝ, ContDiffOn ℝ 1 g (τ.openProj '' C) ∧
      ∀ x ∈ C, f x j = g (τ.openProj x) := fun j ↦ by
    obtain ⟨-, g, hg, hfg⟩ := hfun C hC𝒟 τ hτ j hCA
    exact ⟨g, by exact_mod_cast hg, hfg⟩
  choose g hg hfg using hg
  have hdimC : τ.dim ≤ e := by
    have := (dim_mono hCA).trans_eq he
    rwa [dim_isSmoothCell le_rfl hτ, Nat.cast_le] at this
  refine (nullAbove_image hdimC (f := fun u j ↦ g j u) (s := τ.openProj '' C)
    (differentiableOn_pi.mpr fun j ↦ (hg j).differentiableOn one_ne_zero)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨τ.openProj x, ⟨x, hx, rfl⟩, funext fun j ↦ (hfg j x hx).symm⟩

/-- The inverse of a definable bijection is definable. -/
theorem isDefinableMap_inv {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)} {g : (Fin m → ℝ) → (Fin n → ℝ)}
    (hf : D.IsDefinableMap A f) (hinj : InjOn f A) (hg : ∀ y ∈ B, g y ∈ A ∧ f (g y) = y)
    (hB : f '' A = B) : D.IsDefinableMap B g := by
  rw [isDefinableMap_iff_graph] at hf ⊢
  have huniv := IsDefinable.univ D (m + n)
  have hswap := IsDefinableMap.append (IsDefinableMap.splitRight huniv)
    (IsDefinableMap.splitLeft huniv)
  refine (hf.preimage_map hswap).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_univ, true_and, splitLeft_append, splitRight_append]
  set y := splitLeft z
  refine ⟨fun ⟨hxA, hyf⟩ ↦ ?_, fun ⟨hyB, hxg⟩ ↦ ⟨hxg ▸ (hg y hyB).1, hxg ▸ (hg y hyB).2.symm⟩⟩
  have hyB : y ∈ B := hB ▸ ⟨_, hxA, hyf.symm⟩
  exact ⟨hyB, hinj hxA (hg y hyB).1 (by rw [← hyf, (hg y hyB).2])⟩

/-- **Invariance of dimension under definable bijections**: if `f` is definable and injective on
the definable set `A`, then `dim (f '' A) = dim A` (no continuity assumed). -/
theorem dim_image_eq_of_injOn {n m : ℕ} {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : D.IsDefinableMap A f) (hinj : InjOn f A) : dim (f '' A) = dim A := by
  refine le_antisymm (dim_image_le hf) ?_
  let g := Function.invFunOn f A
  have hg : ∀ y ∈ f '' A, g y ∈ A ∧ f (g y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hgdef := isDefinableMap_inv hf hinj hg rfl
  have himg : g '' (f '' A) = A := by
    ext x
    refine ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ (hg y hy).1, fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, ?_⟩⟩
    exact hinj (hg _ ⟨x, hx, rfl⟩).1 hx (hg _ ⟨x, hx, rfl⟩).2
  calc dim A = dim (g '' (f '' A)) := by rw [himg]
    _ ≤ dim (f '' A) := dim_image_le hgdef

/-! ### The closure of a definable set -/

/-- The closure of a definable set with empty interior has empty interior (its complement contains
the union of the open cells of an adapted cell decomposition, whose complement is null). -/
theorem interior_closure_eq_empty {n : ℕ} {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S)
    (hint : interior S = ∅) : interior (closure S) = ∅ := by
  classical
  obtain ⟨𝒟, ⟨hcell, -, hcov⟩, hadapt⟩ :=
    exists_cellPartition_smooth (D := D) (k := 1) (by norm_num) {S} (by simpa using hS)
  choose τ hτ using hcell
  -- `O`: the union of the open cells, `N`: the union of the others.
  set O : Set (Fin n → ℝ) := ⋃ C ∈ 𝒟, ⋃ (h : C ∈ 𝒟), ⋃ (_ : (τ C h).dim = n), C
  set N : Set (Fin n → ℝ) := ⋃ C ∈ 𝒟, ⋃ (h : C ∈ 𝒟), ⋃ (_ : (τ C h).dim ≠ n), C
  have hO : IsOpen O := isOpen_biUnion fun C hC ↦ isOpen_iUnion fun h ↦ isOpen_iUnion fun hd ↦
    (hτ C h).isOpen_of_dim_eq hd
  have hN : volume N = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le 𝒟 _).trans
      (le_of_eq (Finset.sum_eq_zero fun C hC ↦ ?_))) zero_le
    refine measure_iUnion_null fun h ↦ measure_iUnion_null fun hd ↦ ?_
    exact volume_eq_zero_of_isSmoothCell le_rfl (hτ C h) (lt_of_le_of_ne (τ C h).dim_le hd)
  have hON : O ∪ N = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃ C ∈ 𝒟, C)
    by_cases hd : (τ C hC).dim = n
    · exact Or.inl (mem_iUnion₂.mpr ⟨C, hC, mem_iUnion.mpr ⟨hC, mem_iUnion.mpr ⟨hd, hxC⟩⟩⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨C, hC, mem_iUnion.mpr ⟨hC, mem_iUnion.mpr ⟨hd, hxC⟩⟩⟩)
  have hOS : Disjoint O S := by
    refine disjoint_iUnion₂_left.mpr fun C hC ↦ disjoint_iUnion_left.mpr fun h ↦
      disjoint_iUnion_left.mpr fun hd ↦ ?_
    rcases hadapt C hC S (by simp) with hCS | hCS
    · exfalso
      have := interior_maximal hCS ((hτ C h).isOpen_of_dim_eq hd)
      rw [hint] at this
      exact (hτ C h).nonempty.ne_empty (subset_empty_iff.mp this)
    · exact hCS
  have hcl : closure S ⊆ Oᶜ :=
    closure_minimal (fun x hx hxO ↦ disjoint_left.mp hOS hxO hx) hO.isClosed_compl
  have hsub : interior (closure S) ⊆ N := fun x hx ↦ by
    have hx' := hcl (interior_subset hx)
    have : x ∈ O ∪ N := hON ▸ mem_univ x
    exact this.resolve_left hx'
  have h0 : volume (interior (closure S)) = 0 := measure_mono_null hsub hN
  simpa [interior_interior] using interior_eq_empty_of_volume_eq_zero h0

theorem splitLeft_eq_projCoords {d m : ℕ} :
    (splitLeft : (Fin (d + m) → ℝ) → (Fin d → ℝ)) = projCoords (Fin.castAdd m) := rfl

theorem splitLeft_succ {d m : ℕ} (z : Fin (d + m + 1) → ℝ) :
    splitLeft (p := d) (n := m + 1) z = splitLeft (p := d) (n := m) (Fin.init z) := by
  funext i
  simp [splitLeft, Fin.init, Fin.castSucc_castAdd]

theorem continuous_init {n : ℕ} : Continuous (Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- Over a cell `B` of dimension `< d` in `ℝ^{d+m}`, the projection of anything on the first `d`
coordinates is null. -/
theorem volume_splitLeft_eq_zero_of_band {d m : ℕ} {τ : CellType (d + m)} {B : Set (Fin (d + m) → ℝ)}
    (hB : D.IsSmoothCell 1 τ B) (hdim : τ.dim < d) {C : Set (Fin (d + m + 1) → ℝ)}
    (hC : ∀ z ∈ C, Fin.init z ∈ B) : volume (splitLeft (p := d) (n := m + 1) '' C) = 0 := by
  obtain ⟨Ψ, hΨ, himg⟩ := exists_differentiableOn_param le_rfl hB
  refine measure_mono_null ?_ (volume_image_eq_zero_of_lt hdim
    ((projCoordsL (Fin.castAdd m)).differentiable.comp_differentiableOn hΨ))
  rintro _ ⟨z, hz, rfl⟩
  rw [splitLeft_succ]
  have hz' := hC z hz
  rw [← himg] at hz'
  obtain ⟨u, hu, hu'⟩ := hz'
  refine ⟨u, hu, ?_⟩
  change projCoords (Fin.castAdd m) (Ψ u) = _
  rw [hu']
  rfl

/-- **Cells of dimension `≤ d` and the projection on the first `d` coordinates.** For a `C¹` cell
`C ⊆ ℝ^{d+m}` of dimension `≤ d`, either the projection `π(C)` of `C` on the first `d` coordinates is
null, or `π(C)` is open and `C` is closed in `π⁻¹(π(C))` (then `C` is the graph of a continuous map
over `π(C)`). -/
theorem cell_splitLeft_dichotomy {d : ℕ} (m : ℕ) : ∀ {τ : CellType (d + m)}
    {C : Set (Fin (d + m) → ℝ)}, D.IsSmoothCell 1 τ C → τ.dim ≤ d →
    volume (splitLeft (p := d) (n := m) '' C) = 0 ∨
      (IsOpen (splitLeft (p := d) (n := m) '' C) ∧
        ∀ z ∈ closure C, splitLeft (p := d) (n := m) z ∈ splitLeft (p := d) (n := m) '' C →
          z ∈ C) := by
  induction m with
  | zero =>
    intro τ C hC hdim
    have hs : (splitLeft : (Fin (d + 0) → ℝ) → (Fin d → ℝ)) = id := rfl
    rw [hs, image_id]
    rcases hdim.lt_or_eq with hlt | heq
    · exact Or.inl (volume_eq_zero_of_isSmoothCell le_rfl hC hlt)
    · exact Or.inr ⟨hC.isOpen_of_dim_eq heq, fun _ _ h ↦ h⟩
  | succ m ih =>
    show ∀ {τ : CellType (d + m + 1)} {C : Set (Fin (d + m + 1) → ℝ)}, D.IsSmoothCell 1 τ C →
      τ.dim ≤ d → volume (splitLeft (p := d) (n := m + 1) '' C) = 0 ∨
        (IsOpen (splitLeft (p := d) (n := m + 1) '' C) ∧
          ∀ z ∈ closure C, splitLeft (p := d) (n := m + 1) z ∈
            splitLeft (p := d) (n := m + 1) '' C → z ∈ C)
    intro τ C hC hdim
    cases hC with
    | @graph _ τ' B f hB hf =>
      have himg : splitLeft (p := d) (n := m + 1) ''
          {z : Fin (d + m + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last _) = f (Fin.init z)} =
          splitLeft (p := d) (n := m) '' B := by
        ext u
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨Fin.init z, hz.1, (splitLeft_succ z).symm⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨Fin.snoc x (f x), ?_, by rw [splitLeft_succ, Fin.init_snoc]⟩
          have h1 : Fin.init (Fin.snoc x (f x) : Fin (d + m + 1) → ℝ) = x := Fin.init_snoc _ _
          refine ⟨?_, ?_⟩
          · rw [h1]; exact hx
          · rw [h1]; exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
      rw [himg]
      rcases ih hB hdim with h | ⟨hopen, hcl⟩
      · exact Or.inl h
      refine Or.inr ⟨hopen, fun z hz hzimg ↦ ?_⟩
      set C := {z : Fin (d + m + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last _) = f (Fin.init z)}
      have hinitC : Fin.init z ∈ closure B := by
        refine closure_mono ?_ (image_closure_subset_closure_image continuous_init ⟨z, hz, rfl⟩)
        rintro _ ⟨w, hw, rfl⟩
        exact hw.1
      have hzB : Fin.init z ∈ B := hcl _ hinitC (by rwa [← splitLeft_succ])
      refine ⟨hzB, ?_⟩
      -- `w ↦ w_last - f (init w)` is continuous within `init⁻¹ B` and vanishes on `C`.
      set h : (Fin (d + m + 1) → ℝ) → ℝ := fun w ↦ w (Fin.last _) - f (Fin.init w)
      have hcont : ContinuousWithinAt h C z := by
        have h1 : ContinuousWithinAt (fun w : Fin (d + m + 1) → ℝ ↦ f (Fin.init w)) C z :=
          (hf.continuousOn (Fin.init z) hzB).comp continuous_init.continuousWithinAt
            fun w hw ↦ hw.1
        exact (continuous_apply _).continuousWithinAt.sub h1
      have h0 : h '' C ⊆ {0} := by
        rintro _ ⟨w, hw, rfl⟩
        simp [h, hw.2]
      have := closure_mono h0 (hcont.mem_closure_image hz)
      rw [closure_singleton, mem_singleton_iff] at this
      exact sub_eq_zero.mp this
    | @bandOpen _ τ' B hB =>
      exact Or.inl (volume_splitLeft_eq_zero_of_band hB (by simp at hdim; omega) fun z hz ↦ hz)
    | @bandLower _ τ' B f hB hf =>
      exact Or.inl (volume_splitLeft_eq_zero_of_band hB (by simp at hdim; omega) fun z hz ↦ hz.1)
    | @bandUpper _ τ' B g hB hg =>
      exact Or.inl (volume_splitLeft_eq_zero_of_band hB (by simp at hdim; omega) fun z hz ↦ hz.1)
    | @bandBounded _ τ' B f g hB hf hg hfg =>
      exact Or.inl (volume_splitLeft_eq_zero_of_band hB (by simp at hdim; omega) fun z hz ↦ hz.1)

/-- Every injective `σ : Fin d → Fin (d + m)` extends to a permutation `π` with
`π (castAdd m i) = σ i`. -/
theorem exists_perm_extend {d m : ℕ} {σ : Fin d → Fin (d + m)} (hσ : σ.Injective) :
    ∃ π : Equiv.Perm (Fin (d + m)), ∀ i, π (Fin.castAdd m i) = σ i := by
  classical
  let e₁ : {x : Fin (d + m) // (x : ℕ) < d} ≃ Fin d :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun i ↦ ⟨Fin.castAdd m i, i.2⟩
      left_inv := fun x ↦ rfl
      right_inv := fun i ↦ rfl }
  let e : {x : Fin (d + m) // (x : ℕ) < d} ≃ {x // x ∈ range σ} :=
    e₁.trans (Equiv.ofInjective σ hσ)
  refine ⟨e.extendSubtype, fun i ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (Fin.castAdd m i) i.2]
  rfl

/-- **The frontier of a definable set has smaller dimension**: `dim (cl A \ A) < dim A` for a
nonempty definable `A` (Coste, *An introduction to o-minimal geometry*, Thm. 3.22; van den Dries,
*Tame topology*, Ch. 4, (1.8)).

The proof is not Coste's (which uses the fiber-dimension formula). Let `d = dim A` and suppose a
projection of `B = cl A \ A` on `d` coordinates (after a permutation, the first `d`) contains a
nonempty open set `W`. Take a `C¹` cell decomposition adapted to `A`; its cells in `A` have dimension
`≤ d`, so (`cell_splitLeft_dichotomy`) each one either has a null projection, or projects onto an open
set over which it is closed. In both cases the frontier of the projection is a null set, and `W` is
covered by these frontiers: contradiction. -/
theorem dim_closure_diff_lt {n : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) (hne : A.Nonempty) :
    dim (closure A \ A) < dim A := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, dim A = d := by
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
      (mt dim_eq_bot_iff.mp (nonempty_iff_ne_empty.mp hne))
    exact ⟨e, he.symm⟩
  rw [hd, dim_lt_coe_iff]
  rintro ⟨σ, hσ, hW⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = d + m := Nat.exists_eq_add_of_le
    (show HasOpenShadow _ d from ⟨σ, hσ, hW⟩).le
  obtain ⟨π, hπ⟩ := exists_perm_extend hσ
  -- Permute the coordinates so that `σ` becomes `Fin.castAdd m`.
  let L : (Fin (d + m) → ℝ) ≃L[ℝ] (Fin (d + m) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ π).toContinuousLinearEquiv
  have hL : (L : (Fin (d + m) → ℝ) → (Fin (d + m) → ℝ)) = projCoords π := rfl
  set A' := L '' A
  have hA' : D.IsDefinable A' := by
    show D.IsDefinable (L '' A)
    rw [hL]
    exact image_projCoords hA π
  have hsplit : ∀ x, splitLeft (p := d) (n := m) (L x) = projCoords σ x := fun x ↦ by
    funext i
    simp [hL, splitLeft, hπ]
  have hB' : closure A' \ A' = L '' (closure A \ A) := by
    rw [image_sdiff L.injective]
    congr 1
    exact (L.toHomeomorph.image_closure A).symm
  have hdimA' : dim A' ≤ d := by
    show dim (L '' A) ≤ _
    rw [← hd, hL]
    exact dim_image_le ⟨hA, fun j ↦ IsDefinableFun.proj hA (π j)⟩
  -- The open set `W`, in the projection of `cl A' \ A'` on the first `d` coordinates.
  set W := interior (projCoords σ '' (closure A \ A))
  have hWsub : W ⊆ splitLeft (p := d) (n := m) '' (closure A' \ A') := by
    rw [hB', image_image]
    simp_rw [hsplit]
    exact interior_subset
  -- A `C¹` cell decomposition adapted to `A'`.
  obtain ⟨𝒟, ⟨hcell, -, hcov⟩, hadapt⟩ :=
    exists_cellPartition_smooth (D := D) (k := 1) (by norm_num) {A'} (by simpa using hA')
  have hA'eq := eq_biUnion_cells_of_adapted hcov fun C hC ↦ hadapt C hC A' (by simp)
  set 𝒞 := 𝒟.filter (· ⊆ A')
  have hcell' : ∀ C ∈ 𝒞, ∃ τ : CellType (d + m), D.IsSmoothCell 1 τ C ∧ τ.dim ≤ d := by
    intro C hC
    obtain ⟨hC𝒟, hCA⟩ := Finset.mem_filter.mp hC
    obtain ⟨τ, hτ⟩ := hcell C hC𝒟
    refine ⟨τ, hτ, ?_⟩
    have := (dim_mono hCA).trans hdimA'
    rwa [dim_isSmoothCell le_rfl hτ, Nat.cast_le] at this
  -- The frontiers of the projections of the cells are null.
  have hK : ∀ C ∈ 𝒞, volume (frontier (splitLeft (p := d) (n := m) '' C)) = 0 := by
    intro C hC
    obtain ⟨τ, hτ, hτd⟩ := hcell' C hC
    have hdef : D.IsDefinable (splitLeft (p := d) (n := m) '' C) :=
      image_projCoords hτ.isDefinable (Fin.castAdd m)
    refine volume_eq_zero_of_interior_eq_empty hdef.frontier ?_
    rcases cell_splitLeft_dichotomy m hτ hτd with h0 | ⟨hopen, -⟩
    · exact subset_empty_iff.mp ((interior_mono frontier_subset_closure).trans
        (interior_closure_eq_empty hdef (interior_eq_empty_of_volume_eq_zero h0)).subset)
    · rw [← frontier_compl]
      exact interior_frontier hopen.isClosed_compl
  -- `W` is covered by these frontiers.
  have hcover : W ⊆ ⋃ C ∈ 𝒞, frontier (splitLeft (p := d) (n := m) '' C) := by
    intro u hu
    obtain ⟨b, ⟨hbcl, hbA⟩, rfl⟩ := hWsub hu
    have hcl : closure A' = ⋃ C ∈ 𝒞, closure C := by
      have := 𝒞.finite_toSet.closure_biUnion (fun C ↦ C)
      simp only [Finset.mem_coe] at this
      rw [← this, ← hA'eq]
    rw [hcl] at hbcl
    obtain ⟨C, hC, hbC⟩ := mem_iUnion₂.mp hbcl
    refine mem_iUnion₂.mpr ⟨C, hC, image_closure_subset_closure_image
      (continuous_projCoords (Fin.castAdd m)) ⟨b, hbC, rfl⟩, fun hint ↦ ?_⟩
    obtain ⟨τ, hτ, hτd⟩ := hcell' C hC
    rcases cell_splitLeft_dichotomy m hτ hτd with h0 | ⟨hopen, hclosed⟩
    · rw [interior_eq_empty_of_volume_eq_zero h0] at hint
      exact hint
    · rw [hopen.interior_eq] at hint
      exact hbA ((Finset.mem_filter.mp hC).2 (hclosed b hbC hint))
  have hW0 : volume W = 0 := by
    refine measure_mono_null hcover (le_antisymm ((measure_biUnion_finset_le 𝒞 _).trans
      (le_of_eq (Finset.sum_eq_zero hK))) zero_le)
  exact (isOpen_interior.measure_pos volume hW).ne' hW0

/-- **Closure does not increase the dimension** of a definable set. -/
theorem dim_closure {n : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) :
    dim (closure A) = dim A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have he : closure A = A ∪ (closure A \ A) := (union_sdiff_cancel subset_closure).symm
  rw [he, dim_union hA (hA.closure.sdiff hA), max_eq_left (dim_closure_diff_lt hA hne).le]

/-! ### Subsets of `EuclideanSpace ℝ (Fin n)` -/

/-- The **dimension** of `A ⊆ EuclideanSpace ℝ (Fin n)`: the dimension of the corresponding subset of
`Fin n → ℝ` (the identity map `WithLp.toLp 2` is a linear homeomorphism). -/
noncomputable def dimE {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : WithBot ℕ :=
  dim {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A}

/-- `WithLp.toLp 2` as a homeomorphism `(Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toLpHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm

@[simp] theorem coe_toLpHomeomorph (n : ℕ) : (toLpHomeomorph n : (Fin n → ℝ) → _) = WithLp.toLp 2 :=
  rfl

theorem dimE_mono {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) : dimE A ≤ dimE B :=
  dim_mono fun _ hx ↦ hAB hx

@[simp] theorem dimE_empty {n : ℕ} : dimE (∅ : Set (EuclideanSpace ℝ (Fin n))) = ⊥ := dim_empty

theorem dimE_eq_bot_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} : dimE A = ⊥ ↔ A = ∅ := by
  rw [dimE, dim_eq_bot_iff]
  refine ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_, fun h ↦ by simp [h]⟩
  have : y.ofLp ∈ {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} := by simpa using hy
  rw [h] at this
  exact this

theorem dimE_le_ambient {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : dimE A ≤ n := dim_le_ambient _

theorem dimE_union {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : D.IsDefinableEuclidean A)
    (hB : D.IsDefinableEuclidean B) : dimE (A ∪ B) = max (dimE A) (dimE B) :=
  dim_union hA hB

theorem preimage_toLp_interior {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    {x : Fin n → ℝ | WithLp.toLp 2 x ∈ interior A} = interior {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} :=
  (toLpHomeomorph n).preimage_interior A

theorem preimage_toLp_closure {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    {x : Fin n → ℝ | WithLp.toLp 2 x ∈ closure A} = closure {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} :=
  (toLpHomeomorph n).preimage_closure A

/-- `dim A = n` iff `A` has nonempty interior. -/
theorem dimE_eq_ambient_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    dimE A = n ↔ (interior A).Nonempty := by
  rw [dimE, dim_eq_ambient_iff, ← preimage_toLp_interior]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx⟩, fun ⟨y, hy⟩ ↦ ⟨y.ofLp, by simpa using hy⟩⟩

theorem volume_preimage_toLp {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} = volume A :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.measure_preimage_equiv A

/-- **A definable subset of `ℝ^n` has dimension `< n` iff it is Lebesgue-null.** -/
theorem dimE_lt_ambient_iff_volume {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : D.IsDefinableEuclidean A) : dimE A < n ↔ volume A = 0 := by
  rw [dimE, dim_lt_ambient_iff_volume hA, volume_preimage_toLp]

/-- **Frontier inequality** in `EuclideanSpace`: `dim (cl A \ A) < dim A` for nonempty definable `A`. -/
theorem dimE_closure_diff_lt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : D.IsDefinableEuclidean A) (hne : A.Nonempty) : dimE (closure A \ A) < dimE A := by
  have h := dim_closure_diff_lt hA (by obtain ⟨y, hy⟩ := hne; exact ⟨y.ofLp, by simpa using hy⟩)
  rw [← preimage_toLp_closure] at h
  exact h

theorem dimE_closure {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : D.IsDefinableEuclidean A) :
    dimE (closure A) = dimE A := by
  rw [dimE, preimage_toLp_closure]
  exact dim_closure hA

theorem preimage_toLp_image {n m : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    {x : Fin m → ℝ | WithLp.toLp 2 x ∈ f '' A} =
      (fun x ↦ (f (WithLp.toLp 2 x)).ofLp) '' {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x.ofLp, by simpa using hx, by simp [hxy]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, by simp⟩

/-- Definable maps do not increase the dimension. -/
theorem dimE_image_le {n m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : D.IsDefinableEuclideanMap A f) :
    dimE (f '' A) ≤ dimE A := by
  rw [dimE, preimage_toLp_image]
  exact dim_image_le hf

/-- **Invariance of dimension under definable bijections** (in `EuclideanSpace`); in particular under
linear isomorphisms and definable `C¹` diffeomorphisms. -/
theorem dimE_image_eq_of_injOn {n m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : D.IsDefinableEuclideanMap A f)
    (hinj : InjOn f A) : dimE (f '' A) = dimE A := by
  rw [dimE, preimage_toLp_image]
  refine dim_image_eq_of_injOn hf fun x hx y hy hxy ↦ ?_
  have := hinj hx hy (by simpa using congrArg (WithLp.toLp 2) hxy)
  simpa using congrArg WithLp.ofLp this

end SVaiterLib.OMinimal
