/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/Conic/ProperCone.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/Conic/ProperCone.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Regular Cones, Polar Cones, and Moreau Orthogonal Decomposition

This module develops the geometric, topological, and Hilbert-space duality theory of proper convex
cones (`ProperCone`):

1. **Salience, solidity, and regularity**: `ProperCone.IsSalient`, `ProperCone.IsSolid`, and
   `ProperCone.IsRegular`, with `z = u - w` interior decompositions and full linear span.
2. **Self-duality, strict pairing, and $L^2$ direct products**: `ProperCone.IsSelfDual`, strict
   positivity `0 < inner ℝ x y` for `x ∈ interior K` and nonzero `y ∈ innerDual K`, and
   `ProperCone.prodLp` in `WithLp 2 (E × F)`.
3. **Finite-dimensional cone duality**: coercive positivity on `innerDual K`, dual characterization
   of `interior K`, and salience–solidity duality between `K` and `innerDual K`.
4. **Polar cone and Moreau's orthogonal decomposition**: `ProperCone.polar`, `ProperCone.proj`, cone
   complementarity, `1`-Lipschitz continuity, and `z = K.proj z + K.polar.proj z`.
5. **Orthant and planar separation witnesses**: `ProperCone.nonnegOrthant n`, alongside
   `ProperCone.planarHalfspace` and its inner dual `ProperCone.planarRay` in `ℝ²`.

## Main declarations

- `ProperCone.IsSalient`, `ProperCone.IsSolid`, `ProperCone.IsRegular`, `ProperCone.IsSelfDual`,
  `ProperCone.prodLp`, `ProperCone.polar`, `ProperCone.proj`, `ProperCone.nonnegOrthant`,
  `ProperCone.planarHalfspace`, `ProperCone.planarRay`.
- `ProperCone.mem_interior_iff_forall_innerDual_pos`, `ProperCone.isSolid_innerDual_iff_isSalient`,
  `ProperCone.isSalient_innerDual_iff_isSolid`, `ProperCone.isRegular_innerDual_iff`.
- `ProperCone.eq_proj_iff`, `ProperCone.add_polar_proj_eq_self`,
  `ProperCone.eq_proj_and_polar_proj_iff`, `ProperCone.nonnegOrthant_proj_apply`.
-/

@[expose] public section

open scoped Pointwise

namespace ProperCone

/-! ### Salience, solidity, and regularity -/

section Salient
variable {R E F : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [Module R F]

/-- A proper cone `K` is *salient* if `x ∈ K` and `-x ∈ K` imply `x = 0`. -/
def IsSalient (K : ProperCone R E) : Prop := ∀ ⦃x : E⦄, x ∈ K → -x ∈ K → x = 0

/-- Definitional equality for `ProperCone.IsSalient`. -/
lemma isSalient_def (K : ProperCone R E) : K.IsSalient = ∀ ⦃x : E⦄, x ∈ K → -x ∈ K → x = 0 := rfl

/-- Characterization of `ProperCone.IsSalient`: `x ∈ K` and `-x ∈ K` imply `x = 0`. -/
@[simp, grind =] lemma isSalient_iff {K : ProperCone R E} :
    K.IsSalient ↔ ∀ ⦃x : E⦄, x ∈ K → -x ∈ K → x = 0 := .rfl

/-- `ProperCone.IsSalient` agrees with `ConvexCone.Salient` on the underlying convex cone. -/
theorem isSalient_iff_salient_toConvexCone {K : ProperCone R E} :
    K.IsSalient ↔ (K : ConvexCone R E).Salient :=
  ⟨fun h _ hx hne hnx ↦ hne (h hx hnx), fun h x hx hnx ↦ by_contra fun hne ↦ h x hx hne hnx⟩

/-- Set-theoretic characterization of `ProperCone.IsSalient`: `(K : Set E) ∩ -(K : Set E) = {0}`. -/
theorem isSalient_iff_inter_neg_eq_singleton {K : ProperCone R E} :
    K.IsSalient ↔ ((K : Set E) ∩ -(K : Set E)) = {0} := by
  rw [Set.eq_singleton_iff_unique_mem]
  exact ⟨fun h ↦ ⟨⟨K.zero_mem, by simp⟩, fun x hx ↦ h hx.1 (Set.mem_neg.mp hx.2)⟩,
    fun ⟨_, huniq⟩ x hx hnx ↦ huniq x ⟨hx, Set.mem_neg.mpr hnx⟩⟩

/-- In a `T₁` topological module, the zero cone `⊥` is salient. -/
theorem isSalient_bot [T1Space E] : (⊥ : ProperCone R E).IsSalient := fun _ hx _ ↦ hx

/-- In a nontrivial topological module, the total cone `⊤` is not salient. -/
theorem not_isSalient_top [Nontrivial E] : ¬ (⊤ : ProperCone R E).IsSalient :=
  let ⟨_, hx⟩ := exists_ne (0 : E); fun h ↦ hx (h trivial trivial)

/-- Salience of proper cones is antitone under inclusion. -/
theorem IsSalient.anti {K₁ K₂ : ProperCone R E} (h : K₁ ≤ K₂) (hK₂ : K₂.IsSalient) :
    K₁.IsSalient := fun _ hx hnx ↦ hK₂ (h hx) (h hnx)

/-- Preimage of a salient proper cone along an injective continuous linear map is salient. -/
theorem IsSalient.comap_of_injective {K : ProperCone R F} {f : E →L[R] F}
    (hK : K.IsSalient) (hf : Function.Injective f) : (K.comap f).IsSalient :=
  fun _ hx hnx ↦ hf <| (map_zero f).symm ▸ hK hx (by simpa only [mem_comap, map_neg] using hnx)
end Salient

section Solid
variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid E] [TopologicalSpace E] [Module R E]

/-- A proper cone `K` is *solid* if its topological interior is nonempty. -/
def IsSolid (K : ProperCone R E) : Prop := (interior (K : Set E)).Nonempty

/-- Definitional equality for `ProperCone.IsSolid`. -/
lemma isSolid_def (K : ProperCone R E) : K.IsSolid = (interior (K : Set E)).Nonempty := rfl

/-- Characterization of `ProperCone.IsSolid`: the interior of `K` is nonempty. -/
@[simp, grind =] lemma isSolid_iff {K : ProperCone R E} :
    K.IsSolid ↔ (interior (K : Set E)).Nonempty := .rfl

/-- Unpacks `ProperCone.IsSolid` as nonemptiness of `interior (K : Set E)`. -/
theorem IsSolid.interior_nonempty {K : ProperCone R E} (hK : K.IsSolid) :
    (interior (K : Set E)).Nonempty := hK

/-- The total cone `⊤` is always solid. -/
theorem isSolid_top : (⊤ : ProperCone R E).IsSolid := by
  rw [isSolid_iff, ClosedSubmodule.coe_top, interior_univ]; exact ⟨0, trivial⟩

/-- Solidity of proper cones is monotone under inclusion. -/
theorem IsSolid.mono {K₁ K₂ : ProperCone R E} (h : K₁ ≤ K₂) (hK₁ : K₁.IsSolid) : K₂.IsSolid :=
  Set.Nonempty.mono (interior_mono h) hK₁
end Solid

section SolidNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a nontrivial real normed space, the zero cone `⊥ = {0}` has empty interior. -/
theorem not_isSolid_bot [Nontrivial E] : ¬ (⊥ : ProperCone ℝ E).IsSolid := by simp [IsSolid]

/-- Every `z : E` decomposes as `z = u - w` with `u ∈ interior (K : Set E)` and `w ∈ K` whenever
`K` is solid. -/
theorem IsSolid.exists_mem_interior_sub_mem {K : ProperCone ℝ E} (hK : K.IsSolid) (z : E) :
    ∃ u ∈ interior (K : Set E), ∃ w ∈ K, z = u - w := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let t : ℝ := ‖z‖ / r + 1
  have ht : 0 < t := by positivity
  have hw₀ : x₀ - t⁻¹ • z ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht, add_mul,
      div_mul_cancel₀ _ hr.ne', one_mul]
    linarith)
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  have hu : t • x₀ ∈ interior (K : Set E) := interior_mono
    (by rintro _ ⟨y, hy, rfl⟩; exact K.smul_mem hy ht.le : e '' (K : Set E) ⊆ K)
    (by rw [← e.image_interior]; exact ⟨x₀, hx₀, rfl⟩)
  refine ⟨t • x₀, hu, t • (x₀ - t⁻¹ • z), K.smul_mem hw₀ ht.le, ?_⟩
  rw [smul_sub, smul_inv_smul₀ ht.ne', sub_sub_cancel]

/-- A solid proper cone in a real normed space linearly spans the entire ambient space. -/
theorem IsSolid.span_eq_top {K : ProperCone ℝ E} (hK : K.IsSolid) :
    Submodule.span ℝ (K : Set E) = ⊤ := by
  rw [eq_top_iff]; rintro z -
  obtain ⟨u, hu, w, hw, rfl⟩ := hK.exists_mem_interior_sub_mem z
  exact sub_mem (Submodule.subset_span (interior_subset hu)) (Submodule.subset_span hw)
end SolidNormed

section Regular
variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]

/-- A proper cone `K` is *regular* if it is both salient and solid. -/
def IsRegular (K : ProperCone R E) : Prop := K.IsSalient ∧ K.IsSolid

/-- Definitional equality for `ProperCone.IsRegular`. -/
lemma isRegular_def (K : ProperCone R E) : K.IsRegular = (K.IsSalient ∧ K.IsSolid) := rfl

/-- Characterization of `ProperCone.IsRegular`: `K` is both salient and solid. -/
@[simp, grind =] lemma isRegular_iff {K : ProperCone R E} :
    K.IsRegular ↔ K.IsSalient ∧ K.IsSolid := .rfl

/-- A regular proper cone is salient. -/
theorem IsRegular.isSalient {K : ProperCone R E} (hK : K.IsRegular) : K.IsSalient := hK.1

/-- A regular proper cone is solid. -/
theorem IsRegular.isSolid {K : ProperCone R E} (hK : K.IsRegular) : K.IsSolid := hK.2
end Regular

/-! ### Self-duality, strict interior–dual pairing, and $L^2$ direct products -/

section SelfDualAndPairing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A proper cone `K` in a complete real inner product space is *self-dual* if
`ProperCone.innerDual (K : Set E) = K`. -/
def IsSelfDual (K : ProperCone ℝ E) : Prop := ProperCone.innerDual (K : Set E) = K

/-- Definitional equality for `ProperCone.IsSelfDual`. -/
lemma isSelfDual_def (K : ProperCone ℝ E) :
    K.IsSelfDual = (ProperCone.innerDual (K : Set E) = K) := rfl

/-- Characterization of `ProperCone.IsSelfDual`: `ProperCone.innerDual (K : Set E) = K`. -/
@[simp, grind =] lemma isSelfDual_iff {K : ProperCone ℝ E} :
    K.IsSelfDual ↔ ProperCone.innerDual (K : Set E) = K := .rfl

/-- Unpacks `ProperCone.IsSelfDual` as `ProperCone.innerDual (K : Set E) = K`. -/
theorem IsSelfDual.innerDual_eq {K : ProperCone ℝ E} (hK : K.IsSelfDual) :
    ProperCone.innerDual (K : Set E) = K := hK

/-- Membership in a self-dual proper cone `K` is characterized by nonnegativity of the inner
product against all elements of `K`. -/
theorem IsSelfDual.mem_iff_forall_inner_nonneg {K : ProperCone ℝ E} (hK : K.IsSelfDual) {x : E} :
    x ∈ K ↔ ∀ y ∈ K, 0 ≤ inner ℝ x y := by
  conv_lhs => rw [← hK.innerDual_eq]
  rw [mem_innerDual]
  exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]

/-- Every self-dual proper cone in a complete real inner product space is salient. -/
theorem IsSelfDual.isSalient {K : ProperCone ℝ E} (hK : K.IsSelfDual) : K.IsSalient := by
  intro x hx hnx
  have hnonneg : 0 ≤ inner ℝ (-x) x := (hK.mem_iff_forall_inner_nonneg.mp hnx) x hx
  rw [inner_neg_left, neg_nonneg] at hnonneg
  exact real_inner_self_nonpos.mp hnonneg

/-- Strict interior–dual pairing: every interior point `x` of `K` has strictly positive inner
product with every nonzero vector `y` in `ProperCone.innerDual (K : Set E)`. -/
theorem inner_pos_of_mem_interior_of_mem_innerDual {K : ProperCone ℝ E} {x y : E}
    (hx : x ∈ interior (K : Set E)) (hy : y ∈ ProperCone.innerDual (K : Set E)) (hy0 : y ≠ 0) :
    0 < inner ℝ x y := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let t : ℝ := r / (2 * ‖y‖)
  have ht : 0 < t := by positivity
  have hmem : x - t • y ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hty : t * ‖y‖ = r / 2 := by dsimp [t]; field_simp
    linarith)
  have hnonneg : 0 ≤ inner ℝ (x - t • y) y := hy hmem
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hnonneg
  linarith [show 0 < t * ‖y‖ ^ 2 by positivity]

/-- If `K` is solid in a complete real inner product space, its inner dual cone is salient. -/
theorem IsSolid.isSalient_innerDual {K : ProperCone ℝ E} (hK : K.IsSolid) :
    (ProperCone.innerDual (K : Set E)).IsSalient := by
  obtain ⟨x, hx⟩ := hK
  intro y hy hny; by_contra hy0
  have h₁ := inner_pos_of_mem_interior_of_mem_innerDual hx hy hy0
  have h₂ := inner_pos_of_mem_interior_of_mem_innerDual hx hny (neg_ne_zero.mpr hy0)
  rw [inner_neg_right] at h₂; linarith
end SelfDualAndPairing

section ProdLp
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The $L^2$ direct product of two proper cones `K₁ ⊆ E` and `K₂ ⊆ F` inside `WithLp 2 (E × F)`. -/
def prodLp (K₁ : ProperCone ℝ E) (K₂ : ProperCone ℝ F) : ProperCone ℝ (WithLp 2 (E × F)) where
  carrier := {z | z.fst ∈ K₁ ∧ z.snd ∈ K₂}
  add_mem' ha hb := ⟨K₁.add_mem ha.1 hb.1, K₂.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨K₁.zero_mem, K₂.zero_mem⟩
  smul_mem' c _ ha := ⟨K₁.smul_mem ha.1 c.2, K₂.smul_mem ha.2 c.2⟩
  isClosed' := (K₁.isClosed.preimage (WithLp.fstL 2 ℝ E F).continuous).inter
    (K₂.isClosed.preimage (WithLp.sndL 2 ℝ E F).continuous)

/-- Definitional carrier equality for `ProperCone.prodLp`. -/
lemma prodLp_def (K₁ : ProperCone ℝ E) (K₂ : ProperCone ℝ F) :
    (K₁.prodLp K₂ : Set (WithLp 2 (E × F))) = {z | z.fst ∈ K₁ ∧ z.snd ∈ K₂} := rfl

/-- Membership in `K₁.prodLp K₂` means `z.fst ∈ K₁` and `z.snd ∈ K₂`. -/
@[simp, grind =] lemma mem_prodLp_iff {K₁ : ProperCone ℝ E} {K₂ : ProperCone ℝ F}
    {z : WithLp 2 (E × F)} : z ∈ K₁.prodLp K₂ ↔ z.fst ∈ K₁ ∧ z.snd ∈ K₂ := .rfl

/-- The topological interior of `K₁.prodLp K₂` in `WithLp 2 (E × F)` is the product of the
interiors of `K₁` and `K₂`. -/
theorem mem_interior_prodLp_iff {K₁ : ProperCone ℝ E} {K₂ : ProperCone ℝ F}
    {z : WithLp 2 (E × F)} :
    z ∈ interior (K₁.prodLp K₂ : Set (WithLp 2 (E × F))) ↔
      z.fst ∈ interior (K₁ : Set E) ∧ z.snd ∈ interior (K₂ : Set F) := by
  let e : WithLp 2 (E × F) ≃ₜ E × F := WithLp.homeomorphProd 2 E F
  rw [show (K₁.prodLp K₂ : Set (WithLp 2 (E × F))) = e ⁻¹' ((K₁ : Set E) ×ˢ (K₂ : Set F)) from rfl,
    ← e.preimage_interior, Set.mem_preimage, interior_prod_eq, Set.mem_prod]
  rfl

/-- An $L^2$ direct product of proper cones is salient if and only if both factor cones are
salient. -/
theorem isSalient_prodLp_iff {K₁ : ProperCone ℝ E} {K₂ : ProperCone ℝ F} :
    (K₁.prodLp K₂).IsSalient ↔ K₁.IsSalient ∧ K₂.IsSalient := by
  refine ⟨fun h ↦ ⟨fun x hx hnx ↦ ?_, fun y hy hny ↦ ?_⟩, fun ⟨h₁, h₂⟩ z hz hnz ↦ ?_⟩
  · have h₀ : (-WithLp.toLp 2 (x, (0 : F))).snd ∈ K₂ := by
      simp only [WithLp.neg_snd, WithLp.toLp_snd, neg_zero]; exact K₂.zero_mem
    exact congrArg (fun w : WithLp 2 (E × F) ↦ w.fst) <|
      h (x := WithLp.toLp 2 (x, 0)) ⟨hx, K₂.zero_mem⟩ ⟨hnx, h₀⟩
  · have h₀ : (-WithLp.toLp 2 ((0 : E), y)).fst ∈ K₁ := by
      simp only [WithLp.neg_fst, WithLp.toLp_fst, neg_zero]; exact K₁.zero_mem
    exact congrArg (fun w : WithLp 2 (E × F) ↦ w.snd) <|
      h (x := WithLp.toLp 2 (0, y)) ⟨K₁.zero_mem, hy⟩ ⟨h₀, hny⟩
  · exact (WithLp.equiv 2 (E × F)).injective (Prod.ext (h₁ hz.1 hnz.1) (h₂ hz.2 hnz.2))

/-- An $L^2$ direct product of proper cones is solid if and only if both factor cones are solid. -/
theorem isSolid_prodLp_iff {K₁ : ProperCone ℝ E} {K₂ : ProperCone ℝ F} :
    (K₁.prodLp K₂).IsSolid ↔ K₁.IsSolid ∧ K₂.IsSolid :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z.fst, (mem_interior_prodLp_iff.mp hz).1⟩,
      ⟨z.snd, (mem_interior_prodLp_iff.mp hz).2⟩⟩,
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨WithLp.toLp 2 (x, y), mem_interior_prodLp_iff.mpr ⟨hx, hy⟩⟩⟩

/-- An $L^2$ direct product of proper cones is regular if and only if both factor cones are
regular. -/
theorem isRegular_prodLp_iff {K₁ : ProperCone ℝ E} {K₂ : ProperCone ℝ F} :
    (K₁.prodLp K₂).IsRegular ↔ K₁.IsRegular ∧ K₂.IsRegular := by
  simp only [IsRegular, isSalient_prodLp_iff, isSolid_prodLp_iff]; tauto
end ProdLp

section ProdLpDual
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The inner dual of an $L^2$ direct product of proper cones is the $L^2$ direct product of their
inner duals. -/
@[simp] theorem innerDual_prodLp (K₁ : ProperCone ℝ E) (K₂ : ProperCone ℝ F) :
    ProperCone.innerDual (K₁.prodLp K₂ : Set (WithLp 2 (E × F))) =
      (ProperCone.innerDual (K₁ : Set E)).prodLp (ProperCone.innerDual (K₂ : Set F)) := by
  ext z
  simp only [mem_innerDual, SetLike.mem_coe, mem_prodLp_iff]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨h₁, h₂⟩ w hw ↦ ?_⟩
  · have h₀ : 0 ≤ inner ℝ (WithLp.toLp 2 (x, (0 : F))) z :=
      h (x := WithLp.toLp 2 (x, 0)) ⟨hx, K₂.zero_mem⟩
    rwa [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero] at h₀
  · have h₀ : 0 ≤ inner ℝ (WithLp.toLp 2 ((0 : E), y)) z :=
      h (x := WithLp.toLp 2 (0, y)) ⟨K₁.zero_mem, hy⟩
    rwa [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add] at h₀
  · change 0 ≤ inner ℝ w z
    rw [WithLp.prod_inner_apply]; exact add_nonneg (h₁ hw.1) (h₂ hw.2)

/-- An $L^2$ direct product of proper cones is self-dual if and only if both factor cones are
self-dual. -/
theorem isSelfDual_prodLp_iff {K₁ : ProperCone ℝ E} {K₂ : ProperCone ℝ F} :
    (K₁.prodLp K₂).IsSelfDual ↔ K₁.IsSelfDual ∧ K₂.IsSelfDual := by
  simp only [IsSelfDual, innerDual_prodLp]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · ext x
    have hx : WithLp.toLp 2 (x, (0 : F)) ∈
        (ProperCone.innerDual (K₁ : Set E)).prodLp (ProperCone.innerDual (K₂ : Set F)) ↔
        WithLp.toLp 2 (x, (0 : F)) ∈ K₁.prodLp K₂ := by rw [h]
    rw [mem_prodLp_iff, mem_prodLp_iff, WithLp.toLp_fst, WithLp.toLp_snd] at hx
    exact ⟨fun hx₁ ↦ (hx.mp ⟨hx₁, (ProperCone.innerDual (K₂ : Set F)).zero_mem⟩).1,
      fun hx₁ ↦ (hx.mpr ⟨hx₁, K₂.zero_mem⟩).1⟩
  · ext y
    have hy : WithLp.toLp 2 ((0 : E), y) ∈
        (ProperCone.innerDual (K₁ : Set E)).prodLp (ProperCone.innerDual (K₂ : Set F)) ↔
        WithLp.toLp 2 ((0 : E), y) ∈ K₁.prodLp K₂ := by rw [h]
    rw [mem_prodLp_iff, mem_prodLp_iff, WithLp.toLp_fst, WithLp.toLp_snd] at hy
    exact ⟨fun hy₂ ↦ (hy.mp ⟨(ProperCone.innerDual (K₁ : Set E)).zero_mem, hy₂⟩).2,
      fun hy₂ ↦ (hy.mpr ⟨K₁.zero_mem, hy₂⟩).2⟩
end ProdLpDual

/-! ### Finite-dimensional interior characterization and salience–solidity duality -/

section FiniteDimensionalDuality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, strict positivity of `inner ℝ x y` on all
nonzero `y ∈ ProperCone.innerDual (K : Set E)` upgrades by unit-sphere compactness to a uniform
coercive bound `δ * ‖y‖ ≤ inner ℝ x y` with `δ > 0`. -/
theorem exists_pos_mul_norm_le_inner_of_forall_innerDual_pos {K : ProperCone ℝ E} {x : E}
    (hx : ∀ y ∈ ProperCone.innerDual (K : Set E), y ≠ 0 → 0 < inner ℝ x y) :
    ∃ δ > 0, ∀ y ∈ ProperCone.innerDual (K : Set E), δ * ‖y‖ ≤ inner ℝ x y := by
  let S : Set E := Metric.sphere (0 : E) 1 ∩ (ProperCone.innerDual (K : Set E) : Set E)
  have hunit {y : E} (hy : y ∈ ProperCone.innerDual (K : Set E)) (hy0 : y ≠ 0) : ‖y‖⁻¹ • y ∈ S := by
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    refine ⟨?_, (ProperCone.innerDual (K : Set E)).smul_mem hy (inv_nonneg.mpr hn.le)⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · have hmem := hunit hy hy0; rw [hS] at hmem; exact False.elim hmem
  · have hcomp : IsCompact S :=
      (isCompact_sphere (0 : E) 1).inter_right (ProperCone.innerDual (K : Set E)).isClosed
    have hcont : ContinuousOn (fun y : E ↦ inner ℝ x y) S :=
      (continuous_const.inner continuous_id).continuousOn
    obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hS hcont
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by have h1 := hy₀.1; simp [h0] at h1
    refine ⟨inner ℝ x y₀, hx y₀ hy₀.2 hy₀_ne, fun y hy ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · have hle : inner ℝ x y₀ ≤ inner ℝ x (‖y‖⁻¹ • y) := hmin (hunit hy hy0)
      rwa [inner_smul_right, le_inv_mul_iff₀' (norm_pos_iff.mpr hy0)] at hle

/-- Dual characterization of the interior of a proper cone in finite dimension: `x ∈ interior K` if
and only if `0 < inner ℝ x y` for every nonzero `y ∈ ProperCone.innerDual (K : Set E)`. -/
theorem mem_interior_iff_forall_innerDual_pos {K : ProperCone ℝ E} {x : E} :
    x ∈ interior (K : Set E) ↔
      ∀ y ∈ ProperCone.innerDual (K : Set E), y ≠ 0 → 0 < inner ℝ x y := by
  refine ⟨fun hx y hy hy0 ↦ inner_pos_of_mem_interior_of_mem_innerDual hx hy hy0, fun hx ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hx
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x hδ) fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hmem : z ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
    rw [mem_innerDual]; intro y hy
    have hle : -(‖y‖ * ‖z - x‖) ≤ inner ℝ y (z - x) :=
      (abs_le.mp (abs_real_inner_le_norm y (z - x))).1
    have hlt : ‖y‖ * ‖z - x‖ ≤ δ * ‖y‖ :=
      (mul_le_mul_of_nonneg_left hz.le (norm_nonneg y)).trans_eq (mul_comm _ _)
    have hdy : δ * ‖y‖ ≤ inner ℝ y x := by rw [real_inner_comm]; exact hbound y hy
    have heq : inner ℝ y z = inner ℝ y x + inner ℝ y (z - x) := by rw [inner_sub_right]; ring
    change 0 ≤ inner ℝ y z; linarith
  rwa [innerDual_innerDual] at hmem

/-- In finite dimension, the inner dual cone of `K` is salient if and only if `K` is solid. -/
theorem isSalient_innerDual_iff_isSolid {K : ProperCone ℝ E} :
    (ProperCone.innerDual (K : Set E)).IsSalient ↔ K.IsSolid := by
  refine ⟨fun hsal ↦ ?_, fun hsol ↦ hsol.isSalient_innerDual⟩
  have h0 : (0 : E) ∈ affineSpan ℝ (K : Set E) := subset_affineSpan ℝ (K : Set E) K.zero_mem
  rw [IsSolid, K.convex.interior_nonempty_iff_affineSpan_eq_top, affineSpan_eq_span_of_zero_mem h0]
  by_contra htop
  let W : Submodule ℝ E := Submodule.span ℝ (K : Set E)
  have hW : Wᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
    exact fun hsp ↦ htop (by rw [show Submodule.span ℝ (K : Set E) = W from rfl, hsp]; rfl)
  obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hyK : y ∈ ProperCone.innerDual (K : Set E) := fun x hx ↦ by
    rw [show ((innerₗ E) x) y = inner ℝ x y from rfl, real_inner_comm,
      (Submodule.mem_orthogonal' W y).mp hyW x (Submodule.subset_span hx)]
  have hnyK : -y ∈ ProperCone.innerDual (K : Set E) := fun x hx ↦ by
    rw [show ((innerₗ E) x) (-y) = inner ℝ x (-y) from rfl, inner_neg_right, real_inner_comm,
      (Submodule.mem_orthogonal' W y).mp hyW x (Submodule.subset_span hx), neg_zero]
  exact hy0 (hsal hyK hnyK)

/-- In finite dimension, the inner dual cone of `K` is solid if and only if `K` is salient. -/
theorem isSolid_innerDual_iff_isSalient {K : ProperCone ℝ E} :
    (ProperCone.innerDual (K : Set E)).IsSolid ↔ K.IsSalient := by
  rw [← isSalient_innerDual_iff_isSolid, innerDual_innerDual]

/-- In finite dimension, the inner dual cone of `K` is regular if and only if `K` is regular. -/
theorem isRegular_innerDual_iff {K : ProperCone ℝ E} :
    (ProperCone.innerDual (K : Set E)).IsRegular ↔ K.IsRegular := by
  rw [IsRegular, IsRegular, isSalient_innerDual_iff_isSolid, isSolid_innerDual_iff_isSalient,
    and_comm]

/-- Every self-dual proper cone in a finite-dimensional real inner product space is solid. -/
theorem IsSelfDual.isSolid {K : ProperCone ℝ E} (hK : K.IsSelfDual) : K.IsSolid := by
  have hsal : K.IsSalient := hK.isSalient
  rwa [← isSolid_innerDual_iff_isSalient, hK.innerDual_eq] at hsal

/-- Every self-dual proper cone in a finite-dimensional real inner product space is regular. -/
theorem IsSelfDual.isRegular {K : ProperCone ℝ E} (hK : K.IsSelfDual) : K.IsRegular :=
  ⟨hK.isSalient, hK.isSolid⟩
end FiniteDimensionalDuality

/-! ### Polar cone, metric projection, and Moreau's orthogonal cone decomposition -/

section PolarAndMoreau
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The *polar cone* `K° = {y | ∀ x ∈ K, inner ℝ x y ≤ 0}` of a proper cone `K` in a complete real
inner product space, defined as `ProperCone.innerDual (-(K : Set E))`. -/
noncomputable def polar (K : ProperCone ℝ E) : ProperCone ℝ E :=
  ProperCone.innerDual (-(K : Set E))

/-- Definitional equality for `ProperCone.polar`. -/
lemma polar_def (K : ProperCone ℝ E) : K.polar = ProperCone.innerDual (-(K : Set E)) := rfl

/-- Membership in `K.polar` means nonpositive inner product with every vector in `K`. -/
@[simp, grind =] lemma mem_polar_iff {K : ProperCone ℝ E} {y : E} :
    y ∈ K.polar ↔ ∀ x ∈ K, inner ℝ x y ≤ 0 := by
  rw [polar_def, mem_innerDual]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hneg : 0 ≤ inner ℝ (-x) y := h (Set.neg_mem_neg.mpr hx)
    rwa [inner_neg_left, neg_nonneg] at hneg
  · have h₀ := h (-x) (Set.mem_neg.mp hx)
    rwa [inner_neg_left, neg_nonpos] at h₀

/-- `y` lies in `K.polar` if and only if `-y` lies in `ProperCone.innerDual (K : Set E)`. -/
theorem mem_polar_iff_neg_mem_innerDual {K : ProperCone ℝ E} {y : E} :
    y ∈ K.polar ↔ -y ∈ ProperCone.innerDual (K : Set E) := by
  rw [mem_polar_iff, mem_innerDual]
  exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ by rw [inner_neg_right, neg_nonneg]

/-- `-y` lies in `K.polar` if and only if `y` lies in `ProperCone.innerDual (K : Set E)`. -/
theorem neg_mem_polar_iff_mem_innerDual {K : ProperCone ℝ E} {y : E} :
    -y ∈ K.polar ↔ y ∈ ProperCone.innerDual (K : Set E) := by
  rw [mem_polar_iff_neg_mem_innerDual, neg_neg]

/-- Bipolar theorem for proper cones: `K.polar.polar = K`. -/
@[simp] theorem polar_polar (K : ProperCone ℝ E) : K.polar.polar = K := by
  ext x; rw [mem_polar_iff]; conv_rhs => rw [← K.innerDual_innerDual]
  rw [mem_innerDual]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have h₀ := h (-y) (neg_mem_polar_iff_mem_innerDual.mpr hy)
    rwa [inner_neg_left, neg_nonpos] at h₀
  · have h₀ : 0 ≤ inner ℝ (-y) x := h (mem_polar_iff_neg_mem_innerDual.mp hy)
    rwa [inner_neg_left, neg_nonneg] at h₀

/-- The polar cone of the zero cone `⊥` is the total cone `⊤`. -/
@[simp] theorem polar_bot : (⊥ : ProperCone ℝ E).polar = ⊤ := by ext y; simp

/-- The polar cone of the total cone `⊤` is the zero cone `⊥`. -/
@[simp] theorem polar_top : (⊤ : ProperCone ℝ E).polar = ⊥ := by
  ext y; rw [mem_polar_iff, ClosedSubmodule.mem_bot]
  exact ⟨fun h ↦ real_inner_self_nonpos.mp (h y trivial), fun h x _ ↦ by simp [h]⟩

/-- Metric projection of `z : E` onto a proper cone `K` in a complete real inner product space,
selecting the unique closest point in `K` via the Hilbert projection theorem. -/
noncomputable def proj (K : ProperCone ℝ E) (z : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isClosed.isComplete K.convex z).choose

/-- Definitional formula for `ProperCone.proj` as the Hilbert projection choice witness. -/
lemma proj_def (K : ProperCone ℝ E) (z : E) :
    K.proj z =
      (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isClosed.isComplete K.convex z).choose :=
  rfl

/-- The metric projection `K.proj z` belongs to `K`. -/
theorem proj_mem (K : ProperCone ℝ E) (z : E) : K.proj z ∈ K :=
  (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isClosed.isComplete K.convex z).choose_spec.1

/-- `K.proj z` attains the infimum distance from `z` to `K`. -/
theorem norm_sub_proj_eq_iInf (K : ProperCone ℝ E) (z : E) :
    ‖z - K.proj z‖ = ⨅ w : ↥(K : Set E), ‖z - w.1‖ :=
  (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isClosed.isComplete K.convex z).choose_spec.2

/-- Obtuse-angle variational inequality for `ProperCone.proj`. -/
theorem inner_sub_proj_le_zero {K : ProperCone ℝ E} {z y : E} (hy : y ∈ K) :
    inner ℝ (z - K.proj z) (y - K.proj z) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero K.convex (K.proj_mem z)).mp (K.norm_sub_proj_eq_iInf z) y hy

/-- Variational characterization of the metric projection onto a proper cone `K`. -/
theorem eq_proj_iff_inner_le_zero {K : ProperCone ℝ E} {z p : E} :
    p = K.proj z ↔ p ∈ K ∧ ∀ y ∈ K, inner ℝ (z - p) (y - p) ≤ 0 := by
  refine ⟨?_, fun ⟨hp, hle⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨K.proj_mem z, fun _ hy ↦ inner_sub_proj_le_zero hy⟩
  · set q := K.proj z
    have h₁ : inner ℝ (z - p) (q - p) ≤ 0 := hle q (K.proj_mem z)
    have h₂ : inner ℝ (z - q) (p - q) ≤ 0 := inner_sub_proj_le_zero hp
    rw [show q - p = -(p - q) by abel, inner_neg_right] at h₁
    have hself : inner ℝ (p - q) (p - q) ≤ 0 := by
      rw [show p - q = (z - q) - (z - p) by abel, inner_sub_left,
        show (z - q) - (z - p) = p - q by abel]
      linarith
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

/-- Cone complementarity characterization of `ProperCone.proj`: `p = K.proj z` if and only if
`p ∈ K`, `inner ℝ (z - p) p = 0`, and `z - p ∈ K.polar`. -/
theorem eq_proj_iff {K : ProperCone ℝ E} {z p : E} :
    p = K.proj z ↔ p ∈ K ∧ inner ℝ (z - p) p = 0 ∧ z - p ∈ K.polar := by
  rw [eq_proj_iff_inner_le_zero]
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, ?_, ?_⟩, fun ⟨hp, h0, hpol⟩ ↦ ⟨hp, fun y hy ↦ ?_⟩⟩
  · have h₁ : inner ℝ (z - p) (0 - p) ≤ 0 := h 0 K.zero_mem
    have h₂ : inner ℝ (z - p) ((2 : ℝ) • p - p) ≤ 0 := h ((2 : ℝ) • p) (K.smul_mem hp zero_le_two)
    rw [zero_sub, inner_neg_right] at h₁
    rw [show (2 : ℝ) • p - p = p by module] at h₂
    linarith
  · rw [mem_polar_iff]; intro x hx
    have hx' : inner ℝ (z - p) ((x + p) - p) ≤ 0 := h (x + p) (K.add_mem hx hp)
    rwa [add_sub_cancel_right, real_inner_comm] at hx'
  · rw [inner_sub_right, h0, sub_zero, real_inner_comm]
    exact mem_polar_iff.mp hpol y hy

/-- Orthogonality of the projection residual `z - K.proj z` against `K.proj z`. -/
@[simp] theorem inner_sub_proj_self (K : ProperCone ℝ E) (z : E) :
    inner ℝ (z - K.proj z) (K.proj z) = 0 := (eq_proj_iff.mp rfl).2.1

/-- The projection residual `z - K.proj z` belongs to the polar cone `K.polar`. -/
theorem sub_proj_mem_polar (K : ProperCone ℝ E) (z : E) : z - K.proj z ∈ K.polar :=
  (eq_proj_iff.mp rfl).2.2

/-- `K.proj z` equals `z` if and only if `z ∈ K`. -/
@[simp] lemma proj_eq_self_iff {K : ProperCone ℝ E} {z : E} : K.proj z = z ↔ z ∈ K :=
  ⟨fun h ↦ h ▸ K.proj_mem z, fun hz ↦ eq_comm.mp <| eq_proj_iff.mpr ⟨hz, by simp, by simp⟩⟩

/-- Points in `K` are fixed by `K.proj`. -/
theorem proj_of_mem {K : ProperCone ℝ E} {z : E} (hz : z ∈ K) : K.proj z = z :=
  proj_eq_self_iff.mpr hz

/-- `K.proj z` vanishes if and only if `z` belongs to `K.polar`. -/
@[simp] lemma proj_eq_zero_iff {K : ProperCone ℝ E} {z : E} : K.proj z = 0 ↔ z ∈ K.polar := by
  rw [eq_comm, eq_proj_iff]; simp

/-- Metric projection onto `K` fixes `0`. -/
@[simp] lemma proj_zero (K : ProperCone ℝ E) : K.proj 0 = 0 := proj_of_mem K.zero_mem

/-- Metric projection onto `K` is idempotent. -/
@[simp] lemma proj_idem (K : ProperCone ℝ E) (z : E) : K.proj (K.proj z) = K.proj z :=
  proj_of_mem (K.proj_mem z)

/-- Positive homogeneity of metric projection onto a proper cone. -/
theorem proj_smul_of_nonneg {K : ProperCone ℝ E} {c : ℝ} (hc : 0 ≤ c) (z : E) :
    K.proj (c • z) = c • K.proj z := by
  symm; rw [eq_proj_iff]
  refine ⟨K.smul_mem (K.proj_mem z) hc, ?_, ?_⟩
  · rw [← smul_sub, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_sub_proj_self, mul_zero, mul_zero]
  · rw [← smul_sub]; exact K.polar.smul_mem (K.sub_proj_mem_polar z) hc

/-- Metric projection onto a proper cone is `1`-Lipschitz (non-expansive). -/
theorem lipschitzWith_one_proj (K : ProperCone ℝ E) : LipschitzWith 1 K.proj := by
  rw [lipschitzWith_iff_dist_le_mul]; intro z₁ z₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set p₁ := K.proj z₁; set p₂ := K.proj z₂; set d := ‖p₁ - p₂‖
  rcases eq_or_lt_of_le (norm_nonneg (p₁ - p₂)) with h0 | hpos
  · linarith [norm_nonneg (z₁ - z₂)]
  · have h₁ : inner ℝ (z₁ - p₁) (p₂ - p₁) ≤ 0 := inner_sub_proj_le_zero (K.proj_mem z₂)
    have h₂ : inner ℝ (z₂ - p₂) (p₁ - p₂) ≤ 0 := inner_sub_proj_le_zero (K.proj_mem z₁)
    rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right] at h₁
    have hdiff : 0 ≤ inner ℝ ((z₁ - p₁) - (z₂ - p₂)) (p₁ - p₂) := by rw [inner_sub_left]; linarith
    rw [show (z₁ - p₁) - (z₂ - p₂) = (z₁ - z₂) - (p₁ - p₂) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq] at hdiff
    have hsq : d * d ≤ ‖z₁ - z₂‖ * d :=
      (sq d).symm.le.trans <| (by linarith : d ^ 2 ≤ inner ℝ (z₁ - z₂) (p₁ - p₂)).trans
        (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right hsq hpos

/-- Metric projection onto a proper cone is continuous. -/
theorem continuous_proj (K : ProperCone ℝ E) : Continuous K.proj :=
  K.lipschitzWith_one_proj.continuous

/-- **Moreau's orthogonal cone decomposition**: every vector `z` in a complete real inner product
space is the sum of its metric projections onto `K` and onto `K.polar`. -/
theorem add_polar_proj_eq_self (K : ProperCone ℝ E) (z : E) :
    K.proj z + K.polar.proj z = z := by
  have hpol : z - K.proj z = K.polar.proj z := by
    rw [eq_proj_iff, polar_polar]
    exact ⟨K.sub_proj_mem_polar z, by rw [sub_sub_cancel, real_inner_comm, K.inner_sub_proj_self],
      by rw [sub_sub_cancel]; exact K.proj_mem z⟩
  rw [← hpol, add_sub_cancel]

/-- Orthogonality of the primal and polar cone projections `K.proj z` and `K.polar.proj z`. -/
@[simp] theorem inner_proj_polar_proj (K : ProperCone ℝ E) (z : E) :
    inner ℝ (K.proj z) (K.polar.proj z) = 0 := by
  rw [eq_sub_of_add_eq' (K.add_polar_proj_eq_self z), real_inner_comm]
  exact K.inner_sub_proj_self z

/-- **Uniqueness in Moreau's orthogonal cone decomposition**: `x = K.proj z` and
`y = K.polar.proj z` if and only if `x ∈ K`, `y ∈ K.polar`, `inner ℝ x y = 0`, and `z = x + y`. -/
theorem eq_proj_and_polar_proj_iff {K : ProperCone ℝ E} {z x y : E} :
    (x = K.proj z ∧ y = K.polar.proj z) ↔
      x ∈ K ∧ y ∈ K.polar ∧ inner ℝ x y = 0 ∧ z = x + y := by
  refine ⟨?_, fun ⟨hx, hy, horth, hz⟩ ↦ ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨K.proj_mem z, K.polar.proj_mem z, K.inner_proj_polar_proj z,
      (K.add_polar_proj_eq_self z).symm⟩
  · have hxproj : x = K.proj z := by
      rw [eq_proj_iff, ← eq_sub_of_add_eq' hz.symm]
      exact ⟨hx, by rw [real_inner_comm]; exact horth, hy⟩
    have hsum : K.proj z + K.polar.proj z = x + y := (K.add_polar_proj_eq_self z).trans hz
    rw [← hxproj] at hsum
    exact ⟨hxproj, (add_left_cancel hsum).symm⟩

/-- Pythagorean norm identity for Moreau's orthogonal cone decomposition. -/
theorem norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq (K : ProperCone ℝ E) (z : E) :
    ‖z‖ ^ 2 = ‖K.proj z‖ ^ 2 + ‖K.polar.proj z‖ ^ 2 := by
  conv_lhs => rw [← K.add_polar_proj_eq_self z]
  rw [norm_add_sq_real, K.inner_proj_polar_proj z, mul_zero, add_zero]

/-- Relation between projection onto `K.polar` and projection onto `ProperCone.innerDual K`:
`K.polar.proj z = -(ProperCone.innerDual (K : Set E)).proj (-z)`. -/
theorem polar_proj_eq_neg_innerDual_proj_neg (K : ProperCone ℝ E) (z : E) :
    K.polar.proj z = -(ProperCone.innerDual (K : Set E)).proj (-z) := by
  rw [eq_comm, neg_eq_iff_eq_neg, eq_comm, eq_proj_iff]
  have hsub : -z - -K.polar.proj z = -(z - K.polar.proj z) := by abel
  refine ⟨neg_mem_polar_iff_mem_innerDual.mp (by rw [neg_neg]; exact K.polar.proj_mem z), ?_, ?_⟩
  · rw [hsub, inner_neg_left, inner_neg_right, neg_neg]
    exact K.polar.inner_sub_proj_self z
  · rw [mem_polar_iff]; intro y hy
    rw [hsub, inner_neg_right, neg_nonpos, real_inner_comm]
    have hmem : z - K.polar.proj z ∈ K := by
      have h₀ := K.polar.sub_proj_mem_polar z; rwa [polar_polar] at h₀
    exact hy hmem
end PolarAndMoreau

/-! ### Nonnegative orthant and planar separation witnesses -/

section NonnegOrthant

/-- The nonnegative orthant `{x : EuclideanSpace ℝ n | ∀ i, 0 ≤ x.ofLp i}` as a proper cone in
`EuclideanSpace ℝ n`. -/
def nonnegOrthant (n : Type*) : ProperCone ℝ (EuclideanSpace ℝ n) where
  carrier := {x | ∀ i, 0 ≤ x.ofLp i}
  add_mem' ha hb i := add_nonneg (ha i) (hb i)
  zero_mem' _ := le_rfl
  smul_mem' c _ ha i := mul_nonneg c.2 (ha i)
  isClosed' := by
    rw [show {x : EuclideanSpace ℝ n | ∀ i, 0 ≤ x.ofLp i} =
      ⋂ i, {x : EuclideanSpace ℝ n | 0 ≤ x.ofLp i} by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)

/-- Definitional carrier equality for `ProperCone.nonnegOrthant n`. -/
lemma nonnegOrthant_def (n : Type*) :
    (nonnegOrthant n : Set (EuclideanSpace ℝ n)) = {x | ∀ i, 0 ≤ x.ofLp i} := rfl

/-- Membership in `ProperCone.nonnegOrthant n` means every coordinate of `x` is nonnegative. -/
@[simp, grind =] lemma mem_nonnegOrthant_iff {n : Type*} {x : EuclideanSpace ℝ n} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x.ofLp i := .rfl

/-- The interior of the nonnegative orthant in `EuclideanSpace ℝ n` consists of the vectors with
strictly positive coordinates (holding for all finite index types `n`, including empty `n`). -/
theorem mem_interior_nonnegOrthant_iff {n : Type*} [Finite n] {x : EuclideanSpace ℝ n} :
    x ∈ interior (nonnegOrthant n : Set (EuclideanSpace ℝ n)) ↔ ∀ i, 0 < x.ofLp i := by
  classical
  let _ := Fintype.ofFinite n
  rw [show (nonnegOrthant n : Set (EuclideanSpace ℝ n)) =
    ⋂ i : n, {y : EuclideanSpace ℝ n | 0 ≤ y.ofLp i} by ext y; simp, interior_iInter_of_finite,
    Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  let f : EuclideanSpace ℝ n →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : n ↦ ℝ) i
  have hopen : IsOpenMap f := f.isOpenMap fun r ↦ ⟨EuclideanSpace.single i r, by simp [f]⟩
  rw [show {y : EuclideanSpace ℝ n | 0 ≤ y.ofLp i} = f ⁻¹' Set.Ici (0 : ℝ) from rfl,
    ← hopen.preimage_interior_eq_interior_preimage f.continuous, interior_Ici]
  rfl

/-- The nonnegative orthant in `EuclideanSpace ℝ n` is self-dual. -/
theorem isSelfDual_nonnegOrthant (n : Type*) [Fintype n] : (nonnegOrthant n).IsSelfDual := by
  classical
  ext x; simp only [mem_innerDual, SetLike.mem_coe, mem_nonnegOrthant_iff]
  refine ⟨fun h i ↦ ?_, fun hx y hy ↦ ?_⟩
  · have h₀ : 0 ≤ inner ℝ (EuclideanSpace.single i (1 : ℝ)) x :=
      h fun j ↦ by rcases eq_or_ne j i with rfl | hne <;> simp [*]
    simpa [PiLp.inner_apply] using h₀
  · change 0 ≤ inner ℝ y x; rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hy i)

/-- The nonnegative orthant in `EuclideanSpace ℝ n` is regular (both salient and solid). -/
theorem isRegular_nonnegOrthant (n : Type*) [Finite n] : (nonnegOrthant n).IsRegular := by
  let _ := Fintype.ofFinite n
  exact (isSelfDual_nonnegOrthant n).isRegular

/-- Coordinatewise formula for metric projection onto `ProperCone.nonnegOrthant n`. -/
@[simp] theorem nonnegOrthant_proj_apply {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) (i : n) :
    ((nonnegOrthant n).proj x).ofLp i = max (x.ofLp i) 0 := by
  let p : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ max (x.ofLp j) 0
  suffices hp : p = (nonnegOrthant n).proj x by rw [← hp]
  rw [eq_proj_iff]
  refine ⟨fun j ↦ le_max_right _ _, ?_, ?_⟩
  · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [p, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, RCLike.conj_to_real]
    rcases le_total (x.ofLp j) 0 with hj | hj
    · rw [max_eq_right hj, zero_mul]
    · rw [max_eq_left hj, sub_self, mul_zero]
  · rw [mem_polar_iff]; intro y hy; rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [p, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, RCLike.conj_to_real]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left _ _)) (hy j)
end NonnegOrthant

section PlanarWitnesses
/-- The closed right half-plane `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0}` in `ℝ²`, a solid
proper cone that fails to be salient. -/
def planarHalfspace : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 ≤ x.ofLp 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply] at ha hb ⊢; exact add_nonneg ha hb
  zero_mem' := by simp
  smul_mem' c {a} ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; exact mul_nonneg c.2 ha
  isClosed' := isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 0)

/-- Definitional carrier equality for `ProperCone.planarHalfspace`. -/
lemma planarHalfspace_def :
    (planarHalfspace : Set (EuclideanSpace ℝ (Fin 2))) = {x | 0 ≤ x.ofLp 0} := rfl

/-- Membership in `ProperCone.planarHalfspace` means `0 ≤ x.ofLp 0`. -/
@[simp, grind =] lemma mem_planarHalfspace_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHalfspace ↔ 0 ≤ x.ofLp 0 := Iff.rfl

/-- The closed right half-plane `ProperCone.planarHalfspace` is solid. -/
theorem isSolid_planarHalfspace : planarHalfspace.IsSolid :=
  ⟨!₂[1, 0], mem_interior.mpr ⟨{x | 0 < x.ofLp 0}, fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx),
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0), by simp⟩⟩

/-- The closed right half-plane `ProperCone.planarHalfspace` contains the vertical line through
`!₂[0, 1]` and is therefore not salient. -/
theorem not_isSalient_planarHalfspace : ¬ planarHalfspace.IsSalient := fun h ↦ by
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1)
    (h (x := !₂[0, 1]) (by simp) (by simp))
  norm_num at hc

/-- `ProperCone.planarHalfspace` is not regular. -/
theorem not_isRegular_planarHalfspace : ¬ planarHalfspace.IsRegular :=
  fun h ↦ not_isSalient_planarHalfspace h.isSalient

/-- `ProperCone.planarHalfspace` is not self-dual. -/
theorem not_isSelfDual_planarHalfspace : ¬ planarHalfspace.IsSelfDual :=
  fun h ↦ not_isSalient_planarHalfspace h.isSalient

/-- The nonnegative horizontal ray `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0 ∧ x.ofLp 1 = 0}`
in `ℝ²`, a salient proper cone that fails to be solid. -/
def planarRay : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 1 = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply] at ha hb ⊢
    exact ⟨add_nonneg ha.1 hb.1, by simp [ha.2, hb.2]⟩
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢; exact ⟨mul_nonneg c.2 ha.1, by simp [ha.2]⟩
  isClosed' := (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 1))

/-- Definitional carrier equality for `ProperCone.planarRay`. -/
lemma planarRay_def :
    (planarRay : Set (EuclideanSpace ℝ (Fin 2))) = {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 1 = 0} := rfl

/-- Membership in `ProperCone.planarRay` means `0 ≤ x.ofLp 0` and `x.ofLp 1 = 0`. -/
@[simp, grind =] lemma mem_planarRay_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarRay ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 1 = 0 := Iff.rfl

/-- The inner dual of the closed right half-plane `ProperCone.planarHalfspace` is the horizontal
ray `ProperCone.planarRay`. -/
@[simp] theorem innerDual_planarHalfspace :
    ProperCone.innerDual (planarHalfspace : Set (EuclideanSpace ℝ (Fin 2))) = planarRay := by
  ext y
  simp only [mem_innerDual, SetLike.mem_coe, mem_planarHalfspace_iff, mem_planarRay_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hy0, hy1⟩ x hx0 ↦ ?_⟩
  · have h₀ : 0 ≤ inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) y := h (x := !₂[1, 0]) (by norm_num)
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using h₀
  · have hpos : 0 ≤ inner ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) y :=
      h (x := !₂[0, 1]) (by norm_num)
    have hneg : 0 ≤ inner ℝ (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) y :=
      h (x := !₂[0, -1]) (by norm_num)
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, RCLike.conj_to_real] at hpos hneg
    linarith
  · change 0 ≤ inner ℝ x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    rw [hy1, zero_mul, add_zero]; exact mul_nonneg hy0 hx0

/-- The horizontal ray `ProperCone.planarRay` is salient. -/
theorem isSalient_planarRay : planarRay.IsSalient :=
  innerDual_planarHalfspace ▸ isSolid_planarHalfspace.isSalient_innerDual

/-- The horizontal ray `ProperCone.planarRay` has empty interior in `ℝ²` and is not solid. -/
theorem not_isSolid_planarRay : ¬ planarRay.IsSolid := by
  rw [← innerDual_planarHalfspace, isSolid_innerDual_iff_isSalient]
  exact not_isSalient_planarHalfspace

/-- `ProperCone.planarRay` is not regular. -/
theorem not_isRegular_planarRay : ¬ planarRay.IsRegular :=
  fun h ↦ not_isSolid_planarRay h.isSolid

/-- `ProperCone.planarRay` is not self-dual. -/
theorem not_isSelfDual_planarRay : ¬ planarRay.IsSelfDual :=
  fun h ↦ not_isSolid_planarRay h.isSolid
end PlanarWitnesses
end ProperCone
