import SVaiterLib.Matrix.Pinv

/-!
# Orthogonality for real matrices, in dot-product form

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

Range/kernel duality `range M = (ker Mᵀ)^⊥`, `ker (MᵀM) = ker M`, `range (MᵀM) = range Mᵀ`, and the orthogonal
decomposition of `ι → ℝ` with respect to a submodule, all stated with `⬝ᵥ` (no `EuclideanSpace` in statements).
The orthogonal complement for the dot product is `dotOrth V`. Proofs go through the Moore–Penrose inverse
(`SVaiterLib.Matrix.Pinv`): `M M⁺` is the orthogonal projector onto `range M`.
-/

open scoped Matrix

namespace SVaiterLib

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Moving a matrix across the dot product: `v ⬝ᵥ M x = Mᵀ v ⬝ᵥ x`. -/
theorem dotProduct_mulVec_eq_transpose (M : Matrix κ ι ℝ) (v : κ → ℝ) (x : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ v) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-! ### Dot-product orthogonal complement -/

/-- The orthogonal complement of `V` for the dot product: `{v | ∀ w ∈ V, v ⬝ᵥ w = 0}`. -/
def dotOrth (V : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ w ∈ V, v ⬝ᵥ w = 0}
  add_mem' {u v} hu hv w hw := by simp [add_dotProduct, hu w hw, hv w hw]
  zero_mem' _ _ := by simp
  smul_mem' c v hv w hw := by simp [smul_dotProduct, hv w hw]

@[simp] theorem mem_dotOrth {V : Submodule ℝ (ι → ℝ)} {v : ι → ℝ} :
    v ∈ dotOrth V ↔ ∀ w ∈ V, v ⬝ᵥ w = 0 := Iff.rfl

theorem mem_dotOrth_iff' {V : Submodule ℝ (ι → ℝ)} {v : ι → ℝ} :
    v ∈ dotOrth V ↔ ∀ w ∈ V, w ⬝ᵥ v = 0 := by
  simp only [mem_dotOrth, dotProduct_comm v]

theorem eq_zero_of_mem_of_mem_dotOrth {V : Submodule ℝ (ι → ℝ)} {v : ι → ℝ} (hv : v ∈ V)
    (hv' : v ∈ dotOrth V) : v = 0 :=
  dotProduct_self_eq_zero.mp (hv' v hv)

theorem dotOrth_antitone {V W : Submodule ℝ (ι → ℝ)} (h : V ≤ W) : dotOrth W ≤ dotOrth V :=
  fun _ hv w hw => hv w (h hw)

/-! ### Range/kernel duality -/

/-- `ker (MᵀM) = ker M`. -/
theorem ker_transpose_mul_self (M : Matrix κ ι ℝ) :
    LinearMap.ker (Mᵀ * M).mulVecLin = LinearMap.ker M.mulVecLin :=
  Matrix.ker_mulVecLin_transpose_mul_self M

variable [DecidableEq ι] [DecidableEq κ]

/-- Range/kernel duality: `v ∈ range M ↔ v ⊥ ker Mᵀ`. -/
theorem mem_range_iff_forall_transpose (M : Matrix κ ι ℝ) (v : κ → ℝ) :
    v ∈ LinearMap.range M.mulVecLin ↔ ∀ x, Mᵀ *ᵥ x = 0 → v ⬝ᵥ x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ x hx
    rw [Matrix.mulVecLin_apply, dotProduct_comm, dotProduct_mulVec_eq_transpose, hx,
      zero_dotProduct]
  · intro h
    set r := v - M *ᵥ (pinv M *ᵥ v)
    have h1 : v ⬝ᵥ r = 0 := h r (transpose_mulVec_sub_mul_pinv M v)
    have h2 : (M *ᵥ (pinv M *ᵥ v)) ⬝ᵥ r = 0 := by
      rw [dotProduct_comm]; exact sub_mul_pinv_dotProduct_mulVec M v _
    have hr : r ⬝ᵥ r = 0 := by
      change (v - M *ᵥ (pinv M *ᵥ v)) ⬝ᵥ r = 0
      rw [sub_dotProduct, h1, h2, sub_zero]
    have hr0 := dotProduct_self_eq_zero.mp hr
    exact ⟨pinv M *ᵥ v, (sub_eq_zero.mp hr0).symm⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- `(range M)^⊥ = ker Mᵀ`. -/
theorem dotOrth_range (M : Matrix κ ι ℝ) :
    dotOrth (LinearMap.range M.mulVecLin) = LinearMap.ker Mᵀ.mulVecLin := by
  ext x
  simp only [mem_dotOrth, LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    forall_exists_index, forall_apply_eq_imp_iff, dotProduct_mulVec_eq_transpose]
  exact dotProduct_eq_zero_iff

/-- `(ker Mᵀ)^⊥ = range M`. -/
theorem dotOrth_ker_transpose (M : Matrix κ ι ℝ) :
    dotOrth (LinearMap.ker Mᵀ.mulVecLin) = LinearMap.range M.mulVecLin := by
  ext v
  rw [mem_range_iff_forall_transpose]
  simp only [mem_dotOrth, LinearMap.mem_ker, Matrix.mulVecLin_apply]

omit [DecidableEq ι] [DecidableEq κ] in
/-- `v ∈ ker Mᵀ ↔ v ⊥ range M`, pointwise form. -/
theorem transpose_mulVec_eq_zero_iff (M : Matrix κ ι ℝ) (v : κ → ℝ) :
    Mᵀ *ᵥ v = 0 ↔ ∀ x, v ⬝ᵥ (M *ᵥ x) = 0 := by
  simp only [dotProduct_mulVec_eq_transpose]
  exact dotProduct_eq_zero_iff.symm

/-- `range (MᵀM) = range Mᵀ`. -/
theorem range_transpose_mul_self (M : Matrix κ ι ℝ) :
    LinearMap.range (Mᵀ * M).mulVecLin = LinearMap.range Mᵀ.mulVecLin := by
  apply le_antisymm (range_mulVecLin_mul_le Mᵀ M)
  conv_lhs => rw [← transpose_mul_mul_pinv M]
  exact range_mulVecLin_mul_le (Mᵀ * M) (pinv M)

/-- `range (M Mᵀ) = range M`. -/
theorem range_mul_transpose_self (M : Matrix κ ι ℝ) :
    LinearMap.range (M * Mᵀ).mulVecLin = LinearMap.range M.mulVecLin := by
  simpa using range_transpose_mul_self Mᵀ

/-! ### Orthogonal decomposition with respect to a submodule -/

omit [DecidableEq ι] in
/-- Every submodule of `ι → ℝ` is the range of a matrix (columns: a basis). -/
theorem exists_matrix_range_eq (V : Submodule ℝ (ι → ℝ)) :
    ∃ (k : ℕ) (U : Matrix ι (Fin k) ℝ), LinearMap.range U.mulVecLin = V := by
  let b := Module.finBasis ℝ V
  refine ⟨_, Matrix.of fun i j => (b j : ι → ℝ) i, ?_⟩
  rw [Matrix.range_mulVecLin]
  have hcol : Set.range (Matrix.of fun i j => (b j : ι → ℝ) i).col = V.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [hcol, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Existence of the orthogonal splitting `v = a + (v − a)`, `a ∈ V`, `v − a ⊥ V`. -/
theorem exists_mem_sub_mem_dotOrth (V : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) :
    ∃ a ∈ V, v - a ∈ dotOrth V := by
  obtain ⟨k, U, hU⟩ := exists_matrix_range_eq V
  refine ⟨U *ᵥ (pinv U *ᵥ v), hU ▸ ⟨_, rfl⟩, ?_⟩
  rw [← hU]
  rintro _ ⟨x, rfl⟩
  exact sub_mul_pinv_dotProduct_mulVec U v x

omit [DecidableEq ι] in
/-- Uniqueness of the orthogonal splitting. -/
theorem eq_of_add_eq_add {V : Submodule ℝ (ι → ℝ)} {a a' b b' : ι → ℝ} (ha : a ∈ V) (ha' : a' ∈ V)
    (hb : b ∈ dotOrth V) (hb' : b' ∈ dotOrth V) (h : a + b = a' + b') : a = a' ∧ b = b' := by
  have hd : a - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h0 : a - a' = 0 :=
    eq_zero_of_mem_of_mem_dotOrth (V.sub_mem ha ha') (hd ▸ (dotOrth V).sub_mem hb' hb)
  refine ⟨sub_eq_zero.mp h0, ?_⟩
  rw [h0] at hd
  exact (sub_eq_zero.mp hd.symm).symm

/-- Orthogonal decomposition of `ι → ℝ` w.r.t. `V`, dot-product form: unique `v = a + b`, `a ∈ V`, `b ⊥ V`. -/
theorem existsUnique_orthogonal_decomposition (V : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) :
    ∃! ab : (ι → ℝ) × (ι → ℝ), ab.1 ∈ V ∧ ab.2 ∈ dotOrth V ∧ v = ab.1 + ab.2 := by
  obtain ⟨a, ha, hb⟩ := exists_mem_sub_mem_dotOrth V v
  refine ⟨(a, v - a), ⟨ha, hb, by simp⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hv⟩
  obtain ⟨h1, h2⟩ := eq_of_add_eq_add ha' ha hb' hb (by rw [← hv]; simp)
  exact Prod.ext h1 h2

/-- `V^⊥⊥ = V`. -/
theorem dotOrth_dotOrth (V : Submodule ℝ (ι → ℝ)) : dotOrth (dotOrth V) = V := by
  apply le_antisymm
  · intro v hv
    obtain ⟨a, ha, hb⟩ := exists_mem_sub_mem_dotOrth V v
    have h1 : v ⬝ᵥ (v - a) = 0 := hv _ hb
    have h2 : a ⬝ᵥ (v - a) = 0 := (mem_dotOrth_iff'.mp hb) a ha
    have h3 : (v - a) ⬝ᵥ (v - a) = 0 := by rw [sub_dotProduct, h1, h2, sub_zero]
    have := sub_eq_zero.mp (dotProduct_self_eq_zero.mp h3)
    exact this ▸ ha
  · intro v hv w hw
    rw [dotProduct_comm]
    exact hw v hv

/-- A vector orthogonal to `V^⊥` lies in `V`. -/
theorem mem_of_forall_dotOrth {V : Submodule ℝ (ι → ℝ)} {v : ι → ℝ}
    (h : ∀ w ∈ dotOrth V, v ⬝ᵥ w = 0) : v ∈ V := by
  rw [← dotOrth_dotOrth V]; exact h

/-- `v ∈ V ↔ v ⊥ V^⊥`. -/
theorem mem_iff_forall_dotOrth (V : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) :
    v ∈ V ↔ ∀ w ∈ dotOrth V, v ⬝ᵥ w = 0 := by
  rw [← mem_dotOrth, dotOrth_dotOrth]

/-- `V^⊥ = ⊥ ↔ V = ⊤`. -/
theorem dotOrth_eq_bot_iff (V : Submodule ℝ (ι → ℝ)) : dotOrth V = ⊥ ↔ V = ⊤ := by
  constructor
  · intro h
    rw [← dotOrth_dotOrth V, h, eq_top_iff]
    intro v _ w hw
    rw [(Submodule.mem_bot ℝ).mp hw, dotProduct_zero]
  · rintro rfl
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot ℝ).mpr (eq_zero_of_mem_of_mem_dotOrth Submodule.mem_top hv)

end SVaiterLib
