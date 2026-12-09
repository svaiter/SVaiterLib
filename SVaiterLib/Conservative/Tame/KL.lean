import SVaiterLib.Conservative.Tame.MorseSard

/-!
# Nonsmooth Kurdyka–Łojasiewicz inequality for definable conservative fields

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §4.4, Theorem 7 (th:KLinequality).

## Main results

* `SVaiterLib.Conservative.exists_KL`: **Theorem 7** in the paper's form. If `D` is a conservative field for `f`,
  both definable, there are `ρ > 0`, a definable `φ`, `φ 0 = 0`, continuous at `0` from the right, strictly
  increasing on `[0, ρ)`, `C¹` on `(0, ρ)`, and a continuous definable `χ : ℝ → (0, ρ)` with
  `‖v‖ φ'(|f x|) ≥ 1` for all `x` with `0 < |f x| ≤ χ ‖x‖` and `v ∈ D x`.
* `SVaiterLib.Conservative.exists_KL_of_norm_le`: Theorem 7 on bounded sets (`‖x‖ ≤ R`, `0 < |f x| < ρ`), the
  form used for Theorem 8.
* `SVaiterLib.Conservative.exists_KL_weighted`: a weighted inequality on the whole space,
  `‖v‖ (1 + ‖x‖²)² φ'(|f x|) ≥ 1` for `‖x‖ |f x| ≤ 1`, `0 < |f x| < ρ`, from which `exists_KL` follows.

## Proof (Kurdyka's argument with the chain rule instead of a projection formula)

Fix `R`. For `t > 0` let `m t = min {‖v‖ | v ∈ D x, ‖x‖ ≤ R, |f x| = t}` (attained: the constraint set is compact
by closed graph and local boundedness). By definable choice, pick definable `X t`, `V t` with `‖X t‖ ≤ R`,
`|f (X t)| = t`, `V t ∈ D (X t)`, `‖V t‖ = m t`. Near `0⁺`, the coordinates of `X` are `C¹` and monotone, and
`m` is continuous (one-variable o-minimality). Along `X`, `f (X t) = ± t`, so the chain rule gives
`1 = |⟪V t, X' t⟫| ≤ m t ‖X' t‖` almost everywhere, hence everywhere by continuity. With `σ i = ±1` the
monotonicity sign of `X i`, `φ t = ∑ i, (σ i X i t - lim_{0⁺} σ i X i)` is definable, and
`φ' = ∑ i, |X i'| ≥ ‖X'‖ ≥ 1 / m`. The curve `X` has finite length because its coordinates are monotone and
bounded, which is what makes `φ 0⁺ = 0`.

## Proof of the global form

The paper defers to [Bolte, Daniilidis, Lewis, Shiota 2007, Theorem 14]. We argue directly.
`exists_KL_weighted` runs the argument above on the compact sets `{‖x‖ ≤ 1 / t, |f x| = t}`, minimising the
weighted norm `‖v‖ (1 + ‖x‖²)²`. The curve `X` may now be unbounded; its compactified coordinates
`X i / √(1 + X i²)` are bounded and monotone near `0⁺`, so their total variation `φ` is finite, and
`|X i'| ≤ (1 + ‖X‖²)² (X i / √(1 + X i²))'` absorbs the change of variables into the weight.
Then `exists_KL` takes `√φ` as desingularising function: `(√φ)' = φ' / (2 √φ)`, and `χ` (built from the
inverse of `φ`) makes `2 (1 + ‖x‖²)² √(φ |f x|) ≤ 1` and `‖x‖ |f x| ≤ 1` on `{|f x| ≤ χ ‖x‖}`.
-/

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

local notation "𝔼" p => EuclideanSpace ℝ (Fin p)

/-! ### Helpers -/

/-- A locally bounded set valued map is bounded on compact sets. -/
lemma LocallyBounded.isBounded_biUnion {X Y : Type*} [TopologicalSpace X] [Bornology Y]
    {D : X → Set Y} (hD : LocallyBounded D) {K : Set X} (hK : IsCompact K) :
    Bornology.IsBounded (⋃ x ∈ K, D x) := by
  choose U hU hUb using hD
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover U fun x _ ↦ hU x
  refine ((Bornology.isBounded_biUnion_finset t).mpr fun x _ ↦ hUb x).subset ?_
  intro v hv
  simp only [mem_iUnion] at hv ⊢
  obtain ⟨y, hyK, hv⟩ := hv
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hKt hyK)
  exact ⟨x, hx, y, hyx, hv⟩

/-- The Euclidean norm is bounded by the `ℓ¹` norm. -/
lemma norm_toLp_le_sum_abs {p : ℕ} (a : Fin p → ℝ) : ‖(WithLp.toLp 2 a : 𝔼 p)‖ ≤ ∑ i, |a i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  refine (Finset.single_le_sum (f := fun j ↦ |a i| * |a j|) (fun j _ ↦ by positivity)
    (Finset.mem_univ i)).trans_eq' ?_
  simp [abs_mul_abs_self]

/-- Given finitely many positive numbers below a positive `b`, a common positive lower bound below `b`. -/
lemma exists_pos_le_forall {ι : Type*} [Finite ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) {b : ℝ} (hb : 0 < b) :
    ∃ δ, 0 < δ ∧ δ ≤ b ∧ ∀ i, δ ≤ a i := by
  classical
  cases nonempty_fintype ι
  let s : Finset ℝ := insert b (Finset.univ.image a)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.min' hs, ?_, s.min'_le _ (Finset.mem_insert_self _ _), fun i ↦ s.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
  · rw [h]; exact hb
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    rw [← hi]; exact ha i

/-- A finite set of reals avoids some interval `(0, δ)`. -/
lemma exists_Ioo_notMem_of_finite {F : Set ℝ} (hF : F.Finite) {b : ℝ} (hb : 0 < b) :
    ∃ δ, 0 < δ ∧ δ ≤ b ∧ ∀ t ∈ Ioo 0 δ, t ∉ F := by
  let G : Set ℝ := F ∩ Ioi 0
  have : Finite G := (hF.subset inter_subset_left).to_subtype
  obtain ⟨δ, hδ, hδb, hδG⟩ := exists_pos_le_forall (fun t : G ↦ (t : ℝ)) (fun t ↦ t.2.2) hb
  exact ⟨δ, hδ, hδb, fun t ht htF ↦ (not_le.mpr ht.2) (hδG ⟨t, htF, ht.1⟩)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a compact constraint set `{x | ‖x‖ ≤ R, |f x| = t}`, the minimum of `‖v‖` over `v ∈ D x` is attained. -/
lemma exists_isMin_norm {D : E → Set E} {f : E → ℝ} (hc : IsConservativeFieldFor D f) {R t : ℝ}
    (hne : ∃ x, ‖x‖ ≤ R ∧ |f x| = t) :
    ∃ y w, ‖y‖ ≤ R ∧ |f y| = t ∧ w ∈ D y ∧
      ∀ y', ‖y'‖ ≤ R → |f y'| = t → ∀ w' ∈ D y', ‖w‖ ≤ ‖w'‖ := by
  have hfc : Continuous f := hc.locallyLipschitz.continuous
  let P : Set (E × E) := {q | ‖q.1‖ ≤ R ∧ |f q.1| = t ∧ q.2 ∈ D q.1}
  have hPc : IsClosed P := by
    convert ((isClosed_le (f := fun q : E × E ↦ ‖q.1‖) (by fun_prop) (continuous_const (y := R))).inter
      (isClosed_eq (f := fun q : E × E ↦ |f q.1|) (by fun_prop) (continuous_const (y := t)))).inter
      hc.hasClosedGraph using 1
    ext q; simp [P, and_assoc]
  have hPb : Bornology.IsBounded P := by
    refine ((Metric.isBounded_closedBall (x := (0 : E)) (r := R)).prod
      (hc.locallyBounded.isBounded_biUnion (isCompact_closedBall (0 : E) R))).subset ?_
    rintro ⟨y, w⟩ ⟨hy, -, hw⟩
    exact ⟨by simpa using hy, mem_iUnion₂.mpr ⟨y, by simpa using hy, hw⟩⟩
  obtain ⟨x, hx, hfx⟩ := hne
  obtain ⟨v, hv⟩ := hc.nonempty x
  obtain ⟨⟨y, w⟩, ⟨hy, hfy, hw⟩, hmin⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hPc hPb).exists_isMinOn ⟨(x, v), hx, hfx, hv⟩
      (continuous_snd.norm.continuousOn)
  exact ⟨y, w, hy, hfy, hw, fun y' hy' hfy' w' hw' ↦ hmin (a := (y', w')) ⟨hy', hfy', hw'⟩⟩

/-- Derivative of a curve given by its coordinates in `ℝ^p`. -/
lemma hasDerivAt_toLp {p : ℕ} {g : Fin p → ℝ → ℝ} {g' : Fin p → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (g i) (g' i) t) :
    HasDerivAt (fun t ↦ (WithLp.toLp 2 (fun i ↦ g i t) : 𝔼 p)) (WithLp.toLp 2 g') t :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)

/-- If `|G| = ℓ` near `r` with `ℓ` affine of slope `k` and positive at `r`, and `G` is continuous at `r`,
then `|G'(r)| = |k|`. -/
lemma abs_deriv_eq_of_abs_eq {G : ℝ → ℝ} {r a k : ℝ} (hG : ContinuousAt G r)
    (hpos : 0 < a + r * k) (h : ∀ᶠ r' in 𝓝 r, |G r'| = a + r' * k) : |deriv G r| = |k| := by
  have hℓ : HasDerivAt (fun r' : ℝ ↦ a + r' * k) k r := by
    simpa using ((hasDerivAt_id r).mul_const k).const_add a
  have hGr : |G r| = a + r * k := h.self_of_nhds
  rcases lt_or_gt_of_ne (show G r ≠ 0 by intro h0; rw [h0, abs_zero] at hGr; linarith) with hneg | hposG
  · have hev : ∀ᶠ r' in 𝓝 r, G r' < 0 := hG.eventually (gt_mem_nhds hneg)
    have heq : G =ᶠ[𝓝 r] fun r' ↦ -(a + r' * k) :=
      (hev.and h).mono fun r' ⟨h1, h2⟩ ↦ by
        show G r' = -(a + r' * k); rw [← h2, abs_of_neg h1, neg_neg]
    have hℓn : HasDerivAt (fun r' : ℝ ↦ -(a + r' * k)) (-k) r := hℓ.neg
    rw [heq.deriv_eq, hℓn.deriv, abs_neg]
  · have hev : ∀ᶠ r' in 𝓝 r, 0 < G r' := hG.eventually (lt_mem_nhds hposG)
    have heq : G =ᶠ[𝓝 r] fun r' ↦ a + r' * k :=
      (hev.and h).mono fun r' ⟨h1, h2⟩ ↦ by show G r' = a + r' * k; rw [← h2, abs_of_pos h1]
    rw [heq.deriv_eq, hℓ.deriv]

/-! ### Theorem 7 on bounded sets -/

/-- **Nonsmooth Kurdyka–Łojasiewicz inequality on bounded sets** (arXiv:1909.10300v4, Theorem 7,
th:KLinequality, in the form used for Theorem 8): if `D` is a conservative field for `f` and `f`, `D` are
definable in an o-minimal structure `S`, then for every `R` there are `ρ > 0` and `φ : ℝ → ℝ` definable,
`φ 0 = 0`, continuous at `0` (from the right), strictly increasing on `[0, ρ)` and `C¹` on `(0, ρ)`, such that
`‖v‖ φ'(|f x|) ≥ 1` for all `x` with `‖x‖ ≤ R` and `0 < |f x| < ρ`, and all `v ∈ D x`.

The paper's form, with `0 < |f x| ≤ χ (‖x‖)`, is `exists_KL`. -/
theorem exists_KL_of_norm_le {p : ℕ} {S : Real.OMinimalStructure} {D : (𝔼 p) → Set (𝔼 p)}
    {f : (𝔼 p) → ℝ} (hc : IsConservativeFieldFor D f) (hD : IsDefinableSetValued S D)
    (hf : IsDefinableFunIn S f) (R : ℝ) :
    ∃ ρ > 0, ∃ φ : ℝ → ℝ, DefFun₁ S φ ∧ φ 0 = 0 ∧ ContinuousWithinAt φ (Ici 0) 0 ∧
      StrictMonoOn φ (Ico 0 ρ) ∧ ContDiffOn ℝ 1 φ (Ioo 0 ρ) ∧
      ∀ x, ‖x‖ ≤ R → 0 < |f x| → |f x| < ρ → ∀ v ∈ D x, 1 ≤ ‖v‖ * deriv φ |f x| := by
  classical
  have hfc : Continuous f := hc.locallyLipschitz.continuous
  -- the definable set of levels
  let T : Set ℝ := (fun x ↦ |f x|) '' Metric.closedBall (0 : 𝔼 p) R
  have hT : DefSet₁ S T :=
    (isDefinableFunIn_iff.mpr (isDefinableFunIn_iff.mp hf).abs).defSet_image
      (Real.OMinimalStructure.IsDefinableEuclidean.closedBall S 0 R)
  obtain ⟨δ₀, hδ₀, hgerm⟩ := hT.germ zero_lt_one
  rcases hgerm with hsubT | hdisj
  swap
  · -- no level in `(0, δ₀)` is reached on the ball: the inequality is vacuous
    refine ⟨δ₀, hδ₀.1, id, DefFun.proj 0, rfl, continuousWithinAt_id, strictMonoOn_id,
      contDiffOn_id, fun x hx h0 hρ v _ ↦ ?_⟩
    exact absurd ⟨x, by simpa using hx, rfl⟩ (Set.disjoint_left.mp hdisj ⟨h0, hρ⟩)
  -- definable choice of a minimising pair `(X t, V t)` on each level `t ∈ T`
  let xi : Fin p → Fin 1 ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.castAdd p i)
  let vi : Fin p → Fin 1 ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.natAdd p i)
  let yi : Fin p → (Fin 1 ⊕ Fin (p + p)) ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.castAdd p i)
  let wi : Fin p → (Fin 1 ⊕ Fin (p + p)) ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.natAdd p i)
  let M' : Set ((Fin 1 ⊕ Fin (p + p)) ⊕ Fin (p + p) → ℝ) := {z |
    (‖(WithLp.toLp 2 (z ∘ yi) : 𝔼 p)‖ ≤ R ∧ |f (WithLp.toLp 2 (z ∘ yi))| = z (Sum.inl (Sum.inl 0)) ∧
      WithLp.toLp 2 (z ∘ wi) ∈ D (WithLp.toLp 2 (z ∘ yi))) →
      ‖(WithLp.toLp 2 (z ∘ Sum.inl ∘ vi) : 𝔼 p)‖ ≤ ‖(WithLp.toLp 2 (z ∘ wi) : 𝔼 p)‖}
  let M : Set (Fin 1 ⊕ Fin (p + p) → ℝ) := {w |
    ‖(WithLp.toLp 2 (w ∘ xi) : 𝔼 p)‖ ≤ R ∧ |f (WithLp.toLp 2 (w ∘ xi))| = w (Sum.inl 0) ∧
      WithLp.toLp 2 (w ∘ vi) ∈ D (WithLp.toLp 2 (w ∘ xi)) ∧ ∀ u, Sum.elim w u ∈ M'}
  have hM' : DefSet S M' :=
    (((DefSet.le_fun (defFun_norm (DefMap.var yi)) (DefFun.const R)).inter
      ((DefSet.eq_fun (hf.defFun (DefMap.var yi)).abs (DefFun.proj (Sum.inl (Sum.inl 0)))).inter
        (hD.defSet (DefMap.var yi) (DefMap.var wi)))).imp
      (DefSet.le_fun (defFun_norm (DefMap.var (Sum.inl ∘ vi))) (defFun_norm (DefMap.var wi)))).of_eq
      (by ext z; simp [M'])
  have hMd : DefSet S M :=
    ((DefSet.le_fun (defFun_norm (DefMap.var xi)) (DefFun.const R)).inter
      ((DefSet.eq_fun (hf.defFun (DefMap.var xi)).abs (DefFun.proj (Sum.inl 0))).inter
        ((hD.defSet (DefMap.var xi) (DefMap.var vi)).inter hM'.forall_))).of_eq
      (by ext w; simp [M])
  obtain ⟨s, hs, hsel⟩ := exists_defMap_skolem hMd
  let g : Fin p → ℝ → ℝ := fun i t ↦ s ![t] (Fin.castAdd p i)
  let X : ℝ → 𝔼 p := fun t ↦ WithLp.toLp 2 (fun i ↦ g i t)
  let V : ℝ → 𝔼 p := fun t ↦ WithLp.toLp 2 (fun i ↦ s ![t] (Fin.natAdd p i))
  have hXV : ∀ t ∈ T, ‖X t‖ ≤ R ∧ |f (X t)| = t ∧ V t ∈ D (X t) ∧
      ∀ y, ‖y‖ ≤ R → |f y| = t → ∀ w ∈ D y, ‖V t‖ ≤ ‖w‖ := by
    rintro t ⟨x, hx, rfl⟩
    obtain ⟨y, w, hy, hfy, hw, hmin⟩ := exists_isMin_norm hc ⟨x, by simpa using hx, rfl⟩
    have := hsel ![|f x|] ⟨Fin.append y.ofLp w.ofLp, by
      simp only [M, M', mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr, xi, vi, yi, wi,
        Fin.append_left, Fin.append_right]
      refine ⟨hy, by simpa using hfy, hw, fun u hu ↦ hmin _ hu.1 (by simpa using hu.2.1) _ hu.2.2⟩⟩
    simp only [M, M', mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr, xi, vi, yi,
      wi] at this
    refine ⟨this.1, by simpa using this.2.1, this.2.2.1, fun y' hy' hfy' w' hw' ↦ ?_⟩
    have h := this.2.2.2 (Fin.append y'.ofLp w'.ofLp)
    simp only [Fin.append_left, Fin.append_right] at h
    exact h ⟨hy', by simpa using hfy', hw'⟩
  -- one-variable regularity near `0⁺`
  have hg : ∀ i, DefFun₁ S (g i) := fun i ↦ DefFun₁.of_defFun (hs _)
  let m : ℝ → ℝ := fun t ↦ ‖V t‖
  have hm : DefFun₁ S m :=
    DefFun₁.of_defFun (defFun_norm (F := fun w i ↦ s w (Fin.natAdd p i)) fun i ↦ hs _)
  let B : Set ℝ := (⋃ i, {t | t ∈ Ioo 0 δ₀ ∧ ¬ ContDiffAt ℝ 1 (g i) t}) ∪
    {t | t ∈ Ioo 0 δ₀ ∧ ¬ ContinuousAt m t}
  have hB : B.Finite :=
    (finite_iUnion fun i ↦ (hg i).finite_not_contDiffAt (DefSet₁.Ioo 0 δ₀) isOpen_Ioo).union
      (hm.finite_not_continuousAt (DefSet₁.Ioo 0 δ₀) isOpen_Ioo)
  obtain ⟨δ₁, hδ₁, hδ₁₀, hδ₁B⟩ := exists_Ioo_notMem_of_finite hB hδ₀.1
  -- monotonicity signs of the coordinates
  choose δi hδi hcase using fun i ↦ ((hg i).defSet₁_hasDerivAt_nonneg).germ hδ₁
  let σ : Fin p → ℝ := fun i ↦ if Ioo 0 (δi i) ⊆ {t | ∃ L, 0 ≤ L ∧ HasDerivAt (g i) L t} then 1 else -1
  obtain ⟨δ, hδ, hδδ₁, hδi'⟩ := exists_pos_le_forall δi (fun i ↦ (hδi i).1) hδ₁
  have hsub0 : Ioo 0 δ ⊆ Ioo 0 δ₀ := Ioo_subset_Ioo_right (hδδ₁.trans hδ₁₀)
  have hgC : ∀ i, ∀ t ∈ Ioo 0 δ, ContDiffAt ℝ 1 (g i) t := fun i t ht ↦ by
    by_contra h
    exact hδ₁B t ⟨ht.1, ht.2.trans_le hδδ₁⟩ (Or.inl (mem_iUnion.mpr ⟨i, hsub0 ht, h⟩))
  have hmC : ∀ t ∈ Ioo 0 δ, ContinuousAt m t := fun t ht ↦ by
    by_contra h
    exact hδ₁B t ⟨ht.1, ht.2.trans_le hδδ₁⟩ (Or.inr ⟨hsub0 ht, h⟩)
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i ↦ by
    by_cases h : Ioo 0 (δi i) ⊆ {t | ∃ L, 0 ≤ L ∧ HasDerivAt (g i) L t} <;> simp [σ, h]
  have hσd : ∀ i, ∀ t ∈ Ioo 0 δ, 0 ≤ σ i * deriv (g i) t := fun i t ht ↦ by
    have hd := ((hgC i t ht).differentiableAt one_ne_zero).hasDerivAt
    have hti : t ∈ Ioo 0 (δi i) := ⟨ht.1, ht.2.trans_le (hδi' i)⟩
    by_cases h : Ioo 0 (δi i) ⊆ {t | ∃ L, 0 ≤ L ∧ HasDerivAt (g i) L t}
    · obtain ⟨L, hL, hL'⟩ := h hti
      simp only [σ, h, ite_true, one_mul, hL'.deriv]
      exact hL
    · have hdisj := (hcase i).resolve_left h
      have hneg : deriv (g i) t < 0 := by
        by_contra hnn
        exact Set.disjoint_left.mp hdisj hti ⟨_, not_lt.mp hnn, hd⟩
      simp only [σ, h, ite_false]
      linarith
  -- the curve `X` near `0⁺`
  let X' : ℝ → 𝔼 p := fun t ↦ WithLp.toLp 2 (fun i ↦ deriv (g i) t)
  have hXd : ∀ t ∈ Ioo 0 δ, HasDerivAt X (X' t) t := fun t ht ↦
    hasDerivAt_toLp fun i ↦ ((hgC i t ht).differentiableAt one_ne_zero).hasDerivAt
  have hgCo : ∀ i, ContDiffOn ℝ 1 (g i) (Ioo 0 δ) := fun i t ht ↦ (hgC i t ht).contDiffWithinAt
  have hXC : ContDiffOn ℝ 1 X (Ioo 0 δ) :=
    (EuclideanSpace.equiv (Fin p) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hgCo)
  have hX'C : ContinuousOn X' (Ioo 0 δ) :=
    (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
      (hgCo i).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
  have hmCo : ContinuousOn m (Ioo 0 δ) := fun t ht ↦ (hmC t ht).continuousWithinAt
  have hXT : ∀ t ∈ Ioo 0 δ, t ∈ T := fun t ht ↦ hsubT (hsub0 ht)
  -- key inequality `1 ≤ m t ‖X' t‖` on `(0, δ)`, from the chain rule along `X`
  have hkey : ∀ t ∈ Ioo 0 δ, 1 ≤ m t * ‖X' t‖ := by
    intro t₀ ht₀
    set c := t₀ / 2
    set d := (t₀ + δ) / 2
    have hcd : c < d := by simp only [c, d]; linarith [ht₀.2]
    have hIcc : Icc c d ⊆ Ioo 0 δ := fun t ht ↦
      ⟨lt_of_lt_of_le (by simp only [c]; linarith [ht₀.1]) ht.1,
        lt_of_le_of_lt ht.2 (by simp only [d]; linarith [ht₀.2])⟩
    have hmaps : ∀ r ∈ Ioo (0 : ℝ) 1, c + r * (d - c) ∈ Ioo 0 δ := fun r hr ↦
      hIcc (Ioo_subset_Icc_self (affine_mem_Ioo hcd hr))
    have hcr := hc.chainRule _ (absolutelyContinuousOnInterval_reparam hXC hcd.le hIcc)
    have hcont : ContinuousOn (fun r ↦ m (c + r * (d - c)) * ‖X' (c + r * (d - c))‖) (Ioo 0 1) :=
      (hmCo.comp (by fun_prop) hmaps).mul ((hX'C.comp (by fun_prop) hmaps).norm)
    have h := forall_le_of_ae_of_continuousOn isOpen_Ioo hcont (hcr.mono fun r hr hrU ↦ by
      obtain ⟨-, hall⟩ := hr (Ioo_subset_Icc_self hrU)
      have htδ := hmaps r hrU
      set t := c + r * (d - c)
      obtain ⟨-, hft, hV, -⟩ := hXV t (hXT t htδ)
      have e1 := hall (V t) hV
      rw [deriv_reparam (hXd t htδ).differentiableAt, (hXd t htδ).deriv] at e1
      have e3 : |deriv (f ∘ fun r ↦ X (c + r * (d - c))) r| = |d - c| := by
        refine abs_deriv_eq_of_abs_eq (a := c) (k := d - c) ?_ htδ.1 ?_
        · have hγc : ContinuousAt (fun r ↦ X (c + r * (d - c))) r :=
            ContinuousAt.comp (f := fun r : ℝ ↦ c + r * (d - c)) (g := X) (x := r)
              (hXd t htδ).continuousAt (by fun_prop)
          exact hfc.continuousAt.comp hγc
        · filter_upwards [isOpen_Ioo.mem_nhds hrU] with r' hr'
          exact (hXV _ (hXT _ (hmaps r' hr'))).2.1
      rw [e1, inner_smul_right, abs_mul, abs_of_pos (sub_pos.mpr hcd)] at e3
      have : |⟪V t, X' t⟫| = 1 := by
        have := mul_left_cancel₀ (sub_pos.mpr hcd).ne' (e3.trans (mul_one _).symm)
        exact this
      calc (1 : ℝ) = |⟪V t, X' t⟫| := this.symm
        _ ≤ ‖V t‖ * ‖X' t‖ := abs_real_inner_le_norm _ _)
    have hr₀ : (t₀ - c) / (d - c) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos (by simp only [c]; linarith [ht₀.1]) (sub_pos.mpr hcd)
      · rw [div_lt_one (sub_pos.mpr hcd)]; simp only [c, d]; linarith [ht₀.2]
    have := h _ hr₀
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hcd).ne', add_sub_cancel] at this
  -- the monotone coordinates `Y i = σ i g i` and their limits at `0⁺`
  let Y : Fin p → ℝ → ℝ := fun i t ↦ σ i * g i t
  have hYd : ∀ i, ∀ t ∈ Ioo 0 δ, HasDerivAt (Y i) (σ i * deriv (g i) t) t := fun i t ht ↦
    ((hgC i t ht).differentiableAt one_ne_zero).hasDerivAt.const_mul (σ i)
  have hYmono : ∀ i, MonotoneOn (Y i) (Ioo 0 δ) := fun i ↦ by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ) ?_ ?_ ?_
    · exact fun t ht ↦ (hYd i t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun t ht ↦ (hYd i t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; exact fun t ht ↦ (hYd i t ht).deriv ▸ hσd i t ht
  have hYbdd : ∀ i, BddBelow (Y i '' Ioo 0 δ) := fun i ↦ by
    refine ⟨-R, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 : |g i t| ≤ R := (PiLp.norm_apply_le (X t) i).trans (hXV t (hXT t ht)).1
    have h2 : |Y i t| = |g i t| := by
      rcases hσ i with h | h <;> simp [Y, h, abs_neg]
    linarith [neg_abs_le (Y i t)]
  let cY : Fin p → ℝ := fun i ↦ sInf (Y i '' Ioo 0 δ)
  have hYlim : ∀ i, Tendsto (Y i) (𝓝[>] 0) (𝓝 (cY i)) := fun i ↦
    (hYmono i).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hδ) (hYbdd i)
  -- the desingularising function
  let Ψ : ℝ → ℝ := fun t ↦ ∑ i, (Y i t - cY i)
  let φ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else Ψ t
  have hφΨ : ∀ t, 0 < t → φ t = Ψ t := fun t ht ↦ by simp [φ, not_le.mpr ht]
  have hΨd : ∀ t ∈ Ioo 0 δ, HasDerivAt Ψ (∑ i, σ i * deriv (g i) t) t := fun t ht ↦ by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hYd i t ht).sub_const (cY i)
    simpa [Ψ] using this
  have hφd : ∀ t ∈ Ioo 0 δ, HasDerivAt φ (∑ i, σ i * deriv (g i) t) t := fun t ht ↦
    (hΨd t ht).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds (show t ∈ Ioi 0 from ht.1)) fun t' ht' ↦ hφΨ t' ht')
  have hφ'ge : ∀ t ∈ Ioo 0 δ, ‖X' t‖ ≤ deriv φ t := fun t ht ↦ by
    rw [(hφd t ht).deriv]
    refine (norm_toLp_le_sum_abs _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← abs_of_nonneg (hσd i t ht), abs_mul]
    rcases hσ i with h | h <;> simp [h]
  have hφ'pos : ∀ t ∈ Ioo 0 δ, 0 < deriv φ t := fun t ht ↦ by
    refine lt_of_lt_of_le (norm_pos_iff.mpr fun h0 ↦ ?_) (hφ'ge t ht)
    have := hkey t ht
    rw [h0, norm_zero, mul_zero] at this
    linarith
  have hΨnn : ∀ t ∈ Ioo 0 δ, 0 ≤ Ψ t := fun t ht ↦
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (csInf_le (hYbdd i) ⟨t, ht, rfl⟩)
  have hφC : ContDiffOn ℝ 1 φ (Ioo 0 δ) := by
    have hΨC : ContDiffOn ℝ 1 Ψ (Ioo 0 δ) :=
      ContDiffOn.sum fun i _ ↦ ((contDiffOn_const.mul (hgCo i)).sub contDiffOn_const)
    exact hΨC.congr fun t ht ↦ hφΨ t ht.1
  have hφmono : StrictMonoOn φ (Ioo 0 δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 δ) hφC.continuousOn (by rwa [interior_Ioo])
  refine ⟨δ, hδ, φ, ?_, by simp [φ], ?_, ?_, hφC, ?_⟩
  · -- definability
    have hΨdef : DefFun S (fun w : Fin 1 → ℝ ↦ Ψ (w 0)) :=
      DefFun.sum Finset.univ fun i _ ↦ ((DefFun.const (σ i)).mul (hg i)).sub (DefFun.const _)
    exact (DefFun.ite (p := {w : Fin 1 → ℝ | w 0 ≤ 0})
      (DefSet.le_fun (DefFun.proj 0) (DefFun.const 0)) (DefFun.const 0) hΨdef).congr fun w ↦ rfl
  · -- continuity at `0⁺`
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have h0 : φ 0 = ∑ i : Fin p, (cY i - cY i) := by simp [φ]
    rw [h0]
    refine (tendsto_finsetSum _ fun i _ ↦ (hYlim i).sub_const (cY i)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun t ht ↦ (hφΨ t ht).symm
  · -- strict monotonicity on `[0, ρ)`
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with h0 | h0
    · subst h0
      have hb' : b ∈ Ioo 0 δ := ⟨hab, hb.2⟩
      have hb2 : b / 2 ∈ Ioo 0 δ := ⟨by linarith [hb'.1], by linarith [hb'.1, hb'.2]⟩
      calc φ 0 = 0 := by simp [φ]
        _ ≤ φ (b / 2) := by rw [hφΨ _ hb2.1]; exact hΨnn _ hb2
        _ < φ b := hφmono hb2 hb' (by linarith [hb'.1])
    · exact hφmono ⟨h0, ha.2⟩ ⟨h0.trans hab, hb.2⟩ hab
  · -- the inequality
    intro x hx h0 hρ v hv
    have ht : |f x| ∈ Ioo 0 δ := ⟨h0, hρ⟩
    have hmin := (hXV _ (hXT _ ht)).2.2.2 x hx rfl v hv
    calc (1 : ℝ) ≤ m |f x| * ‖X' |f x|‖ := hkey _ ht
      _ ≤ ‖v‖ * deriv φ |f x| :=
        mul_le_mul hmin (hφ'ge _ ht) (norm_nonneg _) (norm_nonneg _)

/-! ### Theorem 7 in the paper's global form -/

/-- Quotients of definable functions are definable (with `x / 0 = 0`). -/
theorem DefFun.div {S : Real.OMinimalStructure} {α : Type} [Finite α] {f g : (α → ℝ) → ℝ}
    (hf : DefFun S f) (hg : DefFun S g) : DefFun S (fun w ↦ f w / g w) := by
  have hf' : DefFun S (fun w : Option α → ℝ ↦ f (w ∘ some)) := hf.comp (DefMap.var some)
  have hg' : DefFun S (fun w : Option α → ℝ ↦ g (w ∘ some)) := hg.comp (DefMap.var some)
  have h0 := DefSet.eq_fun hg' (DefFun.const 0)
  refine DefFun.of_graph ((h0.compl.imp (DefSet.eq_fun ((DefFun.proj none).mul hg') hf')).inter
    (h0.imp (DefSet.eq_fun (DefFun.proj none) (DefFun.const 0)))) fun w ↦ ?_
  simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
  by_cases h : g (w ∘ some) = 0
  · simp [h, eq_comm]
  · simp only [h, not_false_eq_true, forall_const, IsEmpty.forall_iff, and_true]
    rw [div_eq_iff h, eq_comm]

/-- The compactifying coordinate `u ↦ u / √(1 + u²)` and its derivative. -/
lemma hasDerivAt_div_sqrt (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u / √(1 + u ^ 2)) (1 / ((1 + u ^ 2) * √(1 + u ^ 2))) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hs : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) ((2 * u) / (2 * √(1 + u ^ 2))) u := by
    have := (((hasDerivAt_id u).pow 2).const_add 1).sqrt hpos.ne'
    simpa using this
  have hsq : √(1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  convert (hasDerivAt_id' u).div hs hsq using 1
  have h2 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  rw [h2]
  field_simp
  rw [h2]; ring

lemma abs_div_sqrt_le (u : ℝ) : |u / √(1 + u ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + u ^ 2)),
    div_le_one (Real.sqrt_pos.mpr (by positivity))]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

lemma one_le_mul_deriv_div_sqrt {u r : ℝ} (h : u ^ 2 ≤ r ^ 2) :
    1 ≤ (1 + r ^ 2) ^ 2 * (1 / ((1 + u ^ 2) * √(1 + u ^ 2))) := by
  have ha : 1 ≤ 1 + u ^ 2 := by nlinarith
  have hs1 : 1 ≤ √(1 + u ^ 2) := Real.one_le_sqrt.mpr ha
  have hs2 : √(1 + u ^ 2) ≤ 1 + u ^ 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [mul_one_div, one_le_div (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ 1 + u ^ 2)]

lemma contDiff_div_sqrt : ContDiff ℝ 1 (fun u : ℝ ↦ u / √(1 + u ^ 2)) :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun u ↦ by positivity)
    fun u ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- On `{x | ‖x‖ t ≤ 1, |f x| = t}` (`t > 0`, a compact set), the minimum of `‖v‖ ω x` over `v ∈ D x` is
attained, for `ω` continuous. -/
lemma exists_isMin_weighted {D : E → Set E} {f : E → ℝ} (hc : IsConservativeFieldFor D f) {t : ℝ}
    (ht : 0 < t) {ω : E → ℝ} (hω : Continuous ω) (hne : ∃ x, ‖x‖ * t ≤ 1 ∧ |f x| = t) :
    ∃ y w, ‖y‖ * t ≤ 1 ∧ |f y| = t ∧ w ∈ D y ∧
      ∀ y', ‖y'‖ * t ≤ 1 → |f y'| = t → ∀ w' ∈ D y', ‖w‖ * ω y ≤ ‖w'‖ * ω y' := by
  have hfc : Continuous f := hc.locallyLipschitz.continuous
  let P : Set (E × E) := {q | ‖q.1‖ * t ≤ 1 ∧ |f q.1| = t ∧ q.2 ∈ D q.1}
  have hPc : IsClosed P := by
    convert ((isClosed_le (f := fun q : E × E ↦ ‖q.1‖ * t) (by fun_prop)
      (continuous_const (y := (1 : ℝ)))).inter
      (isClosed_eq (f := fun q : E × E ↦ |f q.1|) (by fun_prop) (continuous_const (y := t)))).inter
      hc.hasClosedGraph using 1
    ext q; simp [P, and_assoc]
  have hball : ∀ y : E, ‖y‖ * t ≤ 1 → y ∈ Metric.closedBall (0 : E) (1 / t) := fun y hy ↦ by
    rw [mem_closedBall_zero_iff, le_div_iff₀ ht]; exact hy
  have hPb : Bornology.IsBounded P := by
    refine ((Metric.isBounded_closedBall (x := (0 : E)) (r := 1 / t)).prod
      (hc.locallyBounded.isBounded_biUnion (isCompact_closedBall (0 : E) (1 / t)))).subset ?_
    rintro ⟨y, w⟩ ⟨hy, -, hw⟩
    exact ⟨hball y hy, mem_iUnion₂.mpr ⟨y, hball y hy, hw⟩⟩
  obtain ⟨x, hx, hfx⟩ := hne
  obtain ⟨v, hv⟩ := hc.nonempty x
  obtain ⟨⟨y, w⟩, ⟨hy, hfy, hw⟩, hmin⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hPc hPb).exists_isMinOn ⟨(x, v), hx, hfx, hv⟩
      (f := fun q : E × E ↦ ‖q.2‖ * ω q.1)
      (by fun_prop : Continuous fun q : E × E ↦ ‖q.2‖ * ω q.1).continuousOn
  exact ⟨y, w, hy, hfy, hw, fun y' hy' hfy' w' hw' ↦ hmin (a := (y', w')) ⟨hy', hfy', hw'⟩⟩

/-- The weight `(1 + ‖x‖²)²` is definable. -/
theorem defFun_weight {S : Real.OMinimalStructure} {p : ℕ} {α : Type} {F : (α → ℝ) → (Fin p → ℝ)}
    (hF : DefMap S F) : DefFun S (fun w ↦ (1 + ‖(WithLp.toLp 2 (F w) : 𝔼 p)‖ ^ 2) ^ 2) := by
  have hN := defFun_norm hF
  have hP := (DefFun.const 1).add (hN.mul hN)
  exact (hP.mul hP).congr fun w ↦ by ring

/-- **Weighted KL inequality on the whole space.** For `x` with `‖x‖ |f x| ≤ 1` and `0 < |f x| < ρ`,
`‖v‖ (1 + ‖x‖²)² φ'(|f x|) ≥ 1`. -/
theorem exists_KL_weighted {p : ℕ} {S : Real.OMinimalStructure} {D : (𝔼 p) → Set (𝔼 p)}
    {f : (𝔼 p) → ℝ} (hc : IsConservativeFieldFor D f) (hD : IsDefinableSetValued S D)
    (hf : IsDefinableFunIn S f) :
    ∃ ρ > 0, ∃ φ : ℝ → ℝ, DefFun₁ S φ ∧ φ 0 = 0 ∧ ContinuousWithinAt φ (Ici 0) 0 ∧
      StrictMonoOn φ (Ico 0 ρ) ∧ ContDiffOn ℝ 1 φ (Ioo 0 ρ) ∧ (∀ t ∈ Ioo 0 ρ, 0 < deriv φ t) ∧
      ∀ x, ‖x‖ * |f x| ≤ 1 → 0 < |f x| → |f x| < ρ → ∀ v ∈ D x,
        1 ≤ ‖v‖ * (1 + ‖x‖ ^ 2) ^ 2 * deriv φ |f x| := by
  classical
  have hfc : Continuous f := hc.locallyLipschitz.continuous
  let ω : (𝔼 p) → ℝ := fun y ↦ (1 + ‖y‖ ^ 2) ^ 2
  have hω : Continuous ω := by fun_prop
  -- the definable set of levels
  let T : Set ℝ := {t | ∃ x : 𝔼 p, ‖x‖ * t ≤ 1 ∧ |f x| = t}
  have hT : DefSet₁ S T := by
    have h : DefSet S {z : Fin 1 ⊕ Fin p → ℝ |
        ‖(WithLp.toLp 2 (z ∘ Sum.inr) : 𝔼 p)‖ * z (Sum.inl 0) ≤ 1 ∧
          |f (WithLp.toLp 2 (z ∘ Sum.inr))| = z (Sum.inl 0)} :=
      (DefSet.le_fun ((defFun_norm (DefMap.var Sum.inr)).mul (DefFun.proj (Sum.inl 0)))
        (DefFun.const 1)).inter
        (DefSet.eq_fun (hf.defFun (DefMap.var Sum.inr)).abs (DefFun.proj (Sum.inl 0)))
    refine h.exists_.of_eq ?_
    ext w
    simp only [mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr, T]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨WithLp.toLp 2 u, hu⟩
    · rintro ⟨x, hx⟩; exact ⟨x.ofLp, hx⟩
  obtain ⟨δ₀, hδ₀, hgerm⟩ := hT.germ zero_lt_one
  rcases hgerm with hsubT | hdisj
  swap
  · -- no level in `(0, δ₀)` is reached: the inequality is vacuous
    refine ⟨δ₀, hδ₀.1, id, DefFun.proj 0, rfl, continuousWithinAt_id, strictMonoOn_id,
      contDiffOn_id, fun t _ ↦ by simp, fun x hx h0 hρ v _ ↦ ?_⟩
    exact absurd ⟨x, hx, rfl⟩ (Set.disjoint_left.mp hdisj ⟨h0, hρ⟩)
  -- definable choice of a minimising pair `(X t, V t)` on each level `t ∈ T`
  let xi : Fin p → Fin 1 ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.castAdd p i)
  let vi : Fin p → Fin 1 ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.natAdd p i)
  let yi : Fin p → (Fin 1 ⊕ Fin (p + p)) ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.castAdd p i)
  let wi : Fin p → (Fin 1 ⊕ Fin (p + p)) ⊕ Fin (p + p) := fun i ↦ Sum.inr (Fin.natAdd p i)
  let M' : Set ((Fin 1 ⊕ Fin (p + p)) ⊕ Fin (p + p) → ℝ) := {z |
    (‖(WithLp.toLp 2 (z ∘ yi) : 𝔼 p)‖ * z (Sum.inl (Sum.inl 0)) ≤ 1 ∧
      |f (WithLp.toLp 2 (z ∘ yi))| = z (Sum.inl (Sum.inl 0)) ∧
      WithLp.toLp 2 (z ∘ wi) ∈ D (WithLp.toLp 2 (z ∘ yi))) →
      ‖(WithLp.toLp 2 (z ∘ Sum.inl ∘ vi) : 𝔼 p)‖ *
          (1 + ‖(WithLp.toLp 2 (z ∘ Sum.inl ∘ xi) : 𝔼 p)‖ ^ 2) ^ 2 ≤
        ‖(WithLp.toLp 2 (z ∘ wi) : 𝔼 p)‖ * (1 + ‖(WithLp.toLp 2 (z ∘ yi) : 𝔼 p)‖ ^ 2) ^ 2}
  let M : Set (Fin 1 ⊕ Fin (p + p) → ℝ) := {w |
    ‖(WithLp.toLp 2 (w ∘ xi) : 𝔼 p)‖ * w (Sum.inl 0) ≤ 1 ∧
      |f (WithLp.toLp 2 (w ∘ xi))| = w (Sum.inl 0) ∧
      WithLp.toLp 2 (w ∘ vi) ∈ D (WithLp.toLp 2 (w ∘ xi)) ∧ ∀ u, Sum.elim w u ∈ M'}
  have hM' : DefSet S M' :=
    (((DefSet.le_fun ((defFun_norm (DefMap.var yi)).mul (DefFun.proj (Sum.inl (Sum.inl 0))))
        (DefFun.const 1)).inter
      ((DefSet.eq_fun (hf.defFun (DefMap.var yi)).abs (DefFun.proj (Sum.inl (Sum.inl 0)))).inter
        (hD.defSet (DefMap.var yi) (DefMap.var wi)))).imp
      (DefSet.le_fun ((defFun_norm (DefMap.var (Sum.inl ∘ vi))).mul
          (defFun_weight (DefMap.var (Sum.inl ∘ xi))))
        ((defFun_norm (DefMap.var wi)).mul (defFun_weight (DefMap.var yi))))).of_eq
      (by ext z; simp [M'])
  have hMd : DefSet S M :=
    ((DefSet.le_fun ((defFun_norm (DefMap.var xi)).mul (DefFun.proj (Sum.inl 0)))
      (DefFun.const 1)).inter
      ((DefSet.eq_fun (hf.defFun (DefMap.var xi)).abs (DefFun.proj (Sum.inl 0))).inter
        ((hD.defSet (DefMap.var xi) (DefMap.var vi)).inter hM'.forall_))).of_eq
      (by ext w; simp [M])
  obtain ⟨s, hs, hsel⟩ := exists_defMap_skolem hMd
  let g : Fin p → ℝ → ℝ := fun i t ↦ s ![t] (Fin.castAdd p i)
  let X : ℝ → 𝔼 p := fun t ↦ WithLp.toLp 2 (fun i ↦ g i t)
  let V : ℝ → 𝔼 p := fun t ↦ WithLp.toLp 2 (fun i ↦ s ![t] (Fin.natAdd p i))
  have hXV : ∀ t ∈ T, 0 < t → ‖X t‖ * t ≤ 1 ∧ |f (X t)| = t ∧ V t ∈ D (X t) ∧
      ∀ y, ‖y‖ * t ≤ 1 → |f y| = t → ∀ w ∈ D y, ‖V t‖ * ω (X t) ≤ ‖w‖ * ω y := by
    rintro t ⟨x, hx, hfx⟩ ht
    obtain ⟨y, w, hy, hfy, hw, hmin⟩ := exists_isMin_weighted hc ht hω ⟨x, hx, hfx⟩
    have := hsel ![t] ⟨Fin.append y.ofLp w.ofLp, by
      simp only [M, M', mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr, xi, vi, yi, wi,
        Fin.append_left, Fin.append_right]
      refine ⟨by simpa using hy, by simpa using hfy, hw, fun u hu ↦ ?_⟩
      exact hmin _ (by simpa using hu.1) (by simpa using hu.2.1) _ hu.2.2⟩
    simp only [M, M', mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr, xi, vi, yi,
      wi] at this
    refine ⟨by simpa using this.1, by simpa using this.2.1, this.2.2.1, fun y' hy' hfy' w' hw' ↦ ?_⟩
    have h := this.2.2.2 (Fin.append y'.ofLp w'.ofLp)
    simp only [Fin.append_left, Fin.append_right] at h
    exact h ⟨by simpa using hy', by simpa using hfy', hw'⟩
  -- one-variable regularity near `0⁺`
  have hg : ∀ i, DefFun₁ S (g i) := fun i ↦ DefFun₁.of_defFun (hs _)
  let m : ℝ → ℝ := fun t ↦ ‖V t‖
  have hm : DefFun₁ S m :=
    DefFun₁.of_defFun (defFun_norm (F := fun w i ↦ s w (Fin.natAdd p i)) fun i ↦ hs _)
  let B : Set ℝ := (⋃ i, {t | t ∈ Ioo 0 δ₀ ∧ ¬ ContDiffAt ℝ 1 (g i) t}) ∪
    {t | t ∈ Ioo 0 δ₀ ∧ ¬ ContinuousAt m t}
  have hB : B.Finite :=
    (finite_iUnion fun i ↦ (hg i).finite_not_contDiffAt (DefSet₁.Ioo 0 δ₀) isOpen_Ioo).union
      (hm.finite_not_continuousAt (DefSet₁.Ioo 0 δ₀) isOpen_Ioo)
  obtain ⟨δ₁, hδ₁, hδ₁₀, hδ₁B⟩ := exists_Ioo_notMem_of_finite hB hδ₀.1
  -- monotonicity signs of the coordinates
  choose δi hδi hcase using fun i ↦ ((hg i).defSet₁_hasDerivAt_nonneg).germ hδ₁
  let σ : Fin p → ℝ := fun i ↦ if Ioo 0 (δi i) ⊆ {t | ∃ L, 0 ≤ L ∧ HasDerivAt (g i) L t} then 1 else -1
  obtain ⟨δ, hδ, hδδ₁, hδi'⟩ := exists_pos_le_forall δi (fun i ↦ (hδi i).1) hδ₁
  have hsub0 : Ioo 0 δ ⊆ Ioo 0 δ₀ := Ioo_subset_Ioo_right (hδδ₁.trans hδ₁₀)
  have hgC : ∀ i, ∀ t ∈ Ioo 0 δ, ContDiffAt ℝ 1 (g i) t := fun i t ht ↦ by
    by_contra h
    exact hδ₁B t ⟨ht.1, ht.2.trans_le hδδ₁⟩ (Or.inl (mem_iUnion.mpr ⟨i, hsub0 ht, h⟩))
  have hmC : ∀ t ∈ Ioo 0 δ, ContinuousAt m t := fun t ht ↦ by
    by_contra h
    exact hδ₁B t ⟨ht.1, ht.2.trans_le hδδ₁⟩ (Or.inr ⟨hsub0 ht, h⟩)
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i ↦ by
    by_cases h : Ioo 0 (δi i) ⊆ {t | ∃ L, 0 ≤ L ∧ HasDerivAt (g i) L t} <;> simp [σ, h]
  have hσd : ∀ i, ∀ t ∈ Ioo 0 δ, 0 ≤ σ i * deriv (g i) t := fun i t ht ↦ by
    have hd := ((hgC i t ht).differentiableAt one_ne_zero).hasDerivAt
    have hti : t ∈ Ioo 0 (δi i) := ⟨ht.1, ht.2.trans_le (hδi' i)⟩
    by_cases h : Ioo 0 (δi i) ⊆ {t | ∃ L, 0 ≤ L ∧ HasDerivAt (g i) L t}
    · obtain ⟨L, hL, hL'⟩ := h hti
      simp only [σ, h, ite_true, one_mul, hL'.deriv]
      exact hL
    · have hdisj := (hcase i).resolve_left h
      have hneg : deriv (g i) t < 0 := by
        by_contra hnn
        exact Set.disjoint_left.mp hdisj hti ⟨_, not_lt.mp hnn, hd⟩
      simp only [σ, h, ite_false]
      linarith
  -- the curve `X` near `0⁺`
  let X' : ℝ → 𝔼 p := fun t ↦ WithLp.toLp 2 (fun i ↦ deriv (g i) t)
  have hXd : ∀ t ∈ Ioo 0 δ, HasDerivAt X (X' t) t := fun t ht ↦
    hasDerivAt_toLp fun i ↦ ((hgC i t ht).differentiableAt one_ne_zero).hasDerivAt
  have hgCo : ∀ i, ContDiffOn ℝ 1 (g i) (Ioo 0 δ) := fun i t ht ↦ (hgC i t ht).contDiffWithinAt
  have hXC : ContDiffOn ℝ 1 X (Ioo 0 δ) :=
    (EuclideanSpace.equiv (Fin p) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hgCo)
  have hX'C : ContinuousOn X' (Ioo 0 δ) :=
    (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
      (hgCo i).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
  have hmCo : ContinuousOn m (Ioo 0 δ) := fun t ht ↦ (hmC t ht).continuousWithinAt
  have hXT : ∀ t ∈ Ioo 0 δ, t ∈ T := fun t ht ↦ hsubT (hsub0 ht)
  -- key inequality `1 ≤ m t ‖X' t‖` on `(0, δ)`, from the chain rule along `X`
  have hkey : ∀ t ∈ Ioo 0 δ, 1 ≤ m t * ‖X' t‖ := by
    intro t₀ ht₀
    set c := t₀ / 2
    set d := (t₀ + δ) / 2
    have hcd : c < d := by simp only [c, d]; linarith [ht₀.2]
    have hIcc : Icc c d ⊆ Ioo 0 δ := fun t ht ↦
      ⟨lt_of_lt_of_le (by simp only [c]; linarith [ht₀.1]) ht.1,
        lt_of_le_of_lt ht.2 (by simp only [d]; linarith [ht₀.2])⟩
    have hmaps : ∀ r ∈ Ioo (0 : ℝ) 1, c + r * (d - c) ∈ Ioo 0 δ := fun r hr ↦
      hIcc (Ioo_subset_Icc_self (affine_mem_Ioo hcd hr))
    have hcr := hc.chainRule _ (absolutelyContinuousOnInterval_reparam hXC hcd.le hIcc)
    have hcont : ContinuousOn (fun r ↦ m (c + r * (d - c)) * ‖X' (c + r * (d - c))‖) (Ioo 0 1) :=
      (hmCo.comp (by fun_prop) hmaps).mul ((hX'C.comp (by fun_prop) hmaps).norm)
    have h := forall_le_of_ae_of_continuousOn isOpen_Ioo hcont (hcr.mono fun r hr hrU ↦ by
      obtain ⟨-, hall⟩ := hr (Ioo_subset_Icc_self hrU)
      have htδ := hmaps r hrU
      set t := c + r * (d - c)
      obtain ⟨-, hft, hV, -⟩ := hXV t (hXT t htδ) htδ.1
      have e1 := hall (V t) hV
      rw [deriv_reparam (hXd t htδ).differentiableAt, (hXd t htδ).deriv] at e1
      have e3 : |deriv (f ∘ fun r ↦ X (c + r * (d - c))) r| = |d - c| := by
        refine abs_deriv_eq_of_abs_eq (a := c) (k := d - c) ?_ htδ.1 ?_
        · have hγc : ContinuousAt (fun r ↦ X (c + r * (d - c))) r :=
            ContinuousAt.comp (f := fun r : ℝ ↦ c + r * (d - c)) (g := X) (x := r)
              (hXd t htδ).continuousAt (by fun_prop)
          exact hfc.continuousAt.comp hγc
        · filter_upwards [isOpen_Ioo.mem_nhds hrU] with r' hr'
          exact (hXV _ (hXT _ (hmaps r' hr')) (hmaps r' hr').1).2.1
      rw [e1, inner_smul_right, abs_mul, abs_of_pos (sub_pos.mpr hcd)] at e3
      have : |⟪V t, X' t⟫| = 1 := by
        have := mul_left_cancel₀ (sub_pos.mpr hcd).ne' (e3.trans (mul_one _).symm)
        exact this
      calc (1 : ℝ) = |⟪V t, X' t⟫| := this.symm
        _ ≤ ‖V t‖ * ‖X' t‖ := abs_real_inner_le_norm _ _)
    have hr₀ : (t₀ - c) / (d - c) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos (by simp only [c]; linarith [ht₀.1]) (sub_pos.mpr hcd)
      · rw [div_lt_one (sub_pos.mpr hcd)]; simp only [c, d]; linarith [ht₀.2]
    have := h _ hr₀
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hcd).ne', add_sub_cancel] at this
  -- the compactified monotone coordinates `Y i = σ i h (g i)`, `h u = u / √(1 + u²)`
  let h : ℝ → ℝ := fun u ↦ u / √(1 + u ^ 2)
  let h' : ℝ → ℝ := fun u ↦ 1 / ((1 + u ^ 2) * √(1 + u ^ 2))
  have hh'pos : ∀ u, 0 < h' u := fun u ↦ by
    have : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  let Y : Fin p → ℝ → ℝ := fun i t ↦ σ i * h (g i t)
  have hYd : ∀ i, ∀ t ∈ Ioo 0 δ, HasDerivAt (Y i) (σ i * (h' (g i t) * deriv (g i) t)) t :=
    fun i t ht ↦ ((hasDerivAt_div_sqrt (g i t)).comp t
      ((hgC i t ht).differentiableAt one_ne_zero).hasDerivAt).const_mul (σ i)
  have hYd' : ∀ i, ∀ t ∈ Ioo 0 δ, σ i * (h' (g i t) * deriv (g i) t) = h' (g i t) * |deriv (g i) t| :=
    fun i t ht ↦ by
      have h1 := hσd i t ht
      rcases hσ i with e | e <;> rw [e] at h1 ⊢
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
  have hYmono : ∀ i, MonotoneOn (Y i) (Ioo 0 δ) := fun i ↦ by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ) ?_ ?_ ?_
    · exact fun t ht ↦ (hYd i t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun t ht ↦ (hYd i t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hYd i t ht).deriv, hYd' i t ht]
      exact mul_nonneg (hh'pos _).le (abs_nonneg _)
  have hYbdd : ∀ i, BddBelow (Y i '' Ioo 0 δ) := fun i ↦ by
    refine ⟨-1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h2 : |Y i t| = |h (g i t)| := by
      rcases hσ i with e | e <;> simp [Y, e, abs_neg]
    linarith [neg_abs_le (Y i t), abs_div_sqrt_le (g i t)]
  let cY : Fin p → ℝ := fun i ↦ sInf (Y i '' Ioo 0 δ)
  have hYlim : ∀ i, Tendsto (Y i) (𝓝[>] 0) (𝓝 (cY i)) := fun i ↦
    (hYmono i).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hδ) (hYbdd i)
  -- the desingularising function
  let Ψ : ℝ → ℝ := fun t ↦ ∑ i, (Y i t - cY i)
  let φ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else Ψ t
  have hφΨ : ∀ t, 0 < t → φ t = Ψ t := fun t ht ↦ by simp [φ, not_le.mpr ht]
  have hΨd : ∀ t ∈ Ioo 0 δ, HasDerivAt Ψ (∑ i, h' (g i t) * |deriv (g i) t|) t := fun t ht ↦ by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hYd i t ht).sub_const (cY i)
    rw [Finset.sum_congr rfl fun i _ ↦ (hYd' i t ht).symm]
    simpa [Ψ] using this
  have hφd : ∀ t ∈ Ioo 0 δ, HasDerivAt φ (∑ i, h' (g i t) * |deriv (g i) t|) t := fun t ht ↦
    (hΨd t ht).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds (show t ∈ Ioi 0 from ht.1)) fun t' ht' ↦ hφΨ t' ht')
  have hφ'ge : ∀ t ∈ Ioo 0 δ, ‖X' t‖ ≤ ω (X t) * deriv φ t := fun t ht ↦ by
    rw [(hφd t ht).deriv, Finset.mul_sum]
    refine (norm_toLp_le_sum_abs _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hgi : |g i t| ≤ ‖X t‖ := PiLp.norm_apply_le (X t) i
    have hu : g i t ^ 2 ≤ ‖X t‖ ^ 2 := sq_le_sq' (by linarith [neg_abs_le (g i t)])
      ((le_abs_self _).trans hgi)
    have h1 := one_le_mul_deriv_div_sqrt hu
    have h2 := abs_nonneg (deriv (g i) t)
    calc |deriv (g i) t| ≤ ((1 + ‖X t‖ ^ 2) ^ 2 * h' (g i t)) * |deriv (g i) t| :=
          le_mul_of_one_le_left h2 h1
      _ = ω (X t) * (h' (g i t) * |deriv (g i) t|) := by simp only [ω]; ring
  have hωpos : ∀ y, 0 < ω y := fun y ↦ by positivity
  have hφ'pos : ∀ t ∈ Ioo 0 δ, 0 < deriv φ t := fun t ht ↦ by
    by_contra hneg
    have h1 := hφ'ge t ht
    have h2 := hkey t ht
    have h3 : ‖X' t‖ ≤ 0 := h1.trans (mul_nonpos_of_nonneg_of_nonpos (hωpos _).le (not_lt.mp hneg))
    have h4 : ‖X' t‖ = 0 := le_antisymm h3 (norm_nonneg _)
    rw [h4, mul_zero] at h2
    linarith
  have hΨnn : ∀ t ∈ Ioo 0 δ, 0 ≤ Ψ t := fun t ht ↦
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (csInf_le (hYbdd i) ⟨t, ht, rfl⟩)
  have hφC : ContDiffOn ℝ 1 φ (Ioo 0 δ) := by
    have hΨC : ContDiffOn ℝ 1 Ψ (Ioo 0 δ) :=
      ContDiffOn.sum fun i _ ↦
        ((contDiffOn_const.mul (contDiff_div_sqrt.comp_contDiffOn (hgCo i))).sub contDiffOn_const)
    exact hΨC.congr fun t ht ↦ hφΨ t ht.1
  have hφmono : StrictMonoOn φ (Ioo 0 δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 δ) hφC.continuousOn (by rwa [interior_Ioo])
  refine ⟨δ, hδ, φ, ?_, by simp [φ], ?_, ?_, hφC, hφ'pos, ?_⟩
  · -- definability
    have hΨdef : DefFun S (fun w : Fin 1 → ℝ ↦ Ψ (w 0)) := by
      refine DefFun.sum Finset.univ fun i _ ↦ ((DefFun.const (σ i)).mul ?_).sub (DefFun.const _)
      exact (DefFun.div (hg i) (((DefFun.const 1).add ((hg i).mul (hg i))).sqrt)).congr
        fun w ↦ by simp only [h, sq]
    exact (DefFun.ite (p := {w : Fin 1 → ℝ | w 0 ≤ 0})
      (DefSet.le_fun (DefFun.proj 0) (DefFun.const 0)) (DefFun.const 0) hΨdef).congr fun w ↦ rfl
  · -- continuity at `0⁺`
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have h0 : φ 0 = ∑ i : Fin p, (cY i - cY i) := by simp [φ]
    rw [h0]
    refine (tendsto_finsetSum _ fun i _ ↦ (hYlim i).sub_const (cY i)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun t ht ↦ (hφΨ t ht).symm
  · -- strict monotonicity on `[0, ρ)`
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with h0 | h0
    · subst h0
      have hb' : b ∈ Ioo 0 δ := ⟨hab, hb.2⟩
      have hb2 : b / 2 ∈ Ioo 0 δ := ⟨by linarith [hb'.1], by linarith [hb'.1, hb'.2]⟩
      calc φ 0 = 0 := by simp [φ]
        _ ≤ φ (b / 2) := by rw [hφΨ _ hb2.1]; exact hΨnn _ hb2
        _ < φ b := hφmono hb2 hb' (by linarith [hb'.1])
    · exact hφmono ⟨h0, ha.2⟩ ⟨h0.trans hab, hb.2⟩ hab
  · -- the inequality
    intro x hx h0 hρ v hv
    have ht : |f x| ∈ Ioo 0 δ := ⟨h0, hρ⟩
    have hmin := (hXV _ (hXT _ ht) h0).2.2.2 x hx rfl v hv
    calc (1 : ℝ) ≤ m |f x| * ‖X' |f x|‖ := hkey _ ht
      _ ≤ m |f x| * (ω (X |f x|) * deriv φ |f x|) :=
        mul_le_mul_of_nonneg_left (hφ'ge _ ht) (norm_nonneg _)
      _ = (‖V |f x|‖ * ω (X |f x|)) * deriv φ |f x| := by ring
      _ ≤ (‖v‖ * ω x) * deriv φ |f x| := mul_le_mul_of_nonneg_right hmin (hφ'pos _ ht).le

/-- **Nonsmooth Kurdyka–Łojasiewicz inequality for conservative fields** (arXiv:1909.10300v4, Theorem 7,
th:KLinequality). If `D` is a conservative field for `f` and `f`, `D` are definable in an o-minimal structure
`S`, there are `ρ > 0`, a definable `φ` with `φ 0 = 0`, continuous at `0` from the right, strictly increasing on
`[0, ρ)` and `C¹` on `(0, ρ)`, and a continuous definable `χ : ℝ → (0, ρ)`, such that
`‖v‖ φ'(|f x|) ≥ 1` for all `x` with `0 < |f x| ≤ χ ‖x‖` and all `v ∈ D x`. -/
theorem exists_KL {p : ℕ} {S : Real.OMinimalStructure} {D : (𝔼 p) → Set (𝔼 p)}
    {f : (𝔼 p) → ℝ} (hc : IsConservativeFieldFor D f) (hD : IsDefinableSetValued S D)
    (hf : IsDefinableFunIn S f) :
    ∃ ρ > 0, ∃ φ : ℝ → ℝ, DefFun₁ S φ ∧ φ 0 = 0 ∧ ContinuousWithinAt φ (Ici 0) 0 ∧
      StrictMonoOn φ (Ico 0 ρ) ∧ ContDiffOn ℝ 1 φ (Ioo 0 ρ) ∧
      ∃ χ : ℝ → ℝ, DefFun₁ S χ ∧ Continuous χ ∧ (∀ r, 0 < χ r) ∧ (∀ r, χ r < ρ) ∧
        ∀ x, 0 < |f x| → |f x| ≤ χ ‖x‖ → ∀ v ∈ D x, 1 ≤ ‖v‖ * deriv φ |f x| := by
  classical
  obtain ⟨ρ, hρ, φ, hφdef, hφ0, hφc, hφmono, hφC, hφ'pos, hW⟩ := exists_KL_weighted hc hD hf
  set a := ρ / 2 with ha_def
  have ha : 0 < a := by positivity
  have haρ : a < ρ := by linarith
  have hIcc : Icc 0 a ⊆ Ico 0 ρ := fun t ht ↦ ⟨ht.1, ht.2.trans_lt haρ⟩
  have hφpos : ∀ t ∈ Ioo 0 ρ, 0 < φ t := fun t ht ↦
    hφ0 ▸ hφmono ⟨le_rfl, hρ⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hφnn : ∀ t ∈ Ico 0 ρ, 0 ≤ φ t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hφ0]
    · exact (hφpos t ⟨h, ht.2⟩).le
  have hφcont : ContinuousOn φ (Icc 0 a) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · subst h; exact hφc.mono Icc_subset_Ici_self
    · exact (hφC.continuousOn.continuousAt
        (Ioo_mem_nhds h (ht.2.trans_lt haρ))).continuousWithinAt
  have hφa : 0 < φ a := hφpos a ⟨ha, haρ⟩
  -- the inverse of `φ` on `[0, a]`
  have hsurj : ∀ u ∈ Icc 0 (φ a), ∃ y ∈ Icc 0 a, φ y = u := fun u hu ↦
    intermediate_value_Icc ha.le hφcont (by rwa [hφ0])
  let ψ : ℝ → ℝ := Function.invFunOn φ (Icc 0 a)
  have hψmem : ∀ u ∈ Icc 0 (φ a), ψ u ∈ Icc 0 a := fun u hu ↦ Function.invFunOn_mem (hsurj u hu)
  have hψeq : ∀ u ∈ Icc 0 (φ a), φ (ψ u) = u := fun u hu ↦ Function.invFunOn_eq (hsurj u hu)
  -- the level bound `c r ≤ φ a`, small enough for the weight `(1 + r²)²`
  set k := min (φ a) 1 with hk_def
  have hk : 0 < k := lt_min hφa one_pos
  let c : ℝ → ℝ := fun r ↦ k / (4 * (1 + r ^ 2) ^ 4)
  have hcpos : ∀ r, 0 < c r := fun r ↦ by positivity
  have hcle : ∀ r, c r ≤ φ a := fun r ↦ by
    have h1 : 1 ≤ 4 * (1 + r ^ 2) ^ 4 := by
      nlinarith [one_le_pow₀ (by nlinarith : (1 : ℝ) ≤ 1 + r ^ 2) (n := 4)]
    calc c r ≤ k / 1 := div_le_div_of_nonneg_left hk.le one_pos h1
      _ = k := div_one k
      _ ≤ φ a := min_le_left _ _
  have hcI : ∀ r, c r ∈ Icc 0 (φ a) := fun r ↦ ⟨(hcpos r).le, hcle r⟩
  let χ₁ : ℝ → ℝ := fun r ↦ ψ (c r)
  have hχ₁I : ∀ r, χ₁ r ∈ Icc 0 a := fun r ↦ hψmem _ (hcI r)
  have hχ₁φ : ∀ r, φ (χ₁ r) = c r := fun r ↦ hψeq _ (hcI r)
  have hχ₁pos : ∀ r, 0 < χ₁ r := fun r ↦ by
    rcases (hχ₁I r).1.eq_or_lt with h | h
    · have := hχ₁φ r; rw [← h, hφ0] at this; linarith [hcpos r]
    · exact h
  have hχ₁cont : Continuous χ₁ := by
    let e : Icc 0 a → ℝ := fun y ↦ φ y
    have he : StrictMono e := fun y z hyz ↦ hφmono (hIcc y.2) (hIcc z.2) hyz
    have hrange : range e = Icc 0 (φ a) := by
      ext u
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨hφnn _ (hIcc y.2), (hφmono.monotoneOn (hIcc y.2) (hIcc ⟨ha.le, le_rfl⟩) y.2.2)⟩
      · intro hu
        obtain ⟨y, hy, hyu⟩ := hsurj u hu
        exact ⟨⟨y, hy⟩, hyu⟩
    have hemb := he.isEmbedding_of_ordConnected (by rw [hrange]; exact ordConnected_Icc)
    let G : ℝ → Icc 0 a := fun r ↦ ⟨χ₁ r, hχ₁I r⟩
    have hG : Continuous G := by
      rw [hemb.isInducing.continuous_iff]
      have : e ∘ G = c := funext hχ₁φ
      rw [this]
      exact continuous_const.div (f := fun _ : ℝ ↦ k) (g := fun r : ℝ ↦ 4 * (1 + r ^ 2) ^ 4)
        (by fun_prop) fun r ↦ by positivity
    exact continuous_subtype_val.comp hG
  -- `χ`
  let χ : ℝ → ℝ := fun r ↦ min (χ₁ r) (1 / (1 + r ^ 2))
  -- `φ̂ = √φ`
  refine ⟨ρ, hρ, fun t ↦ √(φ t), hφdef.sqrt, by simp [hφ0], ?_, ?_, ?_, χ, ?_, ?_, ?_, ?_, ?_⟩
  · have := (Real.continuous_sqrt.continuousAt (x := φ 0)).comp_continuousWithinAt hφc
    exact this
  · intro s hs t ht hst
    exact Real.sqrt_lt_sqrt (hφnn s hs) (hφmono hs ht hst)
  · exact hφC.sqrt fun t ht ↦ (hφpos t ht).ne'
  · -- definability of `χ`
    have hφn : DefFun S (fun w : Option (Fin 1) → ℝ ↦ φ (w none)) :=
      hφdef.comp (F := fun w _ ↦ w none) fun _ ↦ DefFun.proj none
    have hr : DefFun S (fun w : Option (Fin 1) → ℝ ↦ w (some 0)) := DefFun.proj (some 0)
    have hP1 := (DefFun.const 1).add (hr.mul hr)
    have hP : DefFun S (fun w : Option (Fin 1) → ℝ ↦ 4 * (1 + w (some 0) ^ 2) ^ 4) :=
      ((DefFun.const 4).mul (((hP1.mul hP1).mul hP1).mul hP1)).congr fun w ↦ by ring
    have hχ₁d : DefFun S (fun w : Fin 1 → ℝ ↦ χ₁ (w 0)) := by
      refine DefFun.of_graph ((DefSet.le_fun (DefFun.const 0) (DefFun.proj none)).inter
        ((DefSet.le_fun (DefFun.proj none) (DefFun.const a)).inter
          (DefSet.eq_fun (hφn.mul hP) (DefFun.const k)))) fun w ↦ ?_
      simp only [mem_inter_iff, mem_ofPred_eq, Function.comp_apply]
      have hPpos : 0 < 4 * (1 + w (some 0) ^ 2) ^ 4 := by positivity
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hφy : φ (w none) = c (w (some 0)) := by
          simp only [c]; rw [eq_div_iff hPpos.ne']; exact h3
        exact hφmono.injOn (hIcc (hχ₁I _)) (hIcc ⟨h1, h2⟩) ((hχ₁φ _).trans hφy.symm)
      · intro h
        rw [← h]
        refine ⟨(hχ₁I _).1, (hχ₁I _).2, ?_⟩
        rw [hχ₁φ]
        simp only [c]
        field_simp
    have hinv : DefFun S (fun w : Fin 1 → ℝ ↦ 1 / (1 + w 0 ^ 2)) :=
      (DefFun.div (DefFun.const 1) ((DefFun.const 1).add ((DefFun.proj 0).mul (DefFun.proj 0)))).congr
        fun w ↦ by rw [sq]
    exact ((hχ₁d.neg.max hinv.neg).neg).congr fun w ↦ by
      simp only [χ]; rw [max_neg_neg, neg_neg]
  · exact hχ₁cont.min (continuous_const.div (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun r : ℝ ↦ 1 + r ^ 2)
      (by fun_prop) fun r ↦ by positivity)
  · exact fun r ↦ lt_min (hχ₁pos r) (by positivity)
  · exact fun r ↦ (min_le_left _ _).trans_lt ((hχ₁I r).2.trans_lt haρ)
  · intro x h0 hle v hv
    set t := |f x|
    set r := ‖x‖
    have ht1 : t ≤ χ₁ r := hle.trans (min_le_left _ _)
    have ht2 : t ≤ 1 / (1 + r ^ 2) := hle.trans (min_le_right _ _)
    have htI : t ∈ Icc 0 a := ⟨h0.le, ht1.trans (hχ₁I r).2⟩
    have htρ : t ∈ Ioo 0 ρ := ⟨h0, htI.2.trans_lt haρ⟩
    have hr0 : 0 ≤ r := norm_nonneg _
    have hrt : r * t ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at ht2
      nlinarith
    have hw := hW x hrt h0 htρ.2 v hv
    have hφt : φ t ≤ c r := (hχ₁φ r) ▸ hφmono.monotoneOn (hIcc htI) (hIcc (hχ₁I r)) ht1
    have hpos := hφpos t htρ
    have hq : 0 < √(φ t) := Real.sqrt_pos.mpr hpos
    have hd : HasDerivAt (fun t ↦ √(φ t)) (deriv φ t / (2 * √(φ t))) t :=
      ((hφC.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds htρ.1 htρ.2)).hasDerivAt.sqrt
        hpos.ne'
    rw [hd.deriv]
    -- `2 (1 + r²)² √(φ t) ≤ 1`
    set Ω := (1 + r ^ 2) ^ 2
    have hΩ : 0 < Ω := by positivity
    have h2 : (2 * Ω * √(φ t)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      have : (2 * Ω) ^ 2 * c r = k := by
        simp only [c, Ω]; field_simp; ring
      calc (2 * Ω) ^ 2 * φ t ≤ (2 * Ω) ^ 2 * c r := mul_le_mul_of_nonneg_left hφt (by positivity)
        _ = k := this
        _ ≤ 1 := min_le_right _ _
    have h3 : 2 * Ω * √(φ t) ≤ 1 := by
      nlinarith [sq_nonneg (2 * Ω * √(φ t) - 1), mul_pos (mul_pos two_pos hΩ) hq]
    have hvφ : 0 ≤ ‖v‖ * deriv φ t := mul_nonneg (norm_nonneg _) (hφ'pos t htρ).le
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h3 hvφ]

end SVaiterLib.Conservative
