import SVaiterLib.Conservative.Tame.MorseSard

/-!
# Nonsmooth Kurdyka–Łojasiewicz inequality for definable conservative fields

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §4.4, Theorem 7 (th:KLinequality).

## Main results

* `SVaiterLib.Conservative.exists_KL_of_norm_le`: **Theorem 7 on bounded sets.** If `D` is a conservative field
  for `f`, both definable, then for every `R` there are `ρ > 0` and a definable `φ`, `φ 0 = 0`, continuous at
  `0` from the right, strictly increasing on `[0, ρ)`, `C¹` on `(0, ρ)`, with
  `‖v‖ φ'(|f x|) ≥ 1` for all `x` with `‖x‖ ≤ R`, `0 < |f x| < ρ` and `v ∈ D x`.

The paper states Theorem 7 with a single `φ` valid on the unbounded region `{x | 0 < |f x| ≤ χ(‖x‖)}`, `χ`
continuous definable positive. That global form is **not** proved here; see the report in
`notes/conservative/`. The bounded form is the one used in the proof of Theorem 8.

## Proof (Kurdyka's argument with the chain rule instead of a projection formula)

Fix `R`. For `t > 0` let `m t = min {‖v‖ | v ∈ D x, ‖x‖ ≤ R, |f x| = t}` (attained: the constraint set is compact
by closed graph and local boundedness). By definable choice, pick definable `X t`, `V t` with `‖X t‖ ≤ R`,
`|f (X t)| = t`, `V t ∈ D (X t)`, `‖V t‖ = m t`. Near `0⁺`, the coordinates of `X` are `C¹` and monotone, and
`m` is continuous (one-variable o-minimality). Along `X`, `f (X t) = ± t`, so the chain rule gives
`1 = |⟪V t, X' t⟫| ≤ m t ‖X' t‖` almost everywhere, hence everywhere by continuity. With `σ i = ±1` the
monotonicity sign of `X i`, `φ t = ∑ i, (σ i X i t - lim_{0⁺} σ i X i)` is definable, and
`φ' = ∑ i, |X i'| ≥ ‖X'‖ ≥ 1 / m`. The curve `X` has finite length because its coordinates are monotone and
bounded, which is what makes `φ 0⁺ = 0`.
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

The paper's statement replaces `‖x‖ ≤ R, |f x| < ρ` by `0 < |f x| ≤ χ (‖x‖)` for a continuous definable
`χ > 0` and one `φ` for all `x`; that global form is not proved here. -/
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

end SVaiterLib.Conservative
