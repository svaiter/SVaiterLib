import SVaiterLib.Conservative.Tame.Definable

/-!
# Nonsmooth Morse–Sard theorem for definable conservative fields

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §4.4, Theorem 6 (th:morseSard).

## Main results

* `SVaiterLib.Conservative.finite_criticalValues`: **Theorem 6.** If `D : ℝ^p ⇉ ℝ^p` is a conservative field
  for `f : ℝ^p → ℝ` and `f`, `D` are definable in an o-minimal structure, the set of `D`-critical values
  `{f x | 0 ∈ D x}` is finite.

## Proof

The paper deduces Theorem 6 from the variational stratification (Theorem 5) and the definable Sard theorem. We
avoid stratifications. The set `V` of critical values is definable in `ℝ`, so it is finite unless it contains an
open interval `(a, b)`. By definable choice there is a definable `s : (a, b) → ℝ^p` with `0 ∈ D (s r)` and
`f (s r) = r`. Its coordinates are definable functions of one variable, hence `C¹` outside a finite set: `s` is
`C¹` on a neighbourhood of some `[c, d] ⊆ (a, b)`, `c < d`. The curve `γ r = s (c + r (d - c))`, `r ∈ [0, 1]`,
is Lipschitz, hence absolutely continuous, and the chain rule with `v = 0 ∈ D (γ r)` gives `(f ∘ γ)' = 0` almost
everywhere on `[0, 1]`, whereas `f (γ r) = c + r (d - c)` has derivative `d - c ≠ 0` on `(0, 1)`.

The section `Curves` holds the analytic helpers shared with `Tame/KL.lean` and `Tame/FiniteLength.lean`.
-/

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace SVaiterLib.Conservative

/-! ### Curves -/

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An open set of `ℝ` on which a property fails everywhere but holds almost everywhere is empty. -/
lemma eq_empty_of_ae_of_forall_not {U : Set ℝ} (hU : IsOpen U) {P : ℝ → Prop}
    (h : ∀ᵐ r, r ∈ U → P r) (hP : ∀ r ∈ U, ¬ P r) : U = ∅ := by
  refine (hU.measure_eq_zero_iff volume).mp (measure_mono_null (fun r hr ↦ ?_) (ae_iff.mp h))
  exact fun h' ↦ hP r hr (h' hr)

/-- A property `1 ≤ g r` that holds almost everywhere on an open set where `g` is continuous holds
everywhere there. -/
lemma forall_le_of_ae_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ} (hg : ContinuousOn g U)
    {c : ℝ} (h : ∀ᵐ r, r ∈ U → c ≤ g r) : ∀ r ∈ U, c ≤ g r := by
  by_contra hne
  push Not at hne
  obtain ⟨r, hrU, hr⟩ := hne
  have hV := eq_empty_of_ae_of_forall_not (hg.isOpen_inter_preimage hU isOpen_Iio)
    (h.mono fun r hr hrV ↦ hr hrV.1) (fun r hrV h' ↦ (not_le.mpr hrV.2) h')
  exact (eq_empty_iff_forall_notMem.mp hV) r ⟨hrU, hr⟩

/-- The affine reparametrisation `r ↦ c + r (d - c)` maps `[0, 1]` onto `[c, d]` when `c ≤ d`. -/
lemma affine_mem_Icc {c d r : ℝ} (hcd : c ≤ d) (hr : r ∈ Icc (0 : ℝ) 1) : c + r * (d - c) ∈ Icc c d :=
  ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩

lemma affine_mem_Ioo {c d r : ℝ} (hcd : c < d) (hr : r ∈ Ioo (0 : ℝ) 1) : c + r * (d - c) ∈ Ioo c d :=
  ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩

/-- A curve that is `C¹` on an open set `U ⊇ [c, d]` gives, after the affine reparametrisation
`[0, 1] → [c, d]`, a curve absolutely continuous on `[0, 1]`. -/
lemma absolutelyContinuousOnInterval_reparam {γ : ℝ → E} {U : Set ℝ} (hγ : ContDiffOn ℝ 1 γ U)
    {c d : ℝ} (hcd : c ≤ d) (hU : Icc c d ⊆ U) :
    AbsolutelyContinuousOnInterval (fun r ↦ γ (c + r * (d - c))) 0 1 := by
  have hc : ContDiffOn ℝ 1 (fun r ↦ γ (c + r * (d - c))) (Icc 0 1) :=
    (hγ.mono hU).comp (by fun_prop) fun r hr ↦ affine_mem_Icc hcd hr
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  exact LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le zero_le_one])

/-- Derivative of the reparametrised curve. -/
lemma deriv_reparam {γ : ℝ → E} {c d r : ℝ} (hγ : DifferentiableAt ℝ γ (c + r * (d - c))) :
    deriv (fun r ↦ γ (c + r * (d - c))) r = (d - c) • deriv γ (c + r * (d - c)) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ c + r * (d - c)) (d - c) r := by
    simpa using ((hasDerivAt_id r).mul_const (d - c)).const_add c
  exact (hγ.hasDerivAt.scomp r h1).deriv

end Curves

/-! ### Theorem 6 -/

local notation "𝔼" p => EuclideanSpace ℝ (Fin p)

/-- **Nonsmooth Morse–Sard theorem** (arXiv:1909.10300v4, Theorem 6, th:morseSard): if `D` is a conservative
field for `f` and `f`, `D` are definable in an o-minimal structure `S`, then the set of `D`-critical values
`{f x | 0 ∈ D x}` is finite. -/
theorem finite_criticalValues {p : ℕ} {S : Real.OMinimalStructure} {D : (𝔼 p) → Set (𝔼 p)}
    {f : (𝔼 p) → ℝ} (hc : IsConservativeFieldFor D f) (hD : IsDefinableSetValued S D)
    (hf : IsDefinableFunIn S f) : (f '' {x | (0 : 𝔼 p) ∈ D x}).Finite := by
  have hV : DefSet₁ S (f '' {x | (0 : 𝔼 p) ∈ D x}) := defSet_criticalValues hD hf
  by_contra hinf
  obtain ⟨a, b, hab, hsub⟩ :=
    hV.isFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset.mp hinf
  -- definable choice of a critical point on each level `r ∈ (a, b)`
  have hR : DefSet S {w : Fin 1 ⊕ Fin p → ℝ |
      WithLp.toLp 2 (0 : Fin p → ℝ) ∈ D (WithLp.toLp 2 (w ∘ Sum.inr)) ∧
        f (WithLp.toLp 2 (w ∘ Sum.inr)) = w (Sum.inl 0)} :=
    (hD.defSet (DefMap.var Sum.inr) (DefMap.const _)).inter
      (DefSet.eq_fun (hf.defFun (DefMap.var Sum.inr)) (DefFun.proj _))
  obtain ⟨s, hs, hsel⟩ := exists_defMap_skolem hR
  have hsel' : ∀ t ∈ Ioo a b, (0 : 𝔼 p) ∈ D (WithLp.toLp 2 (s ![t])) ∧
      f (WithLp.toLp 2 (s ![t])) = t := by
    intro t ht
    obtain ⟨x, hx0, hfx⟩ := hsub ht
    have := hsel ![t] ⟨x.ofLp, by simpa using ⟨hx0, hfx⟩⟩
    simpa using this
  -- the coordinates of the selection are `C¹` off a finite set
  let g : Fin p → ℝ → ℝ := fun i t ↦ s ![t] i
  have hg : ∀ i, DefFun₁ S (g i) := fun i ↦ DefFun₁.of_defFun (hs i)
  let B := ⋃ i, {t | t ∈ Ioo a b ∧ ¬ ContDiffAt ℝ 1 (g i) t}
  have hB : B.Finite :=
    finite_iUnion fun i ↦ (hg i).finite_not_contDiffAt (DefSet₁.Ioo a b) isOpen_Ioo
  let O := Ioo a b \ B
  have hO : IsOpen O := isOpen_Ioo.sdiff hB.isClosed
  obtain ⟨t₀, ht₀⟩ := ((Ioo_infinite hab).sdiff hB).nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t₀ ht₀
  set c := t₀ - ε / 2
  set d := t₀ + ε / 2
  have hcd : c < d := by simp only [c, d]; linarith
  have hIcc : Icc c d ⊆ O := by
    refine Subset.trans ?_ hball
    rw [← Real.closedBall_eq_Icc]
    exact Metric.closedBall_subset_ball (by linarith)
  let γ : ℝ → 𝔼 p := fun t ↦ WithLp.toLp 2 (s ![t])
  have hγ : ContDiffOn ℝ 1 γ O := by
    have h1 : ContDiffOn ℝ 1 (fun t ↦ s ![t]) O := contDiffOn_pi.mpr fun i t ht ↦ by
      by_contra hnc
      exact ht.2 (mem_iUnion.mpr ⟨i, ht.1, fun h ↦ hnc h.contDiffWithinAt⟩)
    exact (EuclideanSpace.equiv (Fin p) ℝ).symm.contDiff.comp_contDiffOn h1
  have hAC := absolutelyContinuousOnInterval_reparam hγ hcd.le hIcc
  have hcr := hc.chainRule _ hAC
  -- on `[0, 1]` the reparametrised curve stays at critical points, on level `c + r (d - c)`
  have hlev : ∀ r ∈ Icc (0 : ℝ) 1, (0 : 𝔼 p) ∈ D (γ (c + r * (d - c))) ∧
      f (γ (c + r * (d - c))) = c + r * (d - c) := fun r hr ↦
    hsel' _ (hIcc (affine_mem_Icc hcd.le hr)).1
  have hempty := eq_empty_of_ae_of_forall_not (U := Ioo (0 : ℝ) 1) isOpen_Ioo
    (P := fun r ↦ deriv (f ∘ fun r ↦ γ (c + r * (d - c))) r = 0)
    (hcr.mono fun r hr hrU ↦ by
      have := (hr (Ioo_subset_Icc_self hrU)).2 0 (hlev r (Ioo_subset_Icc_self hrU)).1
      simpa using this)
    (fun r hr ↦ by
      have heq : (f ∘ fun r ↦ γ (c + r * (d - c))) =ᶠ[𝓝 r] fun r ↦ c + r * (d - c) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun r' hr' ↦
          (hlev r' (Ioo_subset_Icc_self hr')).2
      rw [heq.deriv_eq]
      have h1 : HasDerivAt (fun r : ℝ ↦ c + r * (d - c)) (d - c) r := by
        simpa using ((hasDerivAt_id r).mul_const (d - c)).const_add c
      rw [h1.deriv]
      exact (sub_pos.mpr hcd).ne')
  exact (nonempty_Ioo.mpr zero_lt_one).ne_empty hempty

end SVaiterLib.Conservative
