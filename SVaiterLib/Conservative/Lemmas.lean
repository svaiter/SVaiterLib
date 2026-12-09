import Mathlib
import SVaiterLib.Conservative.Basic
import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

/-!
# Conservative fields: elementary facts

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient method and deep
learning*, arXiv:1909.10300v4, §2–§3.1.

Small facts on set valued maps (closed graph, local boundedness) and on the primary definition
`SVaiterLib.Conservative.IsConservativeFieldFor`.

## Main results

* `HasClosedGraph.mem_of_tendsto`, `hasClosedGraph_of_seq`, `HasClosedGraph.isClosed_apply`: closed graphs.
* `LocallyBounded.exists_subseq_tendsto_mem`: Bolzano–Weierstrass for a locally bounded map with closed graph.
* `IsConservativeFieldFor.mono`: a smaller map with closed graph and nonempty values is conservative.
* `IsConservativeFieldFor.convexHull`: `x ↦ conv (D x)` is conservative for `f` when `D` is.
* `IsConservativeFieldFor.add_const`, `IsConservativeFieldFor.neg`.
-/

open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise

namespace SVaiterLib.Conservative

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D : X → Set Y}

/-- Closed graph, filter form: if `x i → x₀`, `v i → v₀` and eventually `v i ∈ D (x i)`, then `v₀ ∈ D x₀`. -/
theorem HasClosedGraph.mem_of_tendsto (hD : HasClosedGraph D) {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → X} {v : ι → Y} {x₀ : X} {v₀ : Y} (hx : Tendsto x l (𝓝 x₀)) (hv : Tendsto v l (𝓝 v₀))
    (hmem : ∀ᶠ i in l, v i ∈ D (x i)) : v₀ ∈ D x₀ :=
  have h : IsClosed {p : X × Y | p.2 ∈ D p.1} := hD
  h.mem_of_tendsto (hx.prodMk_nhds hv) hmem

/-- A map with closed graph has closed values. -/
theorem HasClosedGraph.isClosed_apply (hD : HasClosedGraph D) (x : X) : IsClosed (D x) :=
  hD.preimage (Continuous.prodMk_right x)

/-- Sequential criterion for a closed graph. -/
theorem hasClosedGraph_of_seq [FirstCountableTopology X] [FirstCountableTopology Y]
    (h : ∀ (x : ℕ → X) (v : ℕ → Y) (x₀ : X) (v₀ : Y), Tendsto x atTop (𝓝 x₀) →
      Tendsto v atTop (𝓝 v₀) → (∀ n, v n ∈ D (x n)) → v₀ ∈ D x₀) :
    HasClosedGraph D :=
  isSeqClosed_iff_isClosed.1 fun _ q hp hq ↦
    h _ _ _ _ ((continuous_fst.tendsto q).comp hq) ((continuous_snd.tendsto q).comp hq) hp

end General

section Bounded

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

theorem LocallyBounded.mono {D D' : X → Set Y} (hD : LocallyBounded D) (h : ∀ x, D' x ⊆ D x) :
    LocallyBounded D' := fun x ↦
  let ⟨U, hU, hB⟩ := hD x
  ⟨U, hU, hB.subset (iUnion₂_mono fun y _ ↦ h y)⟩

/-- **Bolzano–Weierstrass** for a locally bounded set valued map with closed graph: if `x n → x₀` and
`v n ∈ D (x n)`, a subsequence of `v` converges to some `a ∈ D x₀`. -/
theorem LocallyBounded.exists_subseq_tendsto_mem [ProperSpace Y] {D : X → Set Y}
    (hD : LocallyBounded D) (hG : HasClosedGraph D) {x : ℕ → X} {v : ℕ → Y} {x₀ : X}
    (hx : Tendsto x atTop (𝓝 x₀)) (hv : ∀ n, v n ∈ D (x n)) :
    ∃ a ∈ D x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 a) := by
  obtain ⟨U, hU, hB⟩ := hD x₀
  have hfreq : ∃ᶠ n in atTop, v n ∈ ⋃ y ∈ U, D y :=
    ((hx.eventually hU).mono fun n hn ↦ mem_biUnion hn (hv n)).frequently
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded hB hfreq
  exact ⟨a, hG.mem_of_tendsto (hx.comp hφ.tendsto_atTop) hlim (.of_forall fun n ↦ hv (φ n)),
    φ, hφ, hlim⟩

end Bounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Monotonicity**: a set valued map `D' ⊆ D` with closed graph and nonempty values is a conservative field
for `f` when `D` is (compact values and local boundedness are inherited from `D`). -/
theorem IsConservativeFieldFor.mono {D D' : E → Set E} {f : E → ℝ} (hD : IsConservativeFieldFor D f)
    (hsub : ∀ x, D' x ⊆ D x) (hG : HasClosedGraph D') (hne : ∀ x, (D' x).Nonempty) :
    IsConservativeFieldFor D' f where
  locallyBounded := hD.locallyBounded.mono hsub
  hasClosedGraph := hG
  nonempty := hne
  isCompact x := (hD.isCompact x).of_isClosed_subset (hG.isClosed_apply x) (hsub x)
  locallyLipschitz := hD.locallyLipschitz
  chainRule γ hγ := (hD.chainRule γ hγ).mono fun _ ht h0 ↦
    ⟨(ht h0).1, fun v hv ↦ (ht h0).2 v (hsub _ hv)⟩

/-- The convex hull of a locally bounded map with closed graph and compact values has closed graph
(finite dimension; Carathéodory / Hahn–Banach). -/
theorem HasClosedGraph.convexHull [FiniteDimensional ℝ E] {D : E → Set E} (hG : HasClosedGraph D)
    (hB : LocallyBounded D) (hK : ∀ x, IsCompact (D x)) :
    HasClosedGraph fun x ↦ convexHull ℝ (D x) := by
  refine hasClosedGraph_of_seq fun x w x₀ w₀ hx hw hmem ↦ ?_
  obtain ⟨U, hU, hBU⟩ := hB x₀
  obtain ⟨R, hR⟩ := hBU.subset_closedBall (0 : E)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually hU)
  have hxN : Tendsto (fun n ↦ x (n + N)) atTop (𝓝 x₀) := hx.comp (tendsto_add_atTop_nat N)
  exact VariationalAnalysis.mem_convexHull_of_tendsto (hK x₀) (isCompact_closedBall (0 : E) R)
    (T := fun n ↦ D (x (n + N)))
    (fun n ↦ (subset_biUnion_of_mem (u := D) (hN (n + N) (Nat.le_add_left N n))).trans hR)
    (fun n ↦ hmem (n + N)) (hw.comp (tendsto_add_atTop_nat N))
    fun hφ ha hlim ↦ hG.mem_of_tendsto (hxN.comp hφ.tendsto_atTop) hlim (.of_forall ha)

private lemma isLinearMap_inner_left (w : E) : IsLinearMap ℝ fun v : E ↦ ⟪v, w⟫ :=
  ⟨fun a b ↦ inner_add_left a b w, fun c a ↦ real_inner_smul_left a w c⟩

/-- **Convex hull of a conservative field** (finite dimension): if `D` is a conservative field for `f`, so is
`x ↦ conv (D x)`. The chain rule is linear in `v`; the closed graph uses local boundedness. -/
theorem IsConservativeFieldFor.convexHull [FiniteDimensional ℝ E] {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) : IsConservativeFieldFor (fun x ↦ convexHull ℝ (D x)) f where
  locallyBounded x :=
    let ⟨U, hU, hB⟩ := hD.locallyBounded x
    ⟨U, hU, (isBounded_convexHull.2 hB).subset
      (iUnion₂_subset fun y hy ↦ convexHull_mono (subset_biUnion_of_mem (u := D) hy))⟩
  hasClosedGraph := hD.hasClosedGraph.convexHull hD.locallyBounded hD.isCompact
  nonempty x := (hD.nonempty x).convexHull
  isCompact x := (hD.isCompact x).convexHull
  locallyLipschitz := hD.locallyLipschitz
  chainRule γ hγ := (hD.chainRule γ hγ).mono fun t ht h0 ↦ by
    refine ⟨(ht h0).1, fun v hv ↦ ?_⟩
    have hsub : D (γ t) ⊆ {v | ⟪v, deriv γ t⟫ = deriv (f ∘ γ) t} :=
      fun v hv ↦ ((ht h0).2 v hv).symm
    exact (convexHull_min hsub (convex_hyperplane (isLinearMap_inner_left _) _) hv).symm

/-- Adding a constant to the potential: `D` is conservative for `f + c` when it is for `f`. -/
theorem IsConservativeFieldFor.add_const {D : E → Set E} {f : E → ℝ} (hD : IsConservativeFieldFor D f)
    (c : ℝ) : IsConservativeFieldFor D (fun x ↦ f x + c) where
  locallyBounded := hD.locallyBounded
  hasClosedGraph := hD.hasClosedGraph
  nonempty := hD.nonempty
  isCompact := hD.isCompact
  locallyLipschitz x :=
    let ⟨K, t, ht, hl⟩ := hD.locallyLipschitz x
    ⟨K, t, ht, lipschitzOnWith_iff_dist_le_mul.2 fun a ha b hb ↦ by
      rw [dist_add_right]; exact lipschitzOnWith_iff_dist_le_mul.1 hl a ha b hb⟩
  chainRule γ hγ := (hD.chainRule γ hγ).mono fun t ht h0 ↦ by
    have hc : ((fun x ↦ f x + c) ∘ γ) = fun s ↦ (f ∘ γ) s + c := rfl
    refine ⟨hc ▸ (ht h0).1.add_const c, fun v hv ↦ ?_⟩
    rw [hc, deriv_add_const]; exact (ht h0).2 v hv

/-- Negation: `x ↦ -D x` is conservative for `-f` when `D` is conservative for `f`. -/
theorem IsConservativeFieldFor.neg {D : E → Set E} {f : E → ℝ} (hD : IsConservativeFieldFor D f) :
    IsConservativeFieldFor (fun x ↦ -D x) (fun x ↦ -f x) where
  locallyBounded x :=
    let ⟨U, hU, hB⟩ := hD.locallyBounded x
    ⟨U, hU, hB.neg.subset fun z hz ↦ by
      simp only [mem_iUnion, Set.mem_neg] at hz ⊢; exact hz⟩
  hasClosedGraph := by
    have : {p : E × E | p.2 ∈ -D p.1} = (fun p : E × E ↦ (p.1, -p.2)) ⁻¹' {p | p.2 ∈ D p.1} := rfl
    rw [HasClosedGraph, this]
    exact hD.hasClosedGraph.preimage (continuous_fst.prodMk continuous_snd.neg)
  nonempty x := (hD.nonempty x).neg
  isCompact x := (hD.isCompact x).neg
  locallyLipschitz x :=
    let ⟨K, t, ht, hl⟩ := hD.locallyLipschitz x
    ⟨K, t, ht, lipschitzOnWith_iff_dist_le_mul.2 fun a ha b hb ↦ by
      rw [dist_neg_neg]; exact lipschitzOnWith_iff_dist_le_mul.1 hl a ha b hb⟩
  chainRule γ hγ := (hD.chainRule γ hγ).mono fun t ht h0 ↦ by
    have hc : ((fun x ↦ -f x) ∘ γ) = fun s ↦ -(f ∘ γ) s := rfl
    refine ⟨hc ▸ (ht h0).1.neg, fun v hv ↦ ?_⟩
    rw [hc, show (fun s ↦ -(f ∘ γ) s) = -(f ∘ γ) from rfl, (ht h0).1.hasDerivAt.neg.deriv,
      (ht h0).2 (-v) hv, inner_neg_left, neg_neg]

end SVaiterLib.Conservative
