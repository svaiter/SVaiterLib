import SVaiterLib.Conservative.Basic

/-!
# Calculus of conservative mappings and conservative fields

Bolte, Pauwels, *Conservative set valued fields, automatic differentiation, stochastic gradient
method and deep learning*, arXiv:1909.10300v4, §3.3 (conservative mappings and their calculus).

## Main results

* `IsConservativeFieldFor.isConservativeMappingFor`: Remark 4 (rem:conservativeVectorMap).
* `isConservativeMappingFor_rowAggregate`: Lemma 3 (lem:DIjacobian), componentwise aggregation.
* `IsConservativeMappingFor.chainRuleAlong_rowField`,
  `IsConservativeMappingFor.isConservativeFieldFor_rowField`,
  `IsConservativeMappingFor.isConservativeFieldFor_rowField_of`: Lemma 4 (lem:projRowJacobian).
  The rows of a conservative mapping satisfy the chain rule; closed graph, nonempty compact values
  and local boundedness of the rows are not implied and are hypotheses (or follow from the same
  properties of the mapping).
* `IsConservativeMappingFor.comp`: Lemma 5 (lem:compositionJacobian).
* `chainRuleAlong_outerChainField`, `isConservativeFieldFor_outerChainField`: Lemma 6
  (lem:compositionSubgradient, outer chain rule), with `D_F` a locally bounded conservative mapping
  with closed graph and nonempty values.
* `IsConservativeFieldFor.add`, `IsConservativeFieldFor.smul`, `isConservativeFieldFor_sum`:
  Corollary 5 (c:sumRule, outer sum rule).

## Implementation notes

Closed graph and local boundedness of the composite fields come from one lemma,
`hasClosedGraph_image_aux`: the image of a locally bounded set valued map with closed graph by a
continuous map `(x, a) ↦ φ (x, a)` has closed graph (finite-dimensional, hence proper, spaces).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace SVaiterLib.Conservative

/-! ### Set valued maps: closed graph and local boundedness under images -/

section SetValuedAux

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Values of a set valued map with closed graph are closed. -/
theorem HasClosedGraph.isClosed_apply_aux {A : X → Set Y} (hA : HasClosedGraph A) (x : X) :
    IsClosed (A x) :=
  hA.preimage (Continuous.prodMk_right x)

/-- Values of a locally bounded set valued map are bounded. -/
theorem LocallyBounded.isBounded_apply_aux {A : X → Set Y} (hA : LocallyBounded A) (x : X) :
    Bornology.IsBounded (A x) := by
  obtain ⟨U, hU, hb⟩ := hA x
  exact hb.subset (subset_biUnion_of_mem (u := A) (mem_of_mem_nhds hU))

/-- In a proper space, values of a locally bounded set valued map with closed graph are compact. -/
theorem isCompact_apply_aux [ProperSpace Y] {A : X → Set Y} (hA : LocallyBounded A)
    (hAc : HasClosedGraph A) (x : X) : IsCompact (A x) :=
  Metric.isCompact_of_isClosed_isBounded (hAc.isClosed_apply_aux x) (hA.isBounded_apply_aux x)

/-- The image of a locally bounded set valued map with closed graph under a continuous map
`(x, a) ↦ φ (x, a)` has closed graph. -/
theorem hasClosedGraph_image_aux [ProperSpace X] [ProperSpace Y] {A : X → Set Y}
    (hA : LocallyBounded A) (hAc : HasClosedGraph A) {φ : X × Y → Z} (hφ : Continuous φ) :
    HasClosedGraph (fun x ↦ (fun a ↦ φ (x, a)) '' A x) := by
  unfold HasClosedGraph
  set G := {p : X × Z | p.2 ∈ (fun a ↦ φ (p.1, a)) '' A p.1}
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  obtain ⟨U, hU, hUb⟩ := hA p.1
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  set S : Set (X × Y) := {q | q.1 ∈ Metric.closedBall p.1 (r / 2) ∧ q.2 ∈ A q.1}
  have hSc : IsClosed S := (Metric.isClosed_closedBall.preimage continuous_fst).inter hAc
  have hSsub : S ⊆ Metric.closedBall p.1 (r / 2) ×ˢ closure (⋃ y ∈ U, A y) := by
    rintro ⟨y, a⟩ ⟨hy, ha⟩
    refine ⟨hy, subset_closure (mem_biUnion (hrU ?_) ha)⟩
    exact Metric.closedBall_subset_ball (by linarith) hy
  have hSk : IsCompact S :=
    ((isCompact_closedBall _ _).prod hUb.isCompact_closure).of_isClosed_subset hSc hSsub
  set C := (fun q : X × Y ↦ (q.1, φ q)) '' S
  have hCk : IsCompact C := hSk.image (continuous_fst.prodMk hφ)
  have hCG : C ⊆ G := by
    rintro _ ⟨⟨y, a⟩, ⟨-, ha⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  set O : Set (X × Z) := Metric.ball p.1 (r / 2) ×ˢ univ
  have hO : IsOpen O := Metric.isOpen_ball.prod isOpen_univ
  have hOG : O ∩ G ⊆ C := by
    rintro ⟨y, z⟩ ⟨⟨hy, -⟩, a, ha, haz⟩
    exact ⟨(y, a), ⟨Metric.ball_subset_closedBall hy, ha⟩, by simp only at haz ⊢; rw [haz]⟩
  have hpO : p ∈ O := ⟨Metric.mem_ball_self (by linarith), trivial⟩
  have := hO.inter_closure ⟨hpO, hp⟩
  exact hCG (hCk.isClosed.closure_subset (closure_mono hOG this))

/-- The image of a locally bounded set valued map under a continuous map is locally bounded. -/
theorem locallyBounded_image_aux [ProperSpace X] [ProperSpace Y] {A : X → Set Y}
    (hA : LocallyBounded A) {φ : X × Y → Z} (hφ : Continuous φ) :
    LocallyBounded (fun x ↦ (fun a ↦ φ (x, a)) '' A x) := by
  intro x
  obtain ⟨U, hU, hUb⟩ := hA x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  refine (((isCompact_closedBall x r).prod hUb.isCompact_closure).image hφ).isBounded.subset ?_
  simp only [iUnion_subset_iff]
  rintro y hy _ ⟨a, ha, rfl⟩
  exact ⟨(y, a), ⟨Metric.ball_subset_closedBall hy,
    subset_closure (mem_biUnion (hrU hy) ha)⟩, rfl⟩

/-- Closed graph is preserved by composition on the right with a continuous map. -/
theorem HasClosedGraph.comp_aux {W : Type*} [MetricSpace W] {A : X → Set Y}
    (hA : HasClosedGraph A) {g : W → X} (hg : Continuous g) : HasClosedGraph (fun w ↦ A (g w)) :=
  hA.preimage ((hg.comp continuous_fst).prodMk continuous_snd)

/-- Local boundedness is preserved by composition on the right with a continuous map. -/
theorem LocallyBounded.comp_aux {W : Type*} [MetricSpace W] {A : X → Set Y}
    (hA : LocallyBounded A) {g : W → X} (hg : Continuous g) : LocallyBounded (fun w ↦ A (g w)) := by
  intro w
  obtain ⟨U, hU, hUb⟩ := hA (g w)
  refine ⟨g ⁻¹' U, hg.continuousAt.preimage_mem_nhds hU, hUb.subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy
  exact subset_biUnion_of_mem (u := A) hy

/-- The product `x ↦ A x ×ˢ B x` of set valued maps with closed graph has closed graph. -/
theorem HasClosedGraph.prod_aux {Y' : Type*} [MetricSpace Y'] {A : X → Set Y} {B : X → Set Y'}
    (hA : HasClosedGraph A) (hB : HasClosedGraph B) : HasClosedGraph (fun x ↦ A x ×ˢ B x) :=
  (hA.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
    (hB.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- The product `x ↦ A x ×ˢ B x` of locally bounded set valued maps is locally bounded. -/
theorem LocallyBounded.prod_aux {Y' : Type*} [MetricSpace Y'] {A : X → Set Y} {B : X → Set Y'}
    (hA : LocallyBounded A) (hB : LocallyBounded B) : LocallyBounded (fun x ↦ A x ×ˢ B x) := by
  intro x
  obtain ⟨U, hU, hUb⟩ := hA x
  obtain ⟨V, hV, hVb⟩ := hB x
  refine ⟨U ∩ V, inter_mem hU hV, (hUb.prod hVb).subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy
  exact prod_mono (subset_biUnion_of_mem (u := A) hy.1) (subset_biUnion_of_mem (u := B) hy.2)

/-- A constant set valued map with closed value has closed graph. -/
theorem hasClosedGraph_const_aux {K : Set Y} (hK : IsClosed K) : HasClosedGraph (fun _ : X ↦ K) :=
  hK.preimage continuous_snd

/-- A constant set valued map with bounded value is locally bounded. -/
theorem locallyBounded_const_aux {K : Set Y} (hK : Bornology.IsBounded K) :
    LocallyBounded (fun _ : X ↦ K) :=
  fun _ ↦ ⟨univ, univ_mem, hK.subset (iUnion₂_subset fun _ _ ↦ subset_rfl)⟩

/-- A finite product `x ↦ Π i, A i x` of set valued maps with closed graph has closed graph. -/
theorem HasClosedGraph.pi_aux {ι : Type*} [Fintype ι] {A : ι → X → Set Y}
    (hA : ∀ i, HasClosedGraph (A i)) : HasClosedGraph (fun x ↦ univ.pi fun i ↦ A i x) := by
  unfold HasClosedGraph
  have : {p : X × (ι → Y) | p.2 ∈ univ.pi fun i ↦ A i p.1} =
      ⋂ i, (fun p : X × (ι → Y) ↦ (p.1, p.2 i)) ⁻¹' {q | q.2 ∈ A i q.1} := by
    ext p; simp
  rw [this]
  exact isClosed_iInter fun i ↦
    IsClosed.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)) (hA i)

/-- A finite product `x ↦ Π i, A i x` of locally bounded set valued maps is locally bounded. -/
theorem LocallyBounded.pi_aux {ι : Type*} [Fintype ι] {A : ι → X → Set Y}
    (hA : ∀ i, LocallyBounded (A i)) : LocallyBounded (fun x ↦ univ.pi fun i ↦ A i x) := by
  intro x
  choose U hU hUb using fun i ↦ hA i x
  refine ⟨⋂ i, U i, iInter_mem.2 hU, (Bornology.IsBounded.pi hUb).subset ?_⟩
  simp only [iUnion_subset_iff]
  intro y hy
  exact pi_mono fun i _ ↦ subset_biUnion_of_mem (u := A i) (mem_iInter.1 hy i)

end SetValuedAux

/-! ### Conservative mappings (arXiv:1909.10300v4, §3.3) -/

section Mappings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The image of a curve absolutely continuous on `[0, 1]` by a locally Lipschitz map is absolutely
continuous on `[0, 1]`. -/
theorem LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {F : X → Y} (hF : LocallyLipschitz F)
    {γ : ℝ → X} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) : AbsolutelyContinuousOnInterval (F ∘ γ) a b := by
  have hK : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγ

/-- A map into `ι → ℝ` whose coordinates are locally Lipschitz is locally Lipschitz. -/
theorem locallyLipschitz_pi_aux {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]
    {F : X → ι → ℝ} (hF : ∀ i, LocallyLipschitz fun x ↦ F x i) : LocallyLipschitz F := by
  intro x
  choose K t ht hK using fun i ↦ hF i x
  refine ⟨∑ i, K i, ⋂ i, t i, iInter_mem.2 ht, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  refine ((hK i).dist_le_mul y (mem_iInter.1 hy i) z (mem_iInter.1 hz i)).trans ?_
  gcongr
  exact_mod_cast Finset.single_le_sum (f := K) (fun j _ ↦ (K j).2) (Finset.mem_univ i)

/-- **Remark 4** (rem:conservativeVectorMap) of arXiv:1909.10300v4: a conservative field `D` for `f`
gives the conservative mapping `x ↦ {⟪v, ·⟫ | v ∈ D x}` for `f`. -/
theorem IsConservativeFieldFor.isConservativeMappingFor {D : E → Set E} {f : E → ℝ}
    (hD : IsConservativeFieldFor D f) :
    IsConservativeMappingFor (fun x ↦ innerSL ℝ '' D x) f where
  locallyLipschitz := hD.locallyLipschitz
  chainRule γ hγ := by
    filter_upwards [hD.chainRule γ hγ] with t ht htI
    refine ⟨(ht htI).1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [innerSL_apply_apply]
    exact (ht htI).2 v hv

/-- The conservative mapping obtained by aggregating rows `v i ∈ D i x`:
`{V | ∀ i, ∃ v ∈ D i x, ∀ h, V h i = ⟪v, h⟫}` (the matrices whose `i`-th row lies in `D i x`). -/
def rowAggregate {ι : Type*} (D : ι → E → Set E) (x : E) : Set (E →L[ℝ] (ι → ℝ)) :=
  {V | ∀ i, ∃ v ∈ D i x, ∀ h, V h i = ⟪v, h⟫}

/-- **Lemma 3** (lem:DIjacobian, componentwise aggregation) of arXiv:1909.10300v4: if `D i` is a
conservative field for the `i`-th coordinate of `F : E → (ι → ℝ)`, then the matrices with `i`-th
row in `D i x` form a conservative mapping for `F`. Local Lipschitz continuity of `F` follows from
that of its coordinates. -/
theorem isConservativeMappingFor_rowAggregate {ι : Type*} [Fintype ι] {F : E → ι → ℝ}
    {D : ι → E → Set E} (hD : ∀ i, IsConservativeFieldFor (D i) fun x ↦ F x i) :
    IsConservativeMappingFor (rowAggregate D) F where
  locallyLipschitz := locallyLipschitz_pi_aux fun i ↦ (hD i).locallyLipschitz
  chainRule γ hγ := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hD i).chainRule γ hγ] with t ht htI
    have hdi : ∀ i, DifferentiableAt ℝ (fun s ↦ (F ∘ γ) s i) t := fun i ↦ (ht i htI).1
    refine ⟨differentiableAt_pi.2 hdi, fun V hV ↦ ?_⟩
    rw [deriv_pi hdi]
    funext i
    obtain ⟨v, hv, hVv⟩ := hV i
    rw [hVv]
    exact (ht i htI).2 v hv

/-- The `i`-th row of a set of matrices `J x ⊆ E →L[ℝ] (ι → ℝ)`, as a subset of `E`. -/
def rowField {ι : Type*} (J : E → Set (E →L[ℝ] (ι → ℝ))) (i : ι) (x : E) : Set E :=
  {v | ∃ V ∈ J x, ∀ h, V h i = ⟪v, h⟫}

/-- **Lemma 4** (lem:projRowJacobian), chain-rule part: the `i`-th row of a conservative mapping for
`F : E → (ι → ℝ)` satisfies the chain rule for the `i`-th coordinate of `F` along every absolutely
continuous curve. -/
theorem IsConservativeMappingFor.chainRuleAlong_rowField {ι : Type*} [Fintype ι]
    {F : E → ι → ℝ} {J : E → Set (E →L[ℝ] (ι → ℝ))} (hJ : IsConservativeMappingFor J F) (i : ι)
    (γ : ℝ → E) (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ChainRuleAlong (rowField J i) (fun x ↦ F x i) γ := by
  filter_upwards [hJ.chainRule γ hγ] with t ht htI
  obtain ⟨hd, hV⟩ := ht htI
  have hdi := differentiableAt_pi.1 hd
  refine ⟨hdi i, fun v ⟨V, hVJ, hVv⟩ ↦ ?_⟩
  have := congrFun (deriv_pi hdi) i
  change deriv (fun s ↦ (F ∘ γ) s i) t = _
  rw [← this, hV V hVJ, hVv]

/-- **Lemma 4** (lem:projRowJacobian) of arXiv:1909.10300v4: the `i`-th row of a conservative
mapping for `F : E → (ι → ℝ)` is a conservative field for the `i`-th coordinate of `F`, provided it is
locally bounded, has closed graph and nonempty compact values. These standing assumptions of the
primary definition are not implied by the conservative mapping property (which has no topological
requirement on `J`), so they are hypotheses here; see
`IsConservativeMappingFor.isConservativeFieldFor_rowField_of` for sufficient conditions on `J`. -/
theorem IsConservativeMappingFor.isConservativeFieldFor_rowField {ι : Type*} [Fintype ι]
    {F : E → ι → ℝ} {J : E → Set (E →L[ℝ] (ι → ℝ))} (hJ : IsConservativeMappingFor J F) (i : ι)
    (hlb : LocallyBounded (rowField J i)) (hcg : HasClosedGraph (rowField J i))
    (hne : ∀ x, (rowField J i x).Nonempty) (hc : ∀ x, IsCompact (rowField J i x)) :
    IsConservativeFieldFor (rowField J i) fun x ↦ F x i where
  locallyBounded := hlb
  hasClosedGraph := hcg
  nonempty := hne
  isCompact := hc
  locallyLipschitz := (LipschitzWith.eval (α := fun _ : ι ↦ ℝ) i).locallyLipschitz.comp
    hJ.locallyLipschitz
  chainRule := hJ.chainRuleAlong_rowField i

/-- `rowField J i x` is the image of `J x` by `V ↦ (row i of V)`, the row being identified with a
vector of `E` through the Riesz isomorphism. -/
theorem rowField_eq_image [CompleteSpace E] {ι : Type*} (J : E → Set (E →L[ℝ] (ι → ℝ))) (i : ι)
    (x : E) :
    rowField J i x = (fun V ↦ (fun p : E × (E →L[ℝ] (ι → ℝ)) ↦ (InnerProductSpace.toDual ℝ E).symm
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp p.2)) (x, V)) '' J x := by
  ext v
  constructor
  · rintro ⟨V, hV, hVv⟩
    refine ⟨V, hV, ext_inner_right ℝ fun h ↦ ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    exact hVv h
  · rintro ⟨V, hV, rfl⟩
    exact ⟨V, hV, fun h ↦ by rw [InnerProductSpace.toDual_symm_apply]; rfl⟩

/-- **Lemma 4** (lem:projRowJacobian) of arXiv:1909.10300v4, with sufficient conditions on `J`: if
the conservative mapping `J` for `F : E → (ι → ℝ)` is locally bounded, has closed graph and nonempty
values, then its `i`-th row is a conservative field for the `i`-th coordinate of `F`. -/
theorem IsConservativeMappingFor.isConservativeFieldFor_rowField_of [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {F : E → ι → ℝ} {J : E → Set (E →L[ℝ] (ι → ℝ))}
    (hJ : IsConservativeMappingFor J F) (hlb : LocallyBounded J) (hcg : HasClosedGraph J)
    (hne : ∀ x, (J x).Nonempty) (i : ι) :
    IsConservativeFieldFor (rowField J i) fun x ↦ F x i := by
  have hrepr := funext (rowField_eq_image J i)
  have hφ : Continuous fun p : E × (E →L[ℝ] (ι → ℝ)) ↦ (InnerProductSpace.toDual ℝ E).symm
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp p.2) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ E (ι → ℝ) ℝ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)).continuous.comp continuous_snd)
  refine hJ.isConservativeFieldFor_rowField i ?_ ?_ (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [hrepr]; exact locallyBounded_image_aux hlb hφ
  · rw [hrepr]; exact hasClosedGraph_image_aux hlb hcg hφ
  · rw [rowField_eq_image]; exact (hne x).image _
  · rw [rowField_eq_image]
    exact (isCompact_apply_aux hlb hcg x).image (hφ.comp (Continuous.prodMk_right x))

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The product `J₂ J₁` of two set valued maps of linear maps:
`x ↦ {V₂ ∘ V₁ | V₂ ∈ J₂ (F₁ x), V₁ ∈ J₁ x}`. -/
def compMapping (J₂ : F → Set (F →L[ℝ] G)) (J₁ : E → Set (E →L[ℝ] F)) (F₁ : E → F) (x : E) :
    Set (E →L[ℝ] G) :=
  {W | ∃ V₂ ∈ J₂ (F₁ x), ∃ V₁ ∈ J₁ x, W = V₂.comp V₁}

/-- **Lemma 5** (lem:compositionJacobian) of arXiv:1909.10300v4: if `J₁` is a conservative mapping
for `F₁ : E → F` and `J₂` one for `F₂ : F → G`, then `x ↦ J₂ (F₁ x) J₁ x` is a conservative mapping
for `F₂ ∘ F₁`. (The paper's `J₂ : ℝ^p ⇉ ℝ^{l × m}` should read `J₂ : ℝ^m ⇉ ℝ^{l × m}`.) -/
theorem IsConservativeMappingFor.comp {F₁ : E → F} {F₂ : F → G} {J₁ : E → Set (E →L[ℝ] F)}
    {J₂ : F → Set (F →L[ℝ] G)} (h₂ : IsConservativeMappingFor J₂ F₂)
    (h₁ : IsConservativeMappingFor J₁ F₁) :
    IsConservativeMappingFor (compMapping J₂ J₁ F₁) (F₂ ∘ F₁) where
  locallyLipschitz := h₂.locallyLipschitz.comp h₁.locallyLipschitz
  chainRule γ hγ := by
    have hγ₁ := LocallyLipschitz.comp_absolutelyContinuousOnInterval_aux h₁.locallyLipschitz hγ
    filter_upwards [h₁.chainRule γ hγ, h₂.chainRule (F₁ ∘ γ) hγ₁] with t ht₁ ht₂ htI
    obtain ⟨-, hV₁⟩ := ht₁ htI
    obtain ⟨hd₂, hV₂⟩ := ht₂ htI
    refine ⟨hd₂, ?_⟩
    rintro _ ⟨V₂, hV₂J, V₁, hV₁J, rfl⟩
    rw [ContinuousLinearMap.comp_apply, ← hV₁ V₁ hV₁J]
    exact hV₂ V₂ hV₂J

end Mappings

/-! ### Outer chain rule and outer sum rule for conservative fields -/

section Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The field `x ↦ D_F(x)ᵀ D_g(F(x)) = {V† w | V ∈ D_F x, w ∈ D_g (F x)}` of the outer chain rule
(`V†` is the adjoint of `V`, the transpose of the paper). -/
def outerChainField {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace E]
    [CompleteSpace F'] (DF : E → Set (E →L[ℝ] F')) (Dg : F' → Set F') (F : E → F') (x : E) :
    Set E :=
  {u | ∃ V ∈ DF x, ∃ w ∈ Dg (F x), u = ContinuousLinearMap.adjoint V w}

/-- **Lemma 6** (lem:compositionSubgradient, outer chain rule), chain-rule part: if `D_F` is a
conservative mapping for `F : E → F'` and `D_g` is a conservative field for `g : F' → ℝ`, then
`x ↦ D_F(x)ᵀ D_g(F(x))` satisfies the chain rule for `g ∘ F` along every absolutely continuous
curve. -/
theorem chainRuleAlong_outerChainField {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [CompleteSpace E] [CompleteSpace F'] {F : E → F'} {g : F' → ℝ}
    {DF : E → Set (E →L[ℝ] F')} {Dg : F' → Set F'} (hDF : IsConservativeMappingFor DF F)
    (hg : IsConservativeFieldFor Dg g) (γ : ℝ → E) (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ChainRuleAlong (outerChainField DF Dg F) (g ∘ F) γ := by
  filter_upwards [(hg.isConservativeMappingFor.comp hDF).chainRule γ hγ] with t ht htI
  obtain ⟨hd, hW⟩ := ht htI
  refine ⟨hd, ?_⟩
  rintro _ ⟨V, hV, w, hw, rfl⟩
  rw [hW _ ⟨innerSL ℝ w, ⟨w, hw, rfl⟩, V, hV, rfl⟩, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- **Lemma 6** (lem:compositionSubgradient, outer chain rule) of arXiv:1909.10300v4: if `D_F` is a
conservative mapping for `F : E → F'` which is locally bounded, has closed graph and nonempty
values, and `D_g` is a conservative field for `g : F' → ℝ`, then `x ↦ D_F(x)ᵀ D_g(F(x))` is a conservative
field for `g ∘ F`.

The paper asks that the `i`-th coordinate `F_i` be a potential of the `i`-th row of `D_F`; by
Lemma 3 this makes `D_F` a conservative mapping for `F`, which is all the chain rule uses. The
topological assumptions on `D_F` are needed for the composite field to have closed graph and to be
locally bounded (the paper does not state them). -/
theorem isConservativeFieldFor_outerChainField [FiniteDimensional ℝ E] {F' : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {F : E → F'}
    {g : F' → ℝ} {DF : E → Set (E →L[ℝ] F')} {Dg : F' → Set F'}
    (hDF : IsConservativeMappingFor DF F) (hlb : LocallyBounded DF) (hcg : HasClosedGraph DF)
    (hne : ∀ x, (DF x).Nonempty) (hg : IsConservativeFieldFor Dg g) :
    IsConservativeFieldFor (outerChainField DF Dg F) (g ∘ F) := by
  set φ : E × ((E →L[ℝ] F') × F') → E := fun p ↦ ContinuousLinearMap.adjoint p.2.1 p.2.2
  have hφ : Continuous φ :=
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd)
  have hrepr : ∀ x, outerChainField DF Dg F x = (fun a ↦ φ (x, a)) '' (DF x ×ˢ Dg (F x)) := by
    intro x
    ext u
    constructor
    · rintro ⟨V, hV, w, hw, rfl⟩
      exact ⟨(V, w), ⟨hV, hw⟩, rfl⟩
    · rintro ⟨⟨V, w⟩, ⟨hV, hw⟩, rfl⟩
      exact ⟨V, hV, w, hw, rfl⟩
  have hFc : Continuous F := hDF.locallyLipschitz.continuous
  have hAlb : LocallyBounded fun x ↦ DF x ×ˢ Dg (F x) :=
    hlb.prod_aux (hg.locallyBounded.comp_aux hFc)
  have hAcg : HasClosedGraph fun x ↦ DF x ×ˢ Dg (F x) :=
    hcg.prod_aux (hg.hasClosedGraph.comp_aux hFc)
  have hrepr' := funext hrepr
  refine ⟨?_, ?_, fun x ↦ ?_, fun x ↦ ?_, hg.locallyLipschitz.comp hDF.locallyLipschitz,
    chainRuleAlong_outerChainField hDF hg⟩
  · rw [hrepr']; exact locallyBounded_image_aux hAlb hφ
  · rw [hrepr']; exact hasClosedGraph_image_aux hAlb hAcg hφ
  · rw [hrepr]; exact ((hne x).prod (hg.nonempty (F x))).image _
  · rw [hrepr]
    exact (isCompact_apply_aux hAlb hAcg x).image (hφ.comp (Continuous.prodMk_right x))

/-- The zero field is a conservative field for the zero function. -/
theorem isConservativeFieldFor_zero :
    IsConservativeFieldFor (fun _ : E ↦ ({0} : Set E)) fun _ ↦ 0 where
  locallyBounded := locallyBounded_const_aux Bornology.isBounded_singleton
  hasClosedGraph := hasClosedGraph_const_aux isClosed_singleton
  nonempty _ := singleton_nonempty _
  isCompact _ := isCompact_singleton
  locallyLipschitz := LocallyLipschitz.const 0
  chainRule γ _ := by
    refine Eventually.of_forall fun t _ ↦ ⟨differentiableAt_const _, ?_⟩
    rintro v rfl
    simp [Function.comp_def]

/-- Sum rule: `D₁ + D₂` is a conservative field for `f₁ + f₂`. -/
theorem IsConservativeFieldFor.add [FiniteDimensional ℝ E] {D₁ D₂ : E → Set E} {f₁ f₂ : E → ℝ}
    (h₁ : IsConservativeFieldFor D₁ f₁) (h₂ : IsConservativeFieldFor D₂ f₂) :
    IsConservativeFieldFor (fun x ↦ D₁ x + D₂ x) fun x ↦ f₁ x + f₂ x := by
  have hrepr : (fun x ↦ D₁ x + D₂ x) =
      fun x ↦ (fun a ↦ (fun p : E × (E × E) ↦ p.2.1 + p.2.2) (x, a)) '' (D₁ x ×ˢ D₂ x) :=
    funext fun _ ↦ Set.add_image_prod.symm
  have hφ : Continuous fun p : E × (E × E) ↦ p.2.1 + p.2.2 := by fun_prop
  have hAlb := h₁.locallyBounded.prod_aux h₂.locallyBounded
  have hAcg := h₁.hasClosedGraph.prod_aux h₂.hasClosedGraph
  refine ⟨?_, ?_, fun x ↦ (h₁.nonempty x).add (h₂.nonempty x),
    fun x ↦ (h₁.isCompact x).add (h₂.isCompact x),
    h₁.locallyLipschitz.add h₂.locallyLipschitz, fun γ hγ ↦ ?_⟩
  · rw [hrepr]; exact locallyBounded_image_aux hAlb hφ
  · rw [hrepr]; exact hasClosedGraph_image_aux hAlb hAcg hφ
  filter_upwards [h₁.chainRule γ hγ, h₂.chainRule γ hγ] with t ht₁ ht₂ htI
  obtain ⟨hd₁, hv₁⟩ := ht₁ htI
  obtain ⟨hd₂, hv₂⟩ := ht₂ htI
  have hfun : (fun x ↦ f₁ x + f₂ x) ∘ γ = fun s ↦ (f₁ ∘ γ) s + (f₂ ∘ γ) s := rfl
  refine ⟨hfun ▸ hd₁.add hd₂, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  show _ = ⟪a + b, _⟫
  rw [hfun, show (fun s ↦ (f₁ ∘ γ) s + (f₂ ∘ γ) s) = f₁ ∘ γ + f₂ ∘ γ from rfl,
    (hd₁.hasDerivAt.add hd₂.hasDerivAt).deriv, hv₁ a ha, hv₂ b hb, inner_add_left]

/-- Scalar rule: `c • D` is a conservative field for `c • f`. -/
theorem IsConservativeFieldFor.smul [FiniteDimensional ℝ E] {D : E → Set E} {f : E → ℝ}
    (h : IsConservativeFieldFor D f) (c : ℝ) :
    IsConservativeFieldFor (fun x ↦ c • D x) fun x ↦ c * f x := by
  have hrepr : (fun x ↦ c • D x) =
      fun x ↦ (fun a ↦ (fun p : E × E ↦ c • p.2) (x, a)) '' D x :=
    funext fun _ ↦ Set.image_smul.symm
  have hφ : Continuous fun p : E × E ↦ c • p.2 := by fun_prop
  refine ⟨?_, ?_, fun x ↦ (h.nonempty x).smul_set, fun x ↦ (h.isCompact x).image (by fun_prop),
    ?_, fun γ hγ ↦ ?_⟩
  · rw [hrepr]; exact locallyBounded_image_aux h.locallyBounded hφ
  · rw [hrepr]; exact hasClosedGraph_image_aux h.locallyBounded h.hasClosedGraph hφ
  · exact (lipschitzWith_smul c).locallyLipschitz.comp h.locallyLipschitz
  filter_upwards [h.chainRule γ hγ] with t ht htI
  obtain ⟨hd, hv⟩ := ht htI
  have hfun : (fun x ↦ c * f x) ∘ γ = fun s ↦ c * (f ∘ γ) s := rfl
  refine ⟨hfun ▸ hd.const_mul c, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [hfun, deriv_const_mul c hd, hv a ha, real_inner_smul_left]

/-- **Corollary 5** (c:sumRule, outer sum rule) of arXiv:1909.10300v4: if `D i` is a conservative
field for `f i` for each `i ∈ s`, then `∑ i ∈ s, D i` is a conservative field for
`∑ i ∈ s, f i`. -/
theorem isConservativeFieldFor_sum [FiniteDimensional ℝ E] {ι : Type*} (s : Finset ι)
    {D : ι → E → Set E} {f : ι → E → ℝ} (h : ∀ i ∈ s, IsConservativeFieldFor (D i) (f i)) :
    IsConservativeFieldFor (fun x ↦ ∑ i ∈ s, D i x) fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, ← Set.singleton_zero] using isConservativeFieldFor_zero (E := E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Fields

end SVaiterLib.Conservative
