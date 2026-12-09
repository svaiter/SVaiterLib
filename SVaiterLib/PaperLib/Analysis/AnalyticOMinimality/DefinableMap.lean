/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/DefinableMap.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/DefinableMap.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import SVaiterLib.PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra

/-!
# Definable Maps, Endpoint Germ Dichotomy, and Strict Monotonicity Regimes

This module develops first-order definable maps on domains and Cartesian coordinate powers via
their encoded graphs in disjoint-union spaces (paralleling `TauCeti.IsSemialgebraicOn` and
`TauCeti.IsSemialgebraicMap`), establishes exact equivalence bridges to Mathlib's coordinatewise
`Set.DefinableMap` and `Set.DefinableFun`, proves the calculus of definable maps (projections,
constants, restriction, congruence, piecewise gluing, direct images, restricted preimages, fibers,
composition, comparison loci, and lattice extrema), and proves the order-theoretic endpoint germ
dichotomy for finite unions of points and open intervals alongside the strict monotonicity regime
predicate `Set.HasStrictMonotonicityRegimeOn`.

## Main declarations

- `Set.HasStrictMonotonicityRegimeOn`: predicate asserting that `f : M → M` is constant, strictly
  increasing, or strictly decreasing on `U ⊆ M`.
- `Set.IsFiniteUnionOfPointsAndIntervals.exists_Ico_subset_or_disjoint_Ioo`,
  `Set.IsFiniteUnionOfPointsAndIntervals.exists_Ioc_subset_or_disjoint_Ioo`: left and right
  endpoint germ dichotomies for finite unions of points and open intervals.
- `FirstOrder.Language.IsDefinableOn`, `FirstOrder.Language.IsDefinableMap`,
  `FirstOrder.Language.IsDefinable₁On`, `FirstOrder.Language.IsDefinable₁Map`: graph-based
  first-order definability of multivariate and unary maps on domains and globally.
- `FirstOrder.Language.isDefinableMap_iff_definableMap`,
  `FirstOrder.Language.isDefinable₁Map_iff_definableFun_fin_one`: equivalences with Mathlib's
  `Set.DefinableMap` (for finite output index types) and `Set.DefinableFun`.
- `FirstOrder.Language.IsDefinableOn.glue`, `FirstOrder.Language.IsDefinableOn.image`,
  `FirstOrder.Language.IsDefinableOn.inter_preimage`, `FirstOrder.Language.IsDefinableOn.comp`,
  `FirstOrder.Language.IsDefinable₁On.max`, `FirstOrder.Language.IsDefinable₁On.min`: calculus of
  multivariate and unary definable maps.
-/

@[expose] public section

namespace Set

section StrictMonotonicityRegime

variable {M : Type*} [LinearOrder M]

/-- A unary function `f : M → M` has a *strict monotonicity regime* on `U` if `f` is constant,
strictly increasing, or strictly decreasing on `U`. -/
def HasStrictMonotonicityRegimeOn (f : M → M) (U : Set M) : Prop :=
  (∃ c : M, ∀ x ∈ U, f x = c) ∨ StrictMonoOn f U ∨ StrictAntiOn f U

/-- Definitional equality for `Set.HasStrictMonotonicityRegimeOn`. -/
lemma hasStrictMonotonicityRegimeOn_def (f : M → M) (U : Set M) :
    Set.HasStrictMonotonicityRegimeOn f U =
      ((∃ c : M, ∀ x ∈ U, f x = c) ∨ StrictMonoOn f U ∨ StrictAntiOn f U) := rfl

/-- Unfolding characterization of `Set.HasStrictMonotonicityRegimeOn`. -/
@[simp, grind =]
lemma hasStrictMonotonicityRegimeOn_iff {f : M → M} {U : Set M} :
    Set.HasStrictMonotonicityRegimeOn f U ↔
      (∃ c : M, ∀ x ∈ U, f x = c) ∨ StrictMonoOn f U ∨ StrictAntiOn f U := Iff.rfl

/-- Constant functions on `U` have a strict monotonicity regime on `U`. -/
theorem HasStrictMonotonicityRegimeOn.const {f : M → M} {U : Set M} (c : M)
    (hc : ∀ x ∈ U, f x = c) : Set.HasStrictMonotonicityRegimeOn f U := Or.inl ⟨c, hc⟩

/-- Strictly increasing functions on `U` have a strict monotonicity regime on `U`. -/
theorem HasStrictMonotonicityRegimeOn.strictMonoOn {f : M → M} {U : Set M}
    (hf : StrictMonoOn f U) : Set.HasStrictMonotonicityRegimeOn f U := Or.inr (Or.inl hf)

/-- Strictly decreasing functions on `U` have a strict monotonicity regime on `U`. -/
theorem HasStrictMonotonicityRegimeOn.strictAntiOn {f : M → M} {U : Set M}
    (hf : StrictAntiOn f U) : Set.HasStrictMonotonicityRegimeOn f U := Or.inr (Or.inr hf)

/-- Restricting `Set.HasStrictMonotonicityRegimeOn` to a subset. -/
theorem HasStrictMonotonicityRegimeOn.mono {f : M → M} {U V : Set M}
    (hf : Set.HasStrictMonotonicityRegimeOn f U) (hVU : V ⊆ U) :
    Set.HasStrictMonotonicityRegimeOn f V :=
  hf.imp (fun ⟨c, hc⟩ ↦ ⟨c, fun x hx ↦ hc x (hVU hx)⟩) (Or.imp (·.mono hVU) (·.mono hVU))

/-- Congruence of `Set.HasStrictMonotonicityRegimeOn` under pointwise equality on `U`. -/
theorem HasStrictMonotonicityRegimeOn.congr {f g : M → M} {U : Set M}
    (hf : Set.HasStrictMonotonicityRegimeOn f U) (hfg : Set.EqOn f g U) :
    Set.HasStrictMonotonicityRegimeOn g U :=
  hf.imp (fun ⟨c, hc⟩ ↦ ⟨c, fun x hx ↦ (hfg hx).symm.trans (hc x hx)⟩)
    (Or.imp (fun h _ hx _ hy hxy ↦ hfg hx ▸ hfg hy ▸ h hx hy hxy)
      fun h _ hx _ hy hxy ↦ hfg hx ▸ hfg hy ▸ h hx hy hxy)

/-- Order-dual preimage stability of `Set.IsFiniteUnionOfPointsAndIntervals`. -/
theorem IsFiniteUnionOfPointsAndIntervals.ofDual_preimage {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    (OrderDual.ofDual ⁻¹' S : Set Mᵒᵈ).IsFiniteUnionOfPointsAndIntervals := by
  obtain ⟨P, ℐ, hP, hℐ, hI, rfl⟩ := isFiniteUnionOfPointsAndIntervals_iff.mp hS
  refine isFiniteUnionOfPointsAndIntervals_iff.mpr ⟨OrderDual.ofDual ⁻¹' P,
    (fun I : Set M ↦ (OrderDual.ofDual ⁻¹' I : Set Mᵒᵈ)) '' ℐ, hP, hℐ.image _, ?_, by ext; simp⟩
  rintro J ⟨I, hImem, hJ⟩; rw [← hJ]
  rcases isOpenIntervalOrRay_iff.mp (hI I hImem) with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [.empty, .univ, .Ioi (OrderDual.toDual b), .Iio (OrderDual.toDual a), by
    change (OrderDual.ofDual ⁻¹' Set.Ioo a b : Set Mᵒᵈ).IsOpenIntervalOrRay
    have h : (OrderDual.ofDual ⁻¹' Set.Ioo a b : Set Mᵒᵈ) =
        Set.Ioo (OrderDual.toDual b) (OrderDual.toDual a) := by ext; exact and_comm
    rw [h]; exact .Ioo (OrderDual.toDual b) (OrderDual.toDual a)]

/-- **Left endpoint germ dichotomy.** For `u < v`, any finite union of points and open intervals
either contains or is disjoint from `Set.Ioo u' v` for some `u' ∈ Set.Ico u v`. -/
theorem IsFiniteUnionOfPointsAndIntervals.exists_Ico_subset_or_disjoint_Ioo {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) {u v : M} (huv : u < v) :
    ∃ u' ∈ Set.Ico u v, Set.Ioo u' v ⊆ S ∨ Disjoint (Set.Ioo u' v) S := by
  classical
  obtain ⟨P, ℐ, hP, hℐ, hI, rfl⟩ := isFiniteUnionOfPointsAndIntervals_iff.mp hS
  have hord : ∀ I ∈ ℐ, I.OrdConnected := fun I hImem ↦ by
    rcases isOpenIntervalOrRay_iff.mp (hI I hImem) with
      rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    exacts [ordConnected_empty, ordConnected_univ, ordConnected_Iio, ordConnected_Ioi,
      ordConnected_Ioo]
  by_cases hcof : ∃ K ∈ ℐ, ∀ w ∈ Set.Ico u v, (K ∩ Set.Ioo w v).Nonempty
  · obtain ⟨K, hK, hcofK⟩ := hcof
    obtain ⟨u', hu'K, hu'Ioo⟩ := hcofK u ⟨le_rfl, huv⟩
    refine ⟨u', ⟨hu'Ioo.1.le, hu'Ioo.2⟩, Or.inl fun z hz ↦ ?_⟩
    obtain ⟨y, hyK, hyIoo⟩ := hcofK z ⟨hu'Ioo.1.le.trans hz.1.le, hz.2⟩
    exact Or.inr ⟨K, hK, (hord K hK).out hu'K hyK ⟨hz.1.le, hyIoo.1.le⟩⟩
  · push Not at hcof
    choose wK hwK_mem hwK_empty using hcof
    let wp : M → M := fun p ↦ if p < v then max u p else u
    let T : Finset M := insert u (hP.toFinset.image wp ∪
      hℐ.toFinset.attach.image fun K ↦ wK K.1 (hℐ.mem_toFinset.mp K.2))
    let u' : M := T.max' (Finset.insert_nonempty _ _)
    refine ⟨u', ⟨Finset.le_max' T u (Finset.mem_insert_self u _),
      (Finset.max'_lt_iff T (Finset.insert_nonempty _ _)).mpr fun t ht ↦ ?_⟩,
      Or.inr (Set.disjoint_left.mpr fun z hz hSU ↦ ?_)⟩
    · rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact huv
      · rcases Finset.mem_union.mp ht' with hp | hK
        · rcases Finset.mem_image.mp hp with ⟨p, _, rfl⟩
          dsimp only [wp]; split_ifs with hpv <;> [exact max_lt huv hpv; exact huv]
        · rcases Finset.mem_image.mp hK with ⟨⟨K, hKmem⟩, _, rfl⟩
          exact (hwK_mem K (hℐ.mem_toFinset.mp hKmem)).2
    · rcases hSU with hzP | ⟨K, hK, hzK⟩
      · have hle : wp z ≤ u' := Finset.le_max' T (wp z) (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem wp (hP.mem_toFinset.mpr hzP))))
        have hz' : wp z < z := hle.trans_lt hz.1
        dsimp only [wp] at hz'; split_ifs at hz' with hzv
        exacts [lt_irrefl z ((le_max_right u z).trans_lt hz'), hzv hz.2]
      · have hle : wK K hK ≤ u' := Finset.le_max' T _ (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_attach hℐ.toFinset ⟨K, hℐ.mem_toFinset.mpr hK⟩))))
        have hz_in : z ∈ K ∩ Set.Ioo (wK K hK) v := ⟨hzK, hle.trans_lt hz.1, hz.2⟩
        rw [hwK_empty K hK] at hz_in; exact hz_in

/-- **Right endpoint germ dichotomy.** For `u < v`, any finite union of points and open intervals
either contains or is disjoint from `Set.Ioo u v'` for some `v' ∈ Set.Ioc u v`. -/
theorem IsFiniteUnionOfPointsAndIntervals.exists_Ioc_subset_or_disjoint_Ioo {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) {u v : M} (huv : u < v) :
    ∃ v' ∈ Set.Ioc u v, Set.Ioo u v' ⊆ S ∨ Disjoint (Set.Ioo u v') S := by
  obtain ⟨w, hw_mem, hw_cases⟩ :=
    hS.ofDual_preimage.exists_Ico_subset_or_disjoint_Ioo
      (show OrderDual.toDual v < OrderDual.toDual u from huv)
  refine ⟨OrderDual.ofDual w, ⟨hw_mem.2, hw_mem.1⟩, hw_cases.imp (fun h z hz ↦ ?_) fun h ↦ ?_⟩
  · exact @h (OrderDual.toDual z) ⟨hz.2, hz.1⟩
  · exact Set.disjoint_left.mpr fun z hz hzS ↦
      @Set.disjoint_left Mᵒᵈ _ _ |>.mp h ⟨hz.2, hz.1⟩ hzS

end StrictMonotonicityRegime

/-- Nontrivial positive witness for `Set.HasStrictMonotonicityRegimeOn` on `ℚ`. -/
theorem exists_nontrivial_hasStrictMonotonicityRegimeOn :
    ∃ (M : Type) (_ : LinearOrder M) (f : M → M) (U : Set M),
      Nontrivial M ∧ Set.HasStrictMonotonicityRegimeOn f U :=
  ⟨ℚ, inferInstance, id, Set.univ, inferInstance, .strictMonoOn strictMonoOn_id⟩

/-- Nontrivial negative witness for `Set.HasStrictMonotonicityRegimeOn` on `ℚ`. -/
theorem exists_nontrivial_not_hasStrictMonotonicityRegimeOn :
    ∃ (M : Type) (_ : LinearOrder M) (f : M → M) (U : Set M),
      Nontrivial M ∧ ¬ Set.HasStrictMonotonicityRegimeOn f U := by
  refine ⟨ℚ, inferInstance, fun x : ℚ ↦ x ^ 2, Set.univ, inferInstance, ?_⟩
  rintro (⟨c, hc⟩ | hmono | hanti)
  · linarith [hc 0 (mem_univ 0), hc 1 (mem_univ 1)]
  · have hlt := hmono (mem_univ (-1 : ℚ)) (mem_univ (0 : ℚ)) (by norm_num); norm_num at hlt
  · have hlt := hanti (mem_univ (0 : ℚ)) (mem_univ (1 : ℚ)) (by norm_num); norm_num at hlt

end Set

namespace FirstOrder.Language

open FirstOrder Structure Set

section DefinableMapDefs

variable {M : Type*} {ι κ : Type*}

/-- A map `f : (ι → M) → (κ → M)` is *`A`-definable on `D`* if both `D` and `D.graphOn f`
(encoded in `ι ⊕ κ → M` via `Equiv.sumArrowEquivProdArrow`) are `A`-definable in `L`, matching the
graph-encoding convention of `TauCeti.IsSemialgebraicOn`. -/
def IsDefinableOn (L : Language) [L.Structure M] (A : Set M)
    (f : (ι → M) → (κ → M)) (D : Set (ι → M)) : Prop :=
  A.Definable L D ∧ A.Definable L (Equiv.sumArrowEquivProdArrow ι κ M ⁻¹' D.graphOn f)

/-- Definitional equality for `FirstOrder.Language.IsDefinableOn`. -/
lemma isDefinableOn_def (L : Language) [L.Structure M] (A : Set M)
    (f : (ι → M) → (κ → M)) (D : Set (ι → M)) :
    L.IsDefinableOn A f D =
      (A.Definable L D ∧ A.Definable L (Equiv.sumArrowEquivProdArrow ι κ M ⁻¹' D.graphOn f)) := rfl

/-- Unfolding characterization of `FirstOrder.Language.IsDefinableOn`. -/
@[simp, grind =]
lemma isDefinableOn_iff {L : Language} [L.Structure M] {A : Set M}
    {f : (ι → M) → (κ → M)} {D : Set (ι → M)} :
    L.IsDefinableOn A f D ↔
      A.Definable L D ∧ A.Definable L (Equiv.sumArrowEquivProdArrow ι κ M ⁻¹' D.graphOn f) :=
  Iff.rfl

/-- Domain definability projection from `FirstOrder.Language.IsDefinableOn`. -/
theorem IsDefinableOn.definable_domain {L : Language} [L.Structure M] {A : Set M}
    {f : (ι → M) → (κ → M)} {D : Set (ι → M)} (hf : L.IsDefinableOn A f D) :
    A.Definable L D := hf.1

/-- Encoded-graph definability projection from `FirstOrder.Language.IsDefinableOn`. -/
theorem IsDefinableOn.definable_graph {L : Language} [L.Structure M] {A : Set M}
    {f : (ι → M) → (κ → M)} {D : Set (ι → M)} (hf : L.IsDefinableOn A f D) :
    A.Definable L (Equiv.sumArrowEquivProdArrow ι κ M ⁻¹' D.graphOn f) := hf.2

/-- Every map is `A`-definable on the empty domain `∅`. -/
theorem isDefinableOn_empty {L : Language} [L.Structure M] {A : Set M}
    (f : (ι → M) → (κ → M)) : L.IsDefinableOn A f ∅ := by
  simp [isDefinableOn_iff]

/-- A map `f : (ι → M) → (κ → M)` is an *`A`-definable map* if it is `A`-definable on `Set.univ`. -/
def IsDefinableMap (L : Language) [L.Structure M] (A : Set M) (f : (ι → M) → (κ → M)) : Prop :=
  L.IsDefinableOn A f Set.univ

/-- Definitional equality for `FirstOrder.Language.IsDefinableMap`. -/
lemma isDefinableMap_def (L : Language) [L.Structure M] (A : Set M) (f : (ι → M) → (κ → M)) :
    L.IsDefinableMap A f = L.IsDefinableOn A f Set.univ := rfl

/-- Unfolding characterization of `FirstOrder.Language.IsDefinableMap`. -/
@[simp, grind =]
lemma isDefinableMap_iff {L : Language} [L.Structure M] {A : Set M} {f : (ι → M) → (κ → M)} :
    L.IsDefinableMap A f ↔
      A.Definable L (Equiv.sumArrowEquivProdArrow ι κ M ⁻¹' Set.univ.graphOn f) := by
  simp [isDefinableMap_def]

/-- Equivalence between `IsDefinableOn` on `Set.univ` and `IsDefinableMap`. -/
lemma isDefinableOn_univ {L : Language} [L.Structure M] {A : Set M} {f : (ι → M) → (κ → M)} :
    L.IsDefinableOn A f Set.univ ↔ L.IsDefinableMap A f := by simp

/-- A unary function `f : M → M` is *unary `A`-definable on `D ⊆ M`* if `D` is unary `A`-definable
and `D.graphOn f ⊆ M × M` is binary `A`-definable in `L`. -/
def IsDefinable₁On (L : Language) [L.Structure M] (A : Set M) (f : M → M) (D : Set M) : Prop :=
  A.Definable₁ L D ∧ A.Definable₂ L (D.graphOn f)

/-- Definitional equality for `FirstOrder.Language.IsDefinable₁On`. -/
lemma isDefinable₁On_def (L : Language) [L.Structure M] (A : Set M) (f : M → M) (D : Set M) :
    L.IsDefinable₁On A f D = (A.Definable₁ L D ∧ A.Definable₂ L (D.graphOn f)) := rfl

/-- Unfolding characterization of `FirstOrder.Language.IsDefinable₁On`. -/
@[simp, grind =]
lemma isDefinable₁On_iff {L : Language} [L.Structure M] {A : Set M} {f : M → M} {D : Set M} :
    L.IsDefinable₁On A f D ↔ A.Definable₁ L D ∧ A.Definable₂ L (D.graphOn f) := Iff.rfl

/-- Domain definability projection from `FirstOrder.Language.IsDefinable₁On`. -/
theorem IsDefinable₁On.definable₁_domain {L : Language} [L.Structure M] {A : Set M}
    {f : M → M} {D : Set M} (hf : L.IsDefinable₁On A f D) : A.Definable₁ L D := hf.1

/-- Planar-graph definability projection from `FirstOrder.Language.IsDefinable₁On`. -/
theorem IsDefinable₁On.definable₂_graphOn {L : Language} [L.Structure M] {A : Set M}
    {f : M → M} {D : Set M} (hf : L.IsDefinable₁On A f D) : A.Definable₂ L (D.graphOn f) := hf.2

/-- Every unary function is `A`-definable on the empty domain `∅`. -/
theorem isDefinable₁On_empty {L : Language} [L.Structure M] {A : Set M} (f : M → M) :
    L.IsDefinable₁On A f ∅ := by
  simp [isDefinable₁On_iff, Set.Definable₁, Set.Definable₂]

/-- A unary function `f : M → M` is a *unary `A`-definable map* if it is unary `A`-definable on
`Set.univ`. -/
def IsDefinable₁Map (L : Language) [L.Structure M] (A : Set M) (f : M → M) : Prop :=
  L.IsDefinable₁On A f Set.univ

/-- Definitional equality for `FirstOrder.Language.IsDefinable₁Map`. -/
lemma isDefinable₁Map_def (L : Language) [L.Structure M] (A : Set M) (f : M → M) :
    L.IsDefinable₁Map A f = L.IsDefinable₁On A f Set.univ := rfl

/-- Unfolding characterization of `FirstOrder.Language.IsDefinable₁Map`. -/
@[simp, grind =]
lemma isDefinable₁Map_iff {L : Language} [L.Structure M] {A : Set M} {f : M → M} :
    L.IsDefinable₁Map A f ↔ A.Definable₂ L (Set.univ.graphOn f) := by
  simp [isDefinable₁Map_def, Set.Definable₁]

/-- Equivalence between `IsDefinable₁On` on `Set.univ` and `IsDefinable₁Map`. -/
lemma isDefinable₁On_univ {L : Language} [L.Structure M] {A : Set M} {f : M → M} :
    L.IsDefinable₁On A f Set.univ ↔ L.IsDefinable₁Map A f := by simp [Set.Definable₁]

end DefinableMapDefs

section DefinableMapCalculus

variable {L : Language} {M : Type*} [L.Structure M] {A : Set M} {ι κ μ : Type*}

/-- **Bridge to Mathlib's `Set.DefinableMap`.** For a finite output index set `κ`, graph
definability `L.IsDefinableMap A f` is equivalent to coordinatewise definability
`A.DefinableMap L f`. -/
theorem isDefinableMap_iff_definableMap [Finite κ] {f : (ι → M) → (κ → M)} :
    L.IsDefinableMap A f ↔ A.DefinableMap L f := by
  rw [isDefinableMap_iff]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · rw [Set.DefinableFun]
    let p : ι ⊕ κ → Option ι ⊕ κ := Sum.map some id
    have hEq : A.Definable L {w : Option ι ⊕ κ → M | w (Sum.inr j) = w (Sum.inl none)} :=
      ((L.definableFun_var (Sum.inr j)).of_empty).ofPred_eq
        ((L.definableFun_var (Sum.inl none)).of_empty)
    convert ((h.preimage_comp p).inter hEq).exists_of_finite using 1
    ext w
    simp only [Function.tupleGraph, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_graphOn,
      mem_univ, true_and, p]
    refine ⟨fun hfw ↦ ⟨f (w ∘ some), ?_, hfw⟩, fun ⟨y, hfy, hyw⟩ ↦ ?_⟩
    · change f (w ∘ some) = f (w ∘ some); rfl
    · change f (w ∘ some) = y at hfy
      exact (congrFun hfy j).trans hyw
  · convert Set.definable_iInter_of_finite (fun j : κ ↦
      (h j).preimage_comp (fun | none => Sum.inr j | some i => Sum.inl i)) using 1
    ext z
    simp only [mem_preimage, mem_graphOn, mem_univ, true_and, mem_iInter, Function.tupleGraph,
      Equiv.sumArrowEquivProdArrow]
    exact ⟨fun hfz j ↦ congrFun hfz j, fun hfz ↦ funext hfz⟩

/-- **Bridge to Mathlib's `Set.DefinableFun`.** A unary function `f : M → M` satisfies
`L.IsDefinable₁Map A f` if and only if `v ↦ f (v 0)` on `Fin 1 → M` satisfies `A.DefinableFun L`. -/
theorem isDefinable₁Map_iff_definableFun_fin_one {f : M → M} :
    L.IsDefinable₁Map A f ↔ A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0)) := by
  rw [isDefinable₁Map_iff, Set.Definable₂, Set.DefinableFun]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h.preimage_comp ![some (0 : Fin 1), none] using 1
    ext w; simp [Function.tupleGraph]
  · convert h.preimage_comp (fun | none => (1 : Fin 2) | some _ => 0) using 1
    ext u; simp [Function.tupleGraph]

/-- Equivalence between `IsDefinable₁On` and `IsDefinableOn` over any `[Unique ι]` coordinate
space. -/
theorem isDefinable₁On_iff_isDefinableOn_unique [Unique ι] {f : M → M} {D : Set M} :
    L.IsDefinable₁On A f D ↔
      L.IsDefinableOn A (fun (v : ι → M) (_ : ι) ↦ f (v default)) {v : ι → M | v default ∈ D} := by
  rw [isDefinable₁On_iff, isDefinableOn_iff, Set.Definable₁, Set.Definable₂]
  refine and_congr ⟨fun h ↦ h.preimage_comp (fun _ : Fin 1 ↦ (default : ι)),
    fun h ↦ h.preimage_comp (fun _ : ι ↦ (0 : Fin 1))⟩ ?_
  let e : ι ⊕ ι ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl default else Sum.inr default
      left_inv := by rintro (i | i) <;> simp [Unique.eq_default i]
      right_inv := by intro i; fin_cases i <;> rfl }
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h.preimage_comp e.symm using 1
    ext z; simp [e, Equiv.sumArrowEquivProdArrow, funext_iff, Unique.forall_iff]
  · convert h.preimage_comp e using 1
    ext v; simp [e, Equiv.sumArrowEquivProdArrow, funext_iff]

/-- Equivalence between `IsDefinable₁On` and `IsDefinableOn` over `Unit`. -/
theorem isDefinable₁On_iff_isDefinableOn_unit {f : M → M} {D : Set M} :
    L.IsDefinable₁On A f D ↔
      L.IsDefinableOn A (fun (v : Unit → M) (_ : Unit) ↦ f (v ())) {v : Unit → M | v () ∈ D} :=
  isDefinable₁On_iff_isDefinableOn_unique (ι := Unit)

/-- Equivalence between `IsDefinable₁On` and `IsDefinableOn` over `Fin 1`. -/
theorem isDefinable₁On_iff_isDefinableOn_fin_one {f : M → M} {D : Set M} :
    L.IsDefinable₁On A f D ↔
      L.IsDefinableOn A (fun (v : Fin 1 → M) (_ : Fin 1) ↦ f (v 0)) {v : Fin 1 → M | v 0 ∈ D} :=
  isDefinable₁On_iff_isDefinableOn_unique (ι := Fin 1)

/-- Every coordinate projection `v ↦ v ∘ σ` into a finite index set `κ` is `A`-definable. -/
theorem isDefinableMap_comp_proj [Finite κ] (σ : κ → ι) :
    L.IsDefinableMap A (fun v : ι → M ↦ v ∘ σ) :=
  isDefinableMap_iff_definableMap.mpr fun j ↦ (L.definableFun_var (σ j)).of_empty

/-- The identity map on `ι → M` (`[Finite ι]`) is `A`-definable. -/
theorem isDefinableMap_id [Finite ι] : L.IsDefinableMap A (id : (ι → M) → (ι → M)) :=
  isDefinableMap_comp_proj id

/-- Every constant map into `κ → M` (`[Finite κ]`) with coordinates in `A` is `A`-definable. -/
theorem isDefinableMap_const [Finite κ] {c : κ → M} (hc : ∀ j, c j ∈ A) :
    L.IsDefinableMap A (fun _ : ι → M ↦ c) :=
  isDefinableMap_iff_definableMap.mpr fun j ↦ L.definableFun_const ι (hc j)

/-- Restricting an `A`-definable map on `D` to an `A`-definable subset `D' ⊆ D`. -/
theorem IsDefinableOn.mono {f : (ι → M) → (κ → M)} {D D' : Set (ι → M)}
    (hf : L.IsDefinableOn A f D) (hD' : A.Definable L D') (hsub : D' ⊆ D) :
    L.IsDefinableOn A f D' := by
  refine ⟨hD', ?_⟩
  convert hf.2.inter (hD'.preimage_comp Sum.inl) using 1; ext z
  have hfst : (Equiv.sumArrowEquivProdArrow ι κ M z).1 = z ∘ Sum.inl := rfl
  simp only [mem_preimage, mem_graphOn, mem_inter_iff, hfst]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩

/-- Congruence of `IsDefinableOn` under pointwise equality on `D`. -/
theorem IsDefinableOn.congr {f g : (ι → M) → (κ → M)} {D : Set (ι → M)}
    (hf : L.IsDefinableOn A f D) (hfg : Set.EqOn f g D) : L.IsDefinableOn A g D :=
  ⟨hf.1, Set.graphOn_inj.mpr hfg ▸ hf.2⟩

/-- Pointwise congruence equivalence for `FirstOrder.Language.IsDefinableOn`. -/
theorem isDefinableOn_congr {f g : (ι → M) → (κ → M)} {D : Set (ι → M)}
    (hfg : Set.EqOn f g D) : L.IsDefinableOn A f D ↔ L.IsDefinableOn A g D :=
  ⟨(·.congr hfg), (·.congr hfg.symm)⟩

/-- Piecewise gluing of `A`-definable maps along `D₁` and `D₂ \ D₁`. -/
theorem IsDefinableOn.glue {f₁ f₂ h : (ι → M) → (κ → M)} {D₁ D₂ : Set (ι → M)}
    (hf₁ : L.IsDefinableOn A f₁ D₁) (hf₂ : L.IsDefinableOn A f₂ D₂)
    (hh₁ : Set.EqOn h f₁ D₁) (hh₂ : Set.EqOn h f₂ (D₂ \ D₁)) :
    L.IsDefinableOn A h (D₁ ∪ D₂) := by
  refine ⟨hf₁.1.union hf₂.1, ?_⟩
  rw [← Set.union_sdiff_self (s := D₁) (t := D₂), Set.graphOn_union, Set.preimage_union]
  exact (hf₁.congr hh₁.symm).2.union
    ((hf₂.mono (hf₂.1.sdiff hf₁.1) Set.sdiff_subset).congr hh₂.symm).2

/-- Direct image of an `A`-definable subset `S ⊆ D` under an `A`-definable map (`[Finite ι]`). -/
theorem IsDefinableOn.image [Finite ι] {f : (ι → M) → (κ → M)} {D S : Set (ι → M)}
    (hf : L.IsDefinableOn A f D) (hS : A.Definable L S) (hSD : S ⊆ D) :
    A.Definable L (f '' S) := by
  convert ((hf.mono hS hSD).2.preimage_comp Sum.swap).exists_of_finite using 1
  ext y; simp only [mem_image, mem_ofPred_eq, mem_preimage, mem_graphOn]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hfx⟩; change x ∈ S at hx; change f x = y at hfx; exact ⟨x, hx, hfx⟩

/-- Restricted preimage `D ∩ f ⁻¹' T` of an `A`-definable set `T` (`[Finite κ]`). -/
theorem IsDefinableOn.inter_preimage [Finite κ] {f : (ι → M) → (κ → M)} {D : Set (ι → M)}
    {T : Set (κ → M)} (hf : L.IsDefinableOn A f D) (hT : A.Definable L T) :
    A.Definable L (D ∩ f ⁻¹' T) := by
  convert (hf.2.inter (hT.preimage_comp Sum.inr)).exists_of_finite using 1
  ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_graphOn]
  refine ⟨fun ⟨hxD, hfxT⟩ ↦ ⟨f x, ⟨hxD, rfl⟩, hfxT⟩, fun ⟨y, ⟨hxD, hfx⟩, hyT⟩ ↦ ?_⟩
  change x ∈ D at hxD; change f x = y at hfx; exact ⟨hxD, hfx.symm ▸ hyT⟩

/-- Every fiber `D ∩ f ⁻¹' {y}` over `y : κ → M` (`[Finite κ]`, `∀ j, y j ∈ A`) is `A`-definable. -/
theorem IsDefinableOn.fiber [Finite κ] {f : (ι → M) → (κ → M)} {D : Set (ι → M)}
    {y : κ → M} (hf : L.IsDefinableOn A f D) (hy : ∀ j, y j ∈ A) :
    A.Definable L (D ∩ f ⁻¹' {y}) := by
  refine hf.inter_preimage ?_
  convert Set.definable_iInter_of_finite
    (fun j : κ ↦ ((L.definableFun_var j).of_empty).ofPred_eq_const (hy j)) using 1
  ext v; simp [funext_iff]

/-- Composition of `A`-definable maps when `Set.MapsTo f D E` and `[Finite κ]`. -/
theorem IsDefinableOn.comp [Finite κ] {f : (ι → M) → (κ → M)} {g : (κ → M) → (μ → M)}
    {D : Set (ι → M)} {E : Set (κ → M)}
    (hf : L.IsDefinableOn A f D) (hg : L.IsDefinableOn A g E) (hDE : Set.MapsTo f D E) :
    L.IsDefinableOn A (g ∘ f) D := by
  let p₁ : ι ⊕ κ → (ι ⊕ μ) ⊕ κ := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let p₂ : κ ⊕ μ → (ι ⊕ μ) ⊕ κ := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  refine isDefinableOn_iff.mpr ⟨hf.1, ?_⟩
  convert ((hf.2.preimage_comp p₁).inter (hg.2.preimage_comp p₂)).exists_of_finite using 1
  ext z; simp only [mem_preimage, mem_graphOn, mem_inter_iff, mem_ofPred_eq, Function.comp_apply]
  refine ⟨fun ⟨hzD, hgfz⟩ ↦ ⟨f (z ∘ Sum.inl), ⟨hzD, rfl⟩, ⟨hDE hzD, hgfz⟩⟩,
    fun ⟨y, ⟨hzD, hfy⟩, ⟨_, hgy⟩⟩ ↦ ?_⟩
  change z ∘ Sum.inl ∈ D at hzD; change f (z ∘ Sum.inl) = y at hfy; change g y = z ∘ Sum.inr at hgy
  exact ⟨hzD, (congrArg g hfy).trans hgy⟩

/-- The unary identity map `id : M → M` is `A`-definable. -/
theorem isDefinable₁Map_id : L.IsDefinable₁Map A (id : M → M) :=
  isDefinable₁Map_iff_definableFun_fin_one.mpr ((L.definableFun_var 0).of_empty)

/-- Every unary constant map `fun _ ↦ c` with `c ∈ A` is `A`-definable. -/
theorem isDefinable₁Map_const {c : M} (hc : c ∈ A) : L.IsDefinable₁Map A (fun _ : M ↦ c) :=
  isDefinable₁Map_iff_definableFun_fin_one.mpr (L.definableFun_const (Fin 1) hc)

/-- A constant function `fun _ ↦ c` (`c ∈ A`) is unary `A`-definable on every unary `A`-definable
domain `D ⊆ M`. -/
theorem isDefinable₁On_const {D : Set M} (hD : A.Definable₁ L D) {c : M} (hc : c ∈ A) :
    L.IsDefinable₁On A (fun _ ↦ c) D :=
  isDefinable₁On_iff_isDefinableOn_unit.mpr <|
    (isDefinableMap_const (fun _ ↦ hc)).mono (hD.preimage_comp (fun _ : Fin 1 ↦ ())) (subset_univ _)

/-- Restriction of a unary `A`-definable function to a unary `A`-definable subset `D' ⊆ D`. -/
theorem IsDefinable₁On.mono {f : M → M} {D D' : Set M}
    (hf : L.IsDefinable₁On A f D) (hD' : A.Definable₁ L D') (hsub : D' ⊆ D) :
    L.IsDefinable₁On A f D' :=
  isDefinable₁On_iff_isDefinableOn_unit.mpr <|
    (isDefinable₁On_iff_isDefinableOn_unit.mp hf).mono (hD'.preimage_comp (fun _ : Fin 1 ↦ ()))
      fun _ hv ↦ hsub hv

/-- Congruence of `IsDefinable₁On` under pointwise equality on `D`. -/
theorem IsDefinable₁On.congr {f g : M → M} {D : Set M}
    (hf : L.IsDefinable₁On A f D) (hfg : Set.EqOn f g D) : L.IsDefinable₁On A g D :=
  ⟨hf.1, Set.graphOn_inj.mpr hfg ▸ hf.2⟩

/-- Congruence equivalence for `FirstOrder.Language.IsDefinable₁On`. -/
theorem isDefinable₁On_congr {f g : M → M} {D : Set M}
    (hfg : Set.EqOn f g D) : L.IsDefinable₁On A f D ↔ L.IsDefinable₁On A g D :=
  ⟨(·.congr hfg), (·.congr hfg.symm)⟩

/-- Piecewise gluing for unary `A`-definable functions on `D₁` and `D₂`. -/
theorem IsDefinable₁On.glue {f₁ f₂ h : M → M} {D₁ D₂ : Set M}
    (hf₁ : L.IsDefinable₁On A f₁ D₁) (hf₂ : L.IsDefinable₁On A f₂ D₂)
    (hh₁ : Set.EqOn h f₁ D₁) (hh₂ : Set.EqOn h f₂ (D₂ \ D₁)) :
    L.IsDefinable₁On A h (D₁ ∪ D₂) :=
  isDefinable₁On_iff_isDefinableOn_unit.mpr <|
    (isDefinable₁On_iff_isDefinableOn_unit.mp hf₁).glue
      (isDefinable₁On_iff_isDefinableOn_unit.mp hf₂)
      (fun _ hv ↦ funext fun _ ↦ hh₁ hv) (fun _ ⟨hv2, hv1⟩ ↦ funext fun _ ↦ hh₂ ⟨hv2, hv1⟩)

/-- Direct image of a unary `A`-definable subset `S ⊆ D` under a unary `A`-definable function. -/
theorem IsDefinable₁On.image {f : M → M} {D S : Set M}
    (hf : L.IsDefinable₁On A f D) (hS : A.Definable₁ L S) (hSD : S ⊆ D) :
    A.Definable₁ L (f '' S) := by
  rw [Set.Definable₁]
  convert ((isDefinable₁On_iff_isDefinableOn_unit.mp hf).image
    (hS.preimage_comp (fun _ : Fin 1 ↦ ())) (fun _ hv ↦ hSD hv)).preimage_comp
    (fun _ : Unit ↦ (0 : Fin 1)) using 1
  ext v; simp only [mem_ofPred_eq, mem_image, mem_preimage]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨fun _ ↦ x, hx, funext fun ⟨⟩ ↦ hfx⟩,
    fun ⟨w, hw, hfw⟩ ↦ ⟨w (), hw, congrFun hfw ()⟩⟩

/-- Restricted preimage `D ∩ f ⁻¹' T` of a unary `A`-definable set `T`. -/
theorem IsDefinable₁On.inter_preimage {f : M → M} {D T : Set M}
    (hf : L.IsDefinable₁On A f D) (hT : A.Definable₁ L T) :
    A.Definable₁ L (D ∩ f ⁻¹' T) :=
  ((isDefinable₁On_iff_isDefinableOn_unit.mp hf).inter_preimage
    (hT.preimage_comp (fun _ : Fin 1 ↦ ()))).preimage_comp (fun _ : Unit ↦ (0 : Fin 1))

/-- Every fiber `{x ∈ D | f x = y}` over a parameter `y ∈ A` is unary `A`-definable. -/
theorem IsDefinable₁On.fiber {f : M → M} {D : Set M} {y : M}
    (hf : L.IsDefinable₁On A f D) (hy : y ∈ A) :
    A.Definable₁ L {x : M | x ∈ D ∧ f x = y} :=
  hf.inter_preimage (Set.Definable.singleton_of_mem L hy)

/-- Composition `g ∘ f` of unary `A`-definable functions when `Set.MapsTo f D E`. -/
theorem IsDefinable₁On.comp {f g : M → M} {D E : Set M}
    (hf : L.IsDefinable₁On A f D) (hg : L.IsDefinable₁On A g E) (hDE : Set.MapsTo f D E) :
    L.IsDefinable₁On A (g ∘ f) D :=
  isDefinable₁On_iff_isDefinableOn_unit.mpr <|
    (isDefinable₁On_iff_isDefinableOn_unit.mp hf).comp
      (isDefinable₁On_iff_isDefinableOn_unit.mp hg) fun _ hv ↦ hDE hv

/-- The equality locus `{x ∈ D | f x = g x}` of two unary `A`-definable functions on `D`. -/
theorem IsDefinable₁On.definable₁_setOf_eq {f g : M → M} {D : Set M}
    (hf : L.IsDefinable₁On A f D) (hg : L.IsDefinable₁On A g D) :
    A.Definable₁ L {x : M | x ∈ D ∧ f x = g x} := by
  rw [Set.Definable₁]
  let p : Fin 2 → Fin 1 ⊕ Fin 1 := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
  convert ((hf.2.preimage_comp p).inter (hg.2.preimage_comp p)).exists_of_finite using 1
  ext v; simp only [mem_ofPred_eq, mem_graphOn, mem_inter_iff, mem_preimage, p]
  exact ⟨fun ⟨hvD, hfg⟩ ↦ ⟨fun _ ↦ f (v 0), ⟨hvD, rfl⟩, ⟨hvD, hfg.symm⟩⟩,
    fun ⟨_, ⟨hvD, hfu⟩, ⟨_, hgu⟩⟩ ↦ ⟨hvD, hfu.trans hgu.symm⟩⟩

/-- In an ordered structure, `{x ∈ D | f x ≤ g x}` is unary `A`-definable. -/
theorem IsDefinable₁On.definable₁_setOf_le [Preorder M] [L.IsOrdered] [L.OrderedStructure M]
    {f g : M → M} {D : Set M} (hf : L.IsDefinable₁On A f D) (hg : L.IsDefinable₁On A g D) :
    A.Definable₁ L {x : M | x ∈ D ∧ f x ≤ g x} := by
  rw [Set.Definable₁]
  let p₁ : Fin 2 → Fin 1 ⊕ Fin 2 := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
  let p₂ : Fin 2 → Fin 1 ⊕ Fin 2 := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 1
  have hle0 : (∅ : Set M).Definable L {w : Fin 1 ⊕ Fin 2 → M | w (Sum.inr 0) ≤ w (Sum.inr 1)} :=
    Set.empty_definable_iff.mpr ⟨Term.le (α := Fin 1 ⊕ Fin 2) (n := 0)
      (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inr 1))),
      by ext w; simp [Formula.Realize]⟩
  convert ((hf.2.preimage_comp p₁).inter
    ((hg.2.preimage_comp p₂).inter (hle0.mono (empty_subset A)))).exists_of_finite using 1
  ext v; simp only [mem_ofPred_eq, mem_graphOn, mem_inter_iff, mem_preimage, p₁, p₂]
  exact ⟨fun ⟨hvD, hfg⟩ ↦ ⟨![f (v 0), g (v 0)], ⟨hvD, rfl⟩, ⟨hvD, rfl⟩, hfg⟩,
    fun ⟨_, ⟨hvD, hfu⟩, ⟨_, hgu⟩, hle⟩ ↦ ⟨hvD, hfu.symm ▸ hgu.symm ▸ hle⟩⟩

/-- In a linearly ordered structure, `{x ∈ D | f x < g x}` is unary `A`-definable. -/
theorem IsDefinable₁On.definable₁_setOf_lt [LinearOrder M] [L.IsOrdered] [L.OrderedStructure M]
    {f g : M → M} {D : Set M} (hf : L.IsDefinable₁On A f D) (hg : L.IsDefinable₁On A g D) :
    A.Definable₁ L {x : M | x ∈ D ∧ f x < g x} := by
  have heq : {x : M | x ∈ D ∧ f x < g x} = D \ {x : M | x ∈ D ∧ g x ≤ f x} := by
    ext x; simp only [mem_ofPred_eq, mem_sdiff, not_and, not_le]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, fun _ ↦ hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt hx⟩⟩
  rw [heq]; exact Set.Definable.sdiff hf.1 (hg.definable₁_setOf_le hf)

/-- Pointwise maximum `fun x ↦ max (f x) (g x)` of two unary `A`-definable functions on `D`. -/
theorem IsDefinable₁On.max [LinearOrder M] [L.IsOrdered] [L.OrderedStructure M]
    {f g : M → M} {D : Set M} (hf : L.IsDefinable₁On A f D) (hg : L.IsDefinable₁On A g D) :
    L.IsDefinable₁On A (fun x ↦ Max.max (f x) (g x)) D := by
  let D₁ := {x : M | x ∈ D ∧ f x ≤ g x}
  rw [← Set.union_eq_self_of_subset_left (s := D₁) (t := D) fun _ hx ↦ hx.1]
  exact (hg.mono (hf.definable₁_setOf_le hg) fun _ hx ↦ hx.1).glue hf (fun _ hx ↦ max_eq_right hx.2)
    (fun x ⟨hxD, hxnot⟩ ↦ max_eq_left (le_of_lt (lt_of_not_ge fun hle ↦ hxnot ⟨hxD, hle⟩)))

/-- Pointwise minimum `fun x ↦ min (f x) (g x)` of two unary `A`-definable functions on `D`. -/
theorem IsDefinable₁On.min [LinearOrder M] [L.IsOrdered] [L.OrderedStructure M]
    {f g : M → M} {D : Set M} (hf : L.IsDefinable₁On A f D) (hg : L.IsDefinable₁On A g D) :
    L.IsDefinable₁On A (fun x ↦ Min.min (f x) (g x)) D := by
  let D₁ := {x : M | x ∈ D ∧ f x ≤ g x}
  rw [← Set.union_eq_self_of_subset_left (s := D₁) (t := D) fun _ hx ↦ hx.1]
  exact (hf.mono (hf.definable₁_setOf_le hg) fun _ hx ↦ hx.1).glue hg (fun _ hx ↦ min_eq_left hx.2)
    (fun x ⟨hxD, hxnot⟩ ↦ min_eq_right (le_of_lt (lt_of_not_ge fun hle ↦ hxnot ⟨hxD, hle⟩)))

/-- Closed intervals `Set.Icc a b` with endpoints in `A` are unary `A`-definable in any ordered
structure. -/
theorem definable₁_Icc [Preorder M] [L.IsOrdered] [L.OrderedStructure M] {a b : M}
    (ha : a ∈ A) (hb : b ∈ A) : A.Definable₁ L (Set.Icc a b) := by
  have hid : L.IsDefinable₁On A id Set.univ := isDefinable₁On_univ.mpr isDefinable₁Map_id
  have hca : L.IsDefinable₁On A (fun _ ↦ a) Set.univ :=
    isDefinable₁On_univ.mpr (isDefinable₁Map_const ha)
  have hcb : L.IsDefinable₁On A (fun _ ↦ b) Set.univ :=
    isDefinable₁On_univ.mpr (isDefinable₁Map_const hb)
  have heq : Set.Icc a b =
      {x : M | x ∈ Set.univ ∧ a ≤ x} ∩ {x : M | x ∈ Set.univ ∧ x ≤ b} := by
    ext x; simp [Set.mem_Icc]
  rw [heq]
  exact Set.Definable.inter (hca.definable₁_setOf_le hid) (hid.definable₁_setOf_le hcb)

/-- Open intervals `Set.Ioo a b` with endpoints in `A` are unary `A`-definable in any linearly
ordered structure. -/
theorem definable₁_Ioo [LinearOrder M] [L.IsOrdered] [L.OrderedStructure M] {a b : M}
    (ha : a ∈ A) (hb : b ∈ A) : A.Definable₁ L (Set.Ioo a b) := by
  have hid : L.IsDefinable₁On A id Set.univ := isDefinable₁On_univ.mpr isDefinable₁Map_id
  have hca : L.IsDefinable₁On A (fun _ ↦ a) Set.univ :=
    isDefinable₁On_univ.mpr (isDefinable₁Map_const ha)
  have hcb : L.IsDefinable₁On A (fun _ ↦ b) Set.univ :=
    isDefinable₁On_univ.mpr (isDefinable₁Map_const hb)
  have heq : Set.Ioo a b =
      {x : M | x ∈ Set.univ ∧ a < x} ∩ {x : M | x ∈ Set.univ ∧ x < b} := by
    ext x; simp [Set.mem_Ioo]
  rw [heq]
  exact Set.Definable.inter (hca.definable₁_setOf_lt hid) (hid.definable₁_setOf_lt hcb)

end DefinableMapCalculus

section DefinableMapWitnesses

/-- Nontrivial positive witness for `FirstOrder.Language.IsDefinableOn` on `ℚ`. -/
theorem exists_nontrivial_isDefinableOn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M)
      (f : (Fin 1 → M) → (Fin 1 → M)) (D : Set (Fin 1 → M)),
      Nontrivial M ∧ L.IsDefinableOn A f D :=
  ⟨Language.order, ℚ, orderStructure ℚ, Set.univ, id, Set.univ, inferInstance,
    let := orderStructure ℚ; isDefinableMap_id⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsDefinableOn` on `ℚ`. -/
theorem exists_nontrivial_not_isDefinableOn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M)
      (f : (Fin 1 → M) → (Fin 1 → M)) (D : Set (Fin 1 → M)),
      Nontrivial M ∧ ¬ L.IsDefinableOn A f D := by
  let := orderStructure ℚ
  have := isOMinimal_rat_order
  refine ⟨Language.order, ℚ, orderStructure ℚ, Set.univ, id,
    {v : Fin 1 → ℚ | v 0 ∈ Set.range (Int.cast : ℤ → ℚ)}, inferInstance, fun h ↦ ?_⟩
  have hdef₁ : (Set.univ : Set ℚ).Definable₁ Language.order (Set.range (Int.cast : ℤ → ℚ)) := h.1
  exact not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat
    hdef₁.isFiniteUnionOfPointsAndIntervals

/-- Nontrivial positive witness for `FirstOrder.Language.IsDefinableMap` on `ℚ`. -/
theorem exists_nontrivial_isDefinableMap :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M)
      (f : (Fin 1 → M) → (Fin 1 → M)),
      Nontrivial M ∧ L.IsDefinableMap A f :=
  ⟨Language.order, ℚ, orderStructure ℚ, Set.univ, id, inferInstance,
    let := orderStructure ℚ; isDefinableMap_id⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsDefinableMap` on `ℚ`. -/
theorem exists_nontrivial_not_isDefinableMap :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M)
      (f : (Fin 1 → M) → (Fin 1 → M)),
      Nontrivial M ∧ ¬ L.IsDefinableMap A f := by
  classical
  let := orderStructure ℚ
  have := isOMinimal_rat_order
  let g : (Fin 1 → ℚ) → (Fin 1 → ℚ) :=
    fun v _ ↦ if v 0 ∈ Set.range (Int.cast : ℤ → ℚ) then 1 else 0
  refine ⟨Language.order, ℚ, orderStructure ℚ, Set.univ, g, inferInstance, fun hg ↦ ?_⟩
  have hfib : (Set.univ : Set ℚ).Definable₁ Language.order (Set.range (Int.cast : ℤ → ℚ)) := by
    rw [Set.Definable₁]
    convert (isDefinableOn_univ.mpr hg).fiber (y := fun _ : Fin 1 ↦ (1 : ℚ))
      (fun _ ↦ mem_univ _) using 1
    ext v; simp [g, funext_iff]
  exact not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat
    hfib.isFiniteUnionOfPointsAndIntervals

/-- Nontrivial positive witness for `FirstOrder.Language.IsDefinable₁Map` on `ℚ`. -/
theorem exists_nontrivial_isDefinable₁Map :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M) (f : M → M),
      Nontrivial M ∧ L.IsDefinable₁Map A f :=
  ⟨Language.order, ℚ, orderStructure ℚ, Set.univ, id, inferInstance,
    let := orderStructure ℚ; isDefinable₁Map_id⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsDefinable₁Map` on `ℚ`. -/
theorem exists_nontrivial_not_isDefinable₁Map :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M) (f : M → M),
      Nontrivial M ∧ ¬ L.IsDefinable₁Map A f := by
  classical
  let := orderStructure ℚ
  have := isOMinimal_rat_order
  let g : ℚ → ℚ := fun x ↦ if x ∈ Set.range (Int.cast : ℤ → ℚ) then 1 else 0
  refine ⟨Language.order, ℚ, orderStructure ℚ, Set.univ, g, inferInstance, fun hg ↦ ?_⟩
  have hfib : (Set.univ : Set ℚ).Definable₁ Language.order {x : ℚ | x ∈ Set.univ ∧ g x = 1} :=
    (isDefinable₁On_univ.mpr hg).fiber (mem_univ (1 : ℚ))
  have heq : {x : ℚ | x ∈ Set.univ ∧ g x = 1} = Set.range (Int.cast : ℤ → ℚ) := by ext x; simp [g]
  rw [heq] at hfib
  exact not_isFiniteUnionOfPointsAndIntervals_range_intCast_rat
    hfib.isFiniteUnionOfPointsAndIntervals

/-- Nontrivial positive witness for `FirstOrder.Language.IsDefinable₁On` on `ℚ`. -/
theorem exists_nontrivial_isDefinable₁On :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M) (f : M → M) (D : Set M),
      Nontrivial M ∧ L.IsDefinable₁On A f D :=
  ⟨Language.order, ℚ, orderStructure ℚ, Set.univ, id, Set.univ, inferInstance,
    let := orderStructure ℚ; isDefinable₁Map_id⟩

/-- Nontrivial negative witness for `FirstOrder.Language.IsDefinable₁On` on `ℚ`. -/
theorem exists_nontrivial_not_isDefinable₁On :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (A : Set M) (f : M → M) (D : Set M),
      Nontrivial M ∧ ¬ L.IsDefinable₁On A f D := by
  obtain ⟨L, M, hS, A, f, hnt, hnot⟩ := exists_nontrivial_not_isDefinable₁Map
  exact ⟨L, M, hS, A, f, Set.univ, hnt, fun h ↦ hnot (@isDefinable₁On_univ M L hS A f |>.mp h)⟩

end DefinableMapWitnesses

end FirstOrder.Language
