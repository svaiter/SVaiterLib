import Mathlib
import SVaiterLib.Conservative.Tame.ProjectionFormula
import SVaiterLib.OMinimal.Cells

/-!
# Whitney (a) stratifications of definable functions

Construction of a finite definable `C¹` Whitney-(a) stratification of `ℝ^n`, compatible with finitely many
definable sets, on whose strata a continuous definable `f` is `C¹` and whose graph stratification is
Whitney-(a) (van den Dries–Miller, *Geometric categories and o-minimal structures*, 4.8; Loi 1998), the
o-minimal input of arXiv:1909.10300v4, Theorem 3.

## Main definitions

* `WhitneyAt X Y y`: Whitney (a) for `(X, Y)` at `y` (as in `SVaiterLib.Conservative.HasWhitneyA`);
  `whitneyBad X Y`, `graphWhitneyBad f X Y`: the points of `Y` where it fails (for the graphs).
* `WhitneyBadSetLemma D`, `WhitneyBadSetLemmaGraph D`: the **bad-set lemma** for `D` (Kurdyka–Raby, Loi):
  for definable `C¹` submanifolds `∅ ≠ Y ⊆ cl X \ X`, the bad set is definable of dimension `< dim Y`.
  These are `Prop`s, the hypotheses of the main theorem here; they are proved for every o-minimal
  structure in `SVaiterLib.OMinimal.BadSetLemma` (`whitneyBadSetLemma`) and
  `SVaiterLib.OMinimal.BadSetGraph` (`whitneyBadSetLemmaGraph`).
* `PartialStrat`: the invariant of the construction.

## Main results

* `exists_whitneyStratification_of_badSet`: the stratification theorem, conditional on the bad-set lemma (the
  unconditional form is `exists_whitneyStratification` in `SVaiterLib.OMinimal.WhitneyStratification`).

## Construction

Downward induction on the dimension (`partialStrat_step`): the strata already built cover the complement
of a closed definable set `F` with `dim F ≤ e`. Take a `C¹` cell decomposition adapted to `F`, to the given
sets and to the closures of the strata built, on whose cells `f` is `C¹`. The new remainder `F'` is the
closure of the union of the cells of dimension `< e` in `F`, of the frontiers `cl C \ C` of the
`e`-dimensional cells `C ⊆ F`, and of the Whitney bad sets of the pairs (old stratum `S`, cell `C ⊆ cl S`)
and of their graphs; by the frontier inequality and the bad-set lemma, `dim F' < e`. The new strata are the
`C \ F'`. The frontier condition comes from the adaptation to the closures `cl S` and from
`cl (C \ F') \ (C \ F') ⊆ F'`.
-/

open Set Filter Topology
open Real.OMinimalStructure
open SVaiterLib.Conservative (IsSubmanifold tangentSpace IsCrOn HasWhitneyA IsStratification)

namespace SVaiterLib.OMinimal

/-! ### Whitney (a) at a point, bad sets -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Whitney (a) condition for `(X, Y)` at `y`**: for every sequence `u k ∈ X` tending to `y` whose tangent
spaces converge to `𝒯` (orthogonal projections converging in operator norm), `T_y Y ⊆ 𝒯`. -/
def WhitneyAt (X Y : Set E) (y : E) : Prop :=
  ∀ (u : ℕ → E) (𝒯 : Submodule ℝ E), (∀ k, u k ∈ X) → Tendsto u atTop (𝓝 y) →
    Tendsto (fun k ↦ (tangentSpace X (u k)).starProjection) atTop (𝓝 𝒯.starProjection) →
    tangentSpace Y y ≤ 𝒯

/-- The points of `Y` where `(X, Y)` is not Whitney-(a) regular. -/
def whitneyBad (X Y : Set E) : Set E := {y ∈ Y | ¬ WhitneyAt X Y y}

theorem WhitneyAt.congr_tangentSpace {X Y Y' : Set E} {y : E} (h : WhitneyAt X Y y)
    (hT : tangentSpace Y' y = tangentSpace Y y) : WhitneyAt X Y' y := by
  intro u 𝒯 hu hlim hT'
  rw [hT]
  exact h u 𝒯 hu hlim hT'

theorem hasWhitneyA_iff {n : ℕ} {M : Fin n → Set E} :
    HasWhitneyA M ↔ ∀ i j, i ≠ j → ∀ y ∈ closure (M i) ∩ M j, WhitneyAt (M i) (M j) y :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem IsSubmanifold.inter_isOpen {r : ℕ} {M O : Set E} (hM : IsSubmanifold r M) (hO : IsOpen O) :
    IsSubmanifold r (M ∩ O) := by
  intro x hx
  obtain ⟨T, hT, g, U, hU, hxU, hg, hMU⟩ := hM x hx.1
  refine ⟨T, hT, g, U ∩ O, hU.inter hO, ⟨hxU, hx.2⟩, hg, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨hyM, hyO⟩, hyU, -⟩
    have : y ∈ M ∩ U := ⟨hyM, hyU⟩
    rw [hMU] at this
    exact ⟨⟨hyU, hyO⟩, this.2⟩
  · rintro ⟨⟨hyU, hyO⟩, hy⟩
    have : y ∈ M ∩ U := by rw [hMU]; exact ⟨hyU, hy⟩
    exact ⟨⟨this.1, hyO⟩, hyU, hyO⟩

omit [FiniteDimensional ℝ E] in
theorem IsCrOn.mono {r : ℕ} {f : E → ℝ} {M M' : Set E} (h : IsCrOn r f M) (hM : M' ⊆ M) :
    IsCrOn r f M' := by
  intro x hx
  obtain ⟨U, hU, hxU, F, hF, hfF⟩ := h x (hM hx)
  exact ⟨U, hU, hxU, F, hF, fun y hy ↦ hfF ⟨hM hy.1, hy.2⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The first component of a point of the graph. -/
theorem fst_mem_closure_of_mem_closure_graphOn {f : E → ℝ} {M : Set E} {z : WithLp 2 (E × ℝ)}
    (hz : z ∈ closure (Conservative.graphOn f M)) : (WithLp.ofLp z).1 ∈ closure M := by
  have hc : Continuous fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).1 :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E ℝ)
  refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨z, hz, rfl⟩)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  simpa using hy

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem graphOn_inter_isOpen (f : E → ℝ) (M O : Set E) :
    Conservative.graphOn f (M ∩ O) = Conservative.graphOn f M ∩ {z | (WithLp.ofLp z).1 ∈ O} := by
  ext z
  constructor
  · rintro ⟨y, ⟨hyM, hyO⟩, rfl⟩
    exact ⟨⟨y, hyM, rfl⟩, by simpa using hyO⟩
  · rintro ⟨⟨y, hyM, rfl⟩, hyO⟩
    exact ⟨y, ⟨hyM, by simpa using hyO⟩, rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isOpen_fst_preimage {O : Set E} (hO : IsOpen O) :
    IsOpen {z : WithLp 2 (E × ℝ) | (WithLp.ofLp z).1 ∈ O} :=
  hO.preimage (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E ℝ))

end General

/-! ### The bad-set lemma (hypothesis) -/

variable {D : Real.OMinimalStructure}

/-- **Whitney (a) bad-set lemma** (Kurdyka–Raby, Loi; van den Dries–Miller, *Geometric categories and
o-minimal structures*, 4.8), for `D`: for definable `C¹` submanifolds `X`, `Y` of `ℝ^n` with
`∅ ≠ Y ⊆ cl X \ X`, the set of points of `Y` where `(X, Y)` is not Whitney-(a) regular is definable of
dimension `< dim Y`. The hypothesis of the stratification theorem below; proved for every o-minimal
structure in `SVaiterLib.OMinimal.BadSetLemma` (`whitneyBadSetLemma`). -/
def WhitneyBadSetLemma (D : Real.OMinimalStructure) : Prop :=
  ∀ (n : ℕ) (X Y : Set (EuclideanSpace ℝ (Fin n))), D.IsDefinableEuclidean X →
    D.IsDefinableEuclidean Y → IsSubmanifold 1 X → IsSubmanifold 1 Y → Y ⊆ closure X \ X →
    Y.Nonempty → D.IsDefinableEuclidean (whitneyBad X Y) ∧ dimE (whitneyBad X Y) < dimE Y

/-- The points `y ∈ Y` where the graphs of `f|X`, `f|Y` are not Whitney-(a) regular at `(y, f y)`. -/
def graphWhitneyBad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ Y | ¬ WhitneyAt (Conservative.graphOn f X) (Conservative.graphOn f Y) (WithLp.toLp 2 (y, f y))}

/-- **The bad-set lemma for graphs**: the instance of `WhitneyBadSetLemma` for the graphs `graph f|X`,
`graph f|Y` in `ℝ^{n+1}` (definable `C¹` submanifolds when `f` is definable, continuous and `C¹` on `X` and
`Y`), projected back to `Y`. Proved for every o-minimal structure in `SVaiterLib.OMinimal.BadSetGraph`
(`whitneyBadSetLemmaGraph`), by transporting along the linear isometry `WithLp 2 (ℝ^n × ℝ) ≃ ℝ^{n+1}`. -/
def WhitneyBadSetLemmaGraph (D : Real.OMinimalStructure) : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (X Y : Set (EuclideanSpace ℝ (Fin n))),
    D.IsDefinableEuclideanFun univ f → Continuous f → D.IsDefinableEuclidean X →
    D.IsDefinableEuclidean Y → IsSubmanifold 1 X → IsSubmanifold 1 Y → IsCrOn 1 f X → IsCrOn 1 f Y →
    Y ⊆ closure X \ X → Y.Nonempty →
    D.IsDefinableEuclidean (graphWhitneyBad f X Y) ∧ dimE (graphWhitneyBad f X Y) < dimE Y

/-! ### Finite unions in `EuclideanSpace` -/

theorem isDefinableEuclidean_biUnion {ι : Type*} {n : ℕ} (s : Finset ι)
    {A : ι → Set (EuclideanSpace ℝ (Fin n))} (hA : ∀ i ∈ s, D.IsDefinableEuclidean (A i)) :
    D.IsDefinableEuclidean (⋃ i ∈ s, A i) := by
  rw [isDefinableEuclidean_iff]
  refine (IsDefinable.biUnion_finset s hA).of_eq ?_
  ext x
  simp

theorem dimE_biUnion_lt {ι : Type*} {n k : ℕ} (s : Finset ι) {A : ι → Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ i ∈ s, D.IsDefinableEuclidean (A i)) (hk : ∀ i ∈ s, dimE (A i) < k) :
    dimE (⋃ i ∈ s, A i) < k := by
  have : {x : Fin n → ℝ | WithLp.toLp 2 x ∈ ⋃ i ∈ s, A i} = ⋃ i ∈ s, {x | WithLp.toLp 2 x ∈ A i} := by
    ext x; simp
  rw [dimE, this, dim_biUnion_finset s hA]
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr hk

theorem dimE_union_lt {n k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : D.IsDefinableEuclidean A)
    (hB : D.IsDefinableEuclidean B) (hAk : dimE A < k) (hBk : dimE B < k) : dimE (A ∪ B) < k := by
  rw [dimE_union hA hB]
  exact max_lt hAk hBk

/-! ### The inductive construction -/

/-- Invariant of the construction of a Whitney stratification, from the top dimension down: the strata built
so far (`𝒮`) cover the complement of a closed definable set `F` of dimension `< k`, and satisfy all the
required properties among themselves. -/
structure PartialStrat (D : Real.OMinimalStructure) {n : ℕ} (𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (𝒮 : Finset (Set (EuclideanSpace ℝ (Fin n)))) : Prop where
  isClosed : IsClosed F
  definable : D.IsDefinableEuclidean F
  dim_lt : dimE F < k
  iUnion_eq : ⋃ S ∈ 𝒮, S = Fᶜ
  disjoint : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → Disjoint S S'
  definable_mem : ∀ S ∈ 𝒮, D.IsDefinableEuclidean S
  isSubmanifold : ∀ S ∈ 𝒮, IsSubmanifold 1 S
  isCrOn : ∀ S ∈ 𝒮, IsCrOn 1 f S
  adapted : ∀ S ∈ 𝒮, ∀ A ∈ 𝒜, S ⊆ A ∨ Disjoint S A
  frontier : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → (closure S ∩ S').Nonempty → S' ⊆ closure S \ S
  whitney : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → ∀ y ∈ closure S ∩ S', WhitneyAt S S' y
  whitneyGraph : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' →
    ∀ z ∈ closure (Conservative.graphOn f S) ∩ Conservative.graphOn f S',
      WhitneyAt (Conservative.graphOn f S) (Conservative.graphOn f S') z

theorem partialStrat_start {n : ℕ} (𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : PartialStrat D 𝒜 f (n + 1) univ ∅ where
  isClosed := isClosed_univ
  definable := by rw [isDefinableEuclidean_iff]; exact (IsDefinable.univ D n).of_eq (by ext; simp)
  dim_lt := (dimE_le_ambient _).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  iUnion_eq := by simp
  disjoint := by simp
  definable_mem := by simp
  isSubmanifold := by simp
  isCrOn := by simp
  adapted := by simp
  frontier := by simp
  whitney := by simp
  whitneyGraph := by simp

/-- Pairs of strata satisfying all the requirements of a Whitney stratification (for `S ≠ S'`). -/
def GoodPair {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (S S' : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  S ≠ S' → Disjoint S S' ∧ ((closure S ∩ S').Nonempty → S' ⊆ closure S \ S) ∧
    (∀ y ∈ closure S ∩ S', WhitneyAt S S' y) ∧
    ∀ z ∈ closure (Conservative.graphOn f S) ∩ Conservative.graphOn f S',
      WhitneyAt (Conservative.graphOn f S) (Conservative.graphOn f S') z

theorem goodPair_of_closure_inter_eq_empty {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S S' : Set (EuclideanSpace ℝ (Fin n))} (hd : Disjoint S S') (hcl : closure S ∩ S' = ∅) :
    GoodPair f S S' := by
  intro _
  refine ⟨hd, fun h ↦ absurd hcl h.ne_empty, fun y hy ↦ absurd hcl (nonempty_iff_ne_empty.mp ⟨y, hy⟩),
    fun z hz ↦ ?_⟩
  obtain ⟨hz1, ⟨y, hy, rfl⟩⟩ := hz
  have := fst_mem_closure_of_mem_closure_graphOn hz1
  simp only at this
  exact absurd hcl (nonempty_iff_ne_empty.mp ⟨y, this, hy⟩)

theorem PartialStrat.goodPair {n k : ℕ} {𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n)))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {𝒮 : Finset (Set (EuclideanSpace ℝ (Fin n)))} (h : PartialStrat D 𝒜 f k F 𝒮) {S S'}
    (hS : S ∈ 𝒮) (hS' : S' ∈ 𝒮) : GoodPair f S S' := fun hne ↦
  ⟨h.disjoint S hS S' hS' hne, h.frontier S hS S' hS' hne, h.whitney S hS S' hS' hne,
    h.whitneyGraph S hS S' hS' hne⟩

variable {n : ℕ}

theorem goodPair_old_new {f : EuclideanSpace ℝ (Fin n) → ℝ} {S C F F' : Set (EuclideanSpace ℝ (Fin n))}
    (hSF : S ⊆ Fᶜ) (hCF : C ⊆ F) (hF' : IsClosed F') (had : C ⊆ closure S ∨ Disjoint C (closure S))
    (hbad : C ⊆ closure S → whitneyBad S C ⊆ F' ∧ graphWhitneyBad f S C ⊆ F') :
    GoodPair f S (C \ F') := by
  intro _
  have hdj : Disjoint S (C \ F') := disjoint_left.mpr fun y hyS hyN ↦ hSF hyS (hCF hyN.1)
  have hsub : (closure S ∩ (C \ F')).Nonempty → C ⊆ closure S := fun ⟨y, hy1, hy2⟩ ↦
    had.resolve_right fun hd ↦ disjoint_left.mp hd hy2.1 hy1
  have hO : IsOpen F'ᶜ := hF'.isOpen_compl
  refine ⟨hdj, fun hne y hy ↦ ⟨hsub hne hy.1, disjoint_left.mp hdj.symm hy⟩, fun y hy ↦ ?_,
    fun z hz ↦ ?_⟩
  · have hb := (hbad (hsub ⟨y, hy⟩)).1
    have hwa : WhitneyAt S C y := by
      by_contra hna; exact hy.2.2 (hb ⟨hy.2.1, hna⟩)
    refine hwa.congr_tangentSpace ?_
    rw [sdiff_eq]
    exact SVaiterLib.Conservative.tangentSpace_inter_nhds (hO.mem_nhds hy.2.2)
  · obtain ⟨hz1, ⟨y, hy, rfl⟩⟩ := hz
    have hycl : y ∈ closure S := by
      simpa using fst_mem_closure_of_mem_closure_graphOn hz1
    have hb := (hbad (hsub ⟨y, hycl, hy⟩)).2
    have hwa : WhitneyAt (Conservative.graphOn f S) (Conservative.graphOn f C)
        (WithLp.toLp 2 (y, f y)) := by
      by_contra hna; exact hy.2 (hb ⟨hy.1, hna⟩)
    refine hwa.congr_tangentSpace ?_
    rw [sdiff_eq, graphOn_inter_isOpen]
    exact SVaiterLib.Conservative.tangentSpace_inter_nhds
      ((isOpen_fst_preimage hO).mem_nhds (by simpa using hy.2))

theorem goodPair_new_old {f : EuclideanSpace ℝ (Fin n) → ℝ} {S C F F' : Set (EuclideanSpace ℝ (Fin n))}
    (hSF : S ⊆ Fᶜ) (hCF : closure C ⊆ F) : GoodPair f (C \ F') S := by
  refine goodPair_of_closure_inter_eq_empty (disjoint_left.mpr fun y hyN hyS ↦
    hSF hyS (hCF (subset_closure hyN.1))) ?_
  exact eq_empty_iff_forall_notMem.mpr fun y hy ↦
    hSF hy.2 (hCF (closure_mono sdiff_subset hy.1))

theorem goodPair_new_new {f : EuclideanSpace ℝ (Fin n) → ℝ} {C C' F' : Set (EuclideanSpace ℝ (Fin n))}
    (hCC' : Disjoint C C') (hfr : closure C \ C ⊆ F') : GoodPair f (C \ F') (C' \ F') := by
  refine goodPair_of_closure_inter_eq_empty ?_ ?_
  · exact disjoint_left.mpr fun y hyi hyj ↦ disjoint_left.mp hCC' hyi.1 hyj.1
  · refine eq_empty_iff_forall_notMem.mpr fun y ⟨hy1, hy2⟩ ↦ ?_
    have hyc : y ∈ closure C := closure_mono sdiff_subset hy1
    by_cases hyC : y ∈ C
    · exact disjoint_left.mp hCC' hyC hy2.1
    · exact hy2.2 (hfr ⟨hyc, hyC⟩)

/-- One step of the construction: from strata covering the complement of `F` (`dim F ≤ e`), build the
`e`-dimensional strata, leaving a closed definable set of dimension `< e`. -/
theorem partialStrat_step (hW : WhitneyBadSetLemma D) (hWg : WhitneyBadSetLemmaGraph D) {n e : ℕ}
    {𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n)))} (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinableEuclidean A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : D.IsDefinableEuclideanFun univ f) (hfc : Continuous f)
    {F : Set (EuclideanSpace ℝ (Fin n))} {𝒮 : Finset (Set (EuclideanSpace ℝ (Fin n)))}
    (h : PartialStrat D 𝒜 f (e + 1) F 𝒮) : ∃ F' 𝒮', PartialStrat D 𝒜 f e F' 𝒮' := by
  classical
  set 𝒜' := 𝒜 ∪ insert F (𝒮.image closure)
  have h𝒜' : ∀ A ∈ 𝒜', D.IsDefinableEuclidean A := by
    intro A hA
    simp only [𝒜', Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with hA | rfl | ⟨S, hS, rfl⟩
    · exact h𝒜 A hA
    · exact h.definable
    · exact (h.definable_mem S hS).closure
  obtain ⟨N, C, d, hC, hdisj, hcov, hadapt, hcr, hdim⟩ :=
    exists_cellDecomposition (D := D) 𝒜' h𝒜' (fun _ : Fin 1 ↦ f) (fun _ ↦ hf)
  have hadF : ∀ i, C i ⊆ F ∨ Disjoint (C i) F := fun i ↦ hadapt i F (by simp [𝒜'])
  have hadS : ∀ i, ∀ S ∈ 𝒮, C i ⊆ closure S ∨ Disjoint (C i) (closure S) := fun i S hS ↦
    hadapt i (closure S) (by simp only [𝒜', Finset.mem_union, Finset.mem_insert, Finset.mem_image]
                             exact Or.inr (Or.inr ⟨S, hS, rfl⟩))
  have hSF : ∀ S ∈ 𝒮, S ⊆ Fᶜ := fun S hS ↦ h.iUnion_eq ▸ subset_biUnion_of_mem (u := id) hS
  have hdle : ∀ i, C i ⊆ F → d i ≤ e := by
    intro i hi
    have h1 := ((hdim i).1.symm.trans_le (dimE_mono hi)).trans_lt h.dim_lt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h1)
  have hclF : ∀ i, C i ⊆ F → closure (C i) ⊆ F := fun i hi ↦ closure_minimal hi h.isClosed
  -- The pieces of the new remainder.
  set Ie := Finset.univ.filter (fun i ↦ C i ⊆ F ∧ d i = e)
  set Il := Finset.univ.filter (fun i ↦ C i ⊆ F ∧ d i < e)
  set P := (Ie ×ˢ 𝒮).filter (fun p ↦ C p.1 ⊆ closure p.2)
  have hP : ∀ p ∈ P, p.1 ∈ Ie ∧ p.2 ∈ 𝒮 ∧ C p.1 ⊆ closure p.2 := fun p hp ↦ by
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hIe : ∀ i ∈ Ie, C i ⊆ F ∧ d i = e := fun i hi ↦ by simpa [Ie] using hi
  have hPsub : ∀ p ∈ P, C p.1 ⊆ closure p.2 \ p.2 := fun p hp ↦ fun y hy ↦
    ⟨(hP p hp).2.2 hy, fun hy' ↦ hSF p.2 (hP p hp).2.1 hy' ((hIe p.1 (hP p hp).1).1 hy)⟩
  set G1 := ⋃ i ∈ Il, C i
  set G2 := ⋃ i ∈ Ie, (closure (C i) \ C i)
  set G3 := ⋃ p ∈ P, whitneyBad p.2 (C p.1)
  set G4 := ⋃ p ∈ P, graphWhitneyBad f p.2 (C p.1)
  have hW' := fun p (hp : p ∈ P) ↦ hW n p.2 (C p.1) (h.definable_mem _ (hP p hp).2.1) (hC p.1).2.1
    (h.isSubmanifold _ (hP p hp).2.1) (hC p.1).1 (hPsub p hp) (hC p.1).2.2
  have hWg' := fun p (hp : p ∈ P) ↦ hWg n f p.2 (C p.1) hf hfc (h.definable_mem _ (hP p hp).2.1)
    (hC p.1).2.1 (h.isSubmanifold _ (hP p hp).2.1) (hC p.1).1 (h.isCrOn _ (hP p hp).2.1) (hcr p.1 0)
    (hPsub p hp) (hC p.1).2.2
  have hdimC : ∀ i ∈ Ie, dimE (C i) = e := fun i hi ↦ by rw [(hdim i).1, (hIe i hi).2]
  have hG1 : D.IsDefinableEuclidean G1 := isDefinableEuclidean_biUnion Il fun i _ ↦ (hC i).2.1
  have hG2 : D.IsDefinableEuclidean G2 :=
    isDefinableEuclidean_biUnion Ie fun i _ ↦ (hC i).2.1.closure.sdiff (hC i).2.1
  have hG3 : D.IsDefinableEuclidean G3 := isDefinableEuclidean_biUnion P fun p hp ↦ (hW' p hp).1
  have hG4 : D.IsDefinableEuclidean G4 := isDefinableEuclidean_biUnion P fun p hp ↦ (hWg' p hp).1
  set G := G1 ∪ G2 ∪ G3 ∪ G4
  have hG : D.IsDefinableEuclidean G := ((hG1.union hG2).union hG3).union hG4
  have hGdim : dimE G < e := by
    refine dimE_union_lt ((hG1.union hG2).union hG3) hG4 (dimE_union_lt (hG1.union hG2) hG3
      (dimE_union_lt hG1 hG2 ?_ ?_) ?_) ?_
    · refine dimE_biUnion_lt Il (fun i _ ↦ (hC i).2.1) fun i hi ↦ ?_
      simp only [Il, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [(hdim i).1]
      exact_mod_cast hi.2
    · refine dimE_biUnion_lt Ie (fun i _ ↦ (hC i).2.1.closure.sdiff (hC i).2.1) fun i hi ↦ ?_
      rw [← hdimC i hi]
      exact dimE_closure_diff_lt (hC i).2.1 (hC i).2.2
    · refine dimE_biUnion_lt P (fun p hp ↦ (hW' p hp).1) fun p hp ↦ ?_
      rw [← hdimC p.1 (hP p hp).1]
      exact (hW' p hp).2
    · refine dimE_biUnion_lt P (fun p hp ↦ (hWg' p hp).1) fun p hp ↦ ?_
      rw [← hdimC p.1 (hP p hp).1]
      exact (hWg' p hp).2
  have hGF : G ⊆ F := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact iUnion₂_subset fun i hi ↦ by
        simp only [Il, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1
    · exact iUnion₂_subset fun i hi ↦ sdiff_subset.trans (hclF i (hIe i hi).1)
    · exact iUnion₂_subset fun p hp ↦ fun y hy ↦ (hIe p.1 (hP p hp).1).1 hy.1
    · exact iUnion₂_subset fun p hp ↦ fun y hy ↦ (hIe p.1 (hP p hp).1).1 hy.1
  set F' := closure G
  have hF'F : F' ⊆ F := closure_minimal hGF h.isClosed
  have hF'o : IsOpen F'ᶜ := isClosed_closure.isOpen_compl
  have hF'G : ∀ {y}, y ∈ G → y ∈ F' := fun hy ↦ subset_closure hy
  have hgood : ∀ S ∈ 𝒮 ∪ Ie.image (fun i ↦ C i \ F'), ∀ S' ∈ 𝒮 ∪ Ie.image (fun i ↦ C i \ F'),
      GoodPair f S S' := by
    intro S hS S' hS'
    simp only [Finset.mem_union, Finset.mem_image] at hS hS'
    rcases hS with hS | ⟨i, hi, rfl⟩ <;> rcases hS' with hS' | ⟨j, hj, rfl⟩
    · exact h.goodPair hS hS'
    · refine goodPair_old_new (hSF S hS) (hIe j hj).1 isClosed_closure (hadS j S hS) fun hc ↦
        ⟨fun y hy ↦ hF'G ?_, fun y hy ↦ hF'G ?_⟩
      · have hp : (j, S) ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hj, hS⟩, hc⟩
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨_, hp, hy⟩))
      · have hp : (j, S) ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hj, hS⟩, hc⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨_, hp, hy⟩)
    · exact goodPair_new_old (hSF S' hS') (hclF i (hIe i hi).1)
    · intro hne
      have hij : i ≠ j := fun h' ↦ hne (h' ▸ rfl)
      exact goodPair_new_new (hdisj hij) (fun y hy ↦ hF'G
        (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hy⟩))))) hne
  refine ⟨F', 𝒮 ∪ Ie.image (fun i ↦ C i \ F'), ⟨isClosed_closure, hG.closure,
    (dimE_closure hG).trans_lt hGdim, ?_,
    fun S hS S' hS' hne ↦ (hgood S hS S' hS' hne).1, ?_, ?_, ?_, ?_,
    fun S hS S' hS' hne ↦ (hgood S hS S' hS' hne).2.1,
    fun S hS S' hS' hne ↦ (hgood S hS S' hS' hne).2.2.1,
    fun S hS S' hS' hne ↦ (hgood S hS S' hS' hne).2.2.2⟩⟩
  · ext x
    simp only [mem_iUnion, mem_compl_iff, exists_prop, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨S, hS, hx⟩ hxF'
      rcases hS with hS | ⟨i, hi, rfl⟩
      · exact hSF S hS hx (hF'F hxF')
      · exact hx.2 hxF'
    · intro hxF'
      by_cases hxF : x ∈ F
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃ i, C i)
        have hiF : C i ⊆ F := (hadF i).resolve_right fun hd ↦ disjoint_left.mp hd hxi hxF
        rcases (hdle i hiF).lt_or_eq with hlt | heq
        · exact absurd (hF'G (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, by
            simp [Il, hiF, hlt], hxi⟩))))) hxF'
        · exact ⟨C i \ F', Or.inr ⟨i, by simp [Ie, hiF, heq], rfl⟩, hxi, hxF'⟩
      · have : x ∈ ⋃ S ∈ 𝒮, S := h.iUnion_eq ▸ hxF
        obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp this
        exact ⟨S, Or.inl hS, hxS⟩
  · intro S hS
    simp only [Finset.mem_union, Finset.mem_image] at hS
    rcases hS with hS | ⟨i, -, rfl⟩
    · exact h.definable_mem S hS
    · exact (hC i).2.1.sdiff hG.closure
  · intro S hS
    simp only [Finset.mem_union, Finset.mem_image] at hS
    rcases hS with hS | ⟨i, -, rfl⟩
    · exact h.isSubmanifold S hS
    · rw [sdiff_eq]; exact IsSubmanifold.inter_isOpen (hC i).1 isClosed_closure.isOpen_compl
  · intro S hS
    simp only [Finset.mem_union, Finset.mem_image] at hS
    rcases hS with hS | ⟨i, -, rfl⟩
    · exact h.isCrOn S hS
    · exact IsCrOn.mono (hcr i 0) sdiff_subset
  · intro S hS A hA
    simp only [Finset.mem_union, Finset.mem_image] at hS
    rcases hS with hS | ⟨i, -, rfl⟩
    · exact h.adapted S hS A hA
    · rcases hadapt i A (Finset.mem_union_left _ hA) with h' | h'
      · exact Or.inl (sdiff_subset.trans h')
      · exact Or.inr (h'.mono_left sdiff_subset)


theorem exists_partialStrat_zero (hW : WhitneyBadSetLemma D) (hWg : WhitneyBadSetLemmaGraph D)
    {𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n)))} (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinableEuclidean A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : D.IsDefinableEuclideanFun univ f) (hfc : Continuous f) :
    ∃ 𝒮, PartialStrat D 𝒜 f 0 ∅ 𝒮 := by
  have key : ∀ j, ∃ F 𝒮, PartialStrat D 𝒜 f (n + 1 - j) F 𝒮 := by
    intro j
    induction j with
    | zero => exact ⟨univ, ∅, partialStrat_start 𝒜 f⟩
    | succ j ih =>
      obtain ⟨F, 𝒮, h⟩ := ih
      rcases Nat.lt_or_ge j (n + 1) with hj | hj
      · have he : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
        rw [he] at h
        exact partialStrat_step hW hWg h𝒜 hf hfc h
      · have he : n + 1 - (j + 1) = n + 1 - j := by omega
        rw [he]
        exact ⟨F, 𝒮, h⟩
  obtain ⟨F, 𝒮, h⟩ := key (n + 1)
  rw [Nat.sub_self] at h
  have hF : F = ∅ := by
    have h0 := h.dim_lt
    rw [← dimE_eq_bot_iff]
    by_contra hne
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hk] at h0
    exact absurd (Nat.cast_lt.mp h0) (Nat.not_lt_zero k)
  exact ⟨𝒮, hF ▸ h⟩

/-- **Whitney stratification** (conditional on the bad-set lemma). For an o-minimal structure `D`
satisfying `WhitneyBadSetLemma D` and `WhitneyBadSetLemmaGraph D`, finitely many definable subsets `𝒜` of
`ℝ^n` and a continuous definable `f : ℝ^n → ℝ`, there is a finite `C¹` stratification `(M i)` of `ℝ^n`
(definable strata, frontier condition) compatible with `𝒜`, Whitney-(a) regular, such that `f` is `C¹` on
every stratum and the graph stratification `(graph f|M i)` is Whitney-(a) regular. -/
theorem exists_whitneyStratification_of_badSet (hW : WhitneyBadSetLemma D) (hWg : WhitneyBadSetLemmaGraph D)
    (𝒜 : Finset (Set (EuclideanSpace ℝ (Fin n)))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinableEuclidean A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : D.IsDefinableEuclideanFun univ f) (hfc : Continuous f) :
    ∃ (N : ℕ) (M : Fin N → Set (EuclideanSpace ℝ (Fin n))), IsStratification 1 M ∧ HasWhitneyA M ∧
      (∀ i, IsCrOn 1 f (M i)) ∧ HasWhitneyA (fun i ↦ Conservative.graphOn f (M i)) ∧
      (∀ i, D.IsDefinableEuclidean (M i)) ∧ ∀ i, ∀ A ∈ 𝒜, M i ⊆ A ∨ Disjoint (M i) A := by
  classical
  obtain ⟨𝒮, h⟩ := exists_partialStrat_zero hW hWg h𝒜 hf hfc
  let e := 𝒮.equivFin
  let M : Fin 𝒮.card → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ (e.symm i).1
  have hM : ∀ i, M i ∈ 𝒮 := fun i ↦ (e.symm i).2
  have hne : ∀ i j, i ≠ j → M i ≠ M j := fun i j hij h' ↦ hij (e.symm.injective (Subtype.ext h'))
  refine ⟨𝒮.card, M, ⟨fun i ↦ h.isSubmanifold _ (hM i), fun i j hij ↦ h.disjoint _ (hM i) _ (hM j)
    (hne i j hij), ?_, fun i j hij ↦ h.frontier _ (hM i) _ (hM j) (hne i j hij)⟩,
    fun i j hij ↦ h.whitney _ (hM i) _ (hM j) (hne i j hij), fun i ↦ h.isCrOn _ (hM i),
    fun i j hij ↦ h.whitneyGraph _ (hM i) _ (hM j) (hne i j hij), fun i ↦ h.definable_mem _ (hM i),
    fun i ↦ h.adapted _ (hM i)⟩
  refine eq_univ_of_forall fun x ↦ ?_
  have : x ∈ ⋃ S ∈ 𝒮, S := by rw [h.iUnion_eq, compl_empty]; trivial
  obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp this
  exact mem_iUnion.mpr ⟨e ⟨S, hS⟩, by simpa [M] using hxS⟩

end SVaiterLib.OMinimal
