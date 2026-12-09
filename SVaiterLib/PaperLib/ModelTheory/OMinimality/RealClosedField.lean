/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/RealClosedField.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/RealClosedField.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.OMinimality.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# Tarski–Seidenberg Strong O-Minimality of Real Closed Fields

Semialgebraic interval-complexity bounds, Tarski–Seidenberg o-minimality and strong o-minimality
of projection-closed real closed fields in both `Language.ring` and
`Language.ring.sum Language.order`, pure-ring elementary-equivalence transfers to compatibly
ordered rings without field or real-closedness assumptions on the target model, specializations to
`ℝ`, and failure of o-minimality for `(ℚ, +, -, ·, 0, 1, ≤)`.

## Main declarations

- `TauCeti.IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_fin_one`: unary semialgebraic sets
  over any ordered real closed field are finite unions of points and open intervals.
- `FirstOrder.Language.isOMinimal_orderedRing_of_isRealClosed`,
  `FirstOrder.Language.isOMinimal_ring_of_isRealClosed`,
  `FirstOrder.Language.isStronglyOMinimal_orderedRing_of_isRealClosed`,
  `FirstOrder.Language.hasUniformIntervalComplexityIn_ring_of_isRealClosed`,
  `FirstOrder.Language.hasUniformFiniteness_orderedRing_of_isRealClosed`,
  `FirstOrder.Language.hasUniformFiniteness_ring_of_isRealClosed`.
- `FirstOrder.Language.isOMinimal_of_elementarilyEquivalent_ring_of_le_iff_exists_sq`,
  `FirstOrder.Language.isOMinimal_elementarilyEquivalent_ring_of_isRealClosed`: pure-ring
  elementary-equivalence o-minimality transfers to arbitrary square-ordered models and to all
  compatibly strictly ordered rings `S ≅[Language.ring] R`.
- `FirstOrder.Language.isOMinimal_real_ring`,
  `FirstOrder.Language.hasUniformIntervalComplexityIn_real_ring`,
  `FirstOrder.Language.hasUniformFiniteness_real_ring`,
  `FirstOrder.Language.isOMinimal_of_elementarilyEquivalent_real_ring`,
  `FirstOrder.Language.isOMinimal_real_orderedRing`,
  `FirstOrder.Language.isStronglyOMinimal_real_orderedRing`,
  `FirstOrder.Language.not_isOMinimal_rat_orderedRing`.
-/

@[expose] public section

section RealClosedFields
open FirstOrder FirstOrder.Language Polynomial MvPolynomial Set TauCeti

section PointSectors
variable {M : Type*} [LinearOrder M]

private def pointSector {k : ℕ} (θ : Fin k → M) (j : Fin (k + 1)) : Set M :=
  Prod.mk () ⁻¹' sectorSet (fun i (_ : Unit) ↦ θ i) j

private lemma isOpenIntervalOrRay_pointSector {k : ℕ} {θ : Fin k → M} (hθ : Monotone θ)
    (j : Fin (k + 1)) : (pointSector θ j).IsOpenIntervalOrRay := by
  cases k with
  | zero =>
    rw [pointSector, sectorSet_fin_zero, preimage_univ]
    exact .univ
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      rw [pointSector, sectorSet_zero fun _ ↦ hθ]
      exact .Iio (θ 0)
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        rw [pointSector, Fin.succ_last, sectorSet_last fun _ ↦ hθ]
        exact .Ioi (θ (Fin.last k))
      | cast i =>
        rw [pointSector, sectorSet_castSucc_succ fun _ ↦ hθ]
        exact .Ioo (θ i.castSucc) (θ i.succ)

private lemma ordConnected_pointSector {k : ℕ} (θ : Fin k → M) (j : Fin (k + 1)) :
    (pointSector θ j).OrdConnected :=
  ordConnected_preimage_mk_sectorSet (fun i (_ : Unit) ↦ θ i) j ()

private lemma pointSector_ne_point {k : ℕ} (θ : Fin k → M) (j : Fin (k + 1)) {x : M}
    (hx : x ∈ pointSector θ j) (i : Fin k) : x ≠ θ i := fun h ↦
  disjoint_left.mp (disjoint_sectionSet_sectorSet (fun i (_ : Unit) ↦ θ i) i j)
    (mem_sectionSet.mpr h.symm) hx

private lemma mem_range_or_exists_pointSector {k : ℕ} {θ : Fin k → M} (hθ : Monotone θ) (x : M) :
    (∃ i : Fin k, x = θ i) ∨ ∃ j : Fin (k + 1), x ∈ pointSector θ j := by
  have hx : ((), x) ∈ (⋃ i, sectionSet (fun i (_ : Unit) ↦ θ i) i) ∪
      ⋃ j, sectorSet (fun i (_ : Unit) ↦ θ i) j := by
    rw [iUnion_sectionSet_union_iUnion_sectorSet fun _ ↦ hθ]
    exact mem_univ _
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inl ⟨i, (mem_sectionSet.mp hi).symm⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨j, hj⟩
end PointSectors

section FinOnePoly
private noncomputable def finOneToPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 1) R) :
    R[X] := MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) p

private lemma eval_finOneToPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 1) R) (x : R) :
    (finOneToPoly p).eval x = MvPolynomial.eval ![x] p := by
  have hhom : (Polynomial.evalRingHom x).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 ↦ (Polynomial.X : R[X]))) =
      MvPolynomial.eval ![x] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; rw [Subsingleton.elim i 0]; simp
  exact RingHom.congr_fun hhom p
end FinOnePoly

section UnivariatePolynomialSigns
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
private lemma sign_eval_const_on_ordConnected (p : R[X]) {I : Set R} (hI : I.OrdConnected)
    (hzero : ∀ x ∈ I, p.eval x ≠ 0) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) :=
  (le_total x y).elim (fun hxy ↦ p.sign_eval_const hxy fun z hz ↦ hzero z (hI.out hx hy hz))
    fun hyx ↦ (p.sign_eval_const hyx fun z hz ↦ hzero z (hI.out hy hx hz)).symm

private lemma hasIntervalComplexityLe_sign_family {m : ℕ} (q : Fin m → R[X])
    (Φ : (Fin m → SignType) → Prop) {D : ℕ} (hdeg : ∀ i : Fin m, (q i).natDegree ≤ D) :
    {y : R | Φ fun i ↦ SignType.sign ((q i).eval y)}.HasIntervalComplexityLe (m * D + 1) := by
  classical
  let F : Finset R := Finset.univ.biUnion fun i : Fin m ↦ (q i).roots.toFinset
  have hFcard : F.card ≤ m * D := Finset.card_biUnion_le.trans <| by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (q i)).trans (hdeg i))
  let θ : Fin F.card → R := fun r ↦ (F.orderEmbOfFin rfl) r
  have hθ : Monotone θ := (F.orderEmbOfFin rfl).strictMono.monotone
  have hθ_range : range θ = (F : Set R) := Finset.range_orderEmbOfFin F rfl
  let S : Set R := {y : R | Φ fun i ↦ SignType.sign ((q i).eval y)}
  refine ⟨(F : Set R) ∩ S, (fun j : Fin (F.card + 1) ↦ pointSector θ j) ''
    {j : Fin (F.card + 1) | (pointSector θ j ∩ S).Nonempty}, ?_, ?_,
    fun _ ⟨j, _, hJ⟩ ↦ hJ ▸ isOpenIntervalOrRay_pointSector hθ j, Subset.antisymm ?_ ?_⟩
  · exact (encard_le_encard inter_subset_left).trans
      (by rw [encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr (hFcard.trans (Nat.le_succ _)))
  · refine (encard_image_le _ _).trans ((encard_le_encard (subset_univ _)).trans ?_)
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact Nat.cast_le.mpr (Nat.succ_le_succ hFcard)
  · intro y hyS
    rcases mem_range_or_exists_pointSector hθ y with ⟨r, rfl⟩ | ⟨j, hyj⟩
    · exact Or.inl ⟨hθ_range ▸ mem_range_self r, hyS⟩
    · exact Or.inr ⟨pointSector θ j, ⟨j, ⟨y, hyj, hyS⟩, rfl⟩, hyj⟩
  · refine union_subset inter_subset_right ?_
    rintro y ⟨_, ⟨j, ⟨y₀, hy₀j, hy₀S⟩, rfl⟩, hyj⟩
    change Φ _
    suffices h_eq : (fun i : Fin m ↦ SignType.sign ((q i).eval y)) =
        fun i : Fin m ↦ SignType.sign ((q i).eval y₀) by rw [h_eq]; exact hy₀S
    ext i
    by_cases hqi : q i = 0
    · simp [hqi]
    · refine sign_eval_const_on_ordConnected (q i) (ordConnected_pointSector θ j)
        (fun z hz heval ↦ ?_) hyj hy₀j
      have hzF : z ∈ range θ := hθ_range.symm ▸ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqi).mpr heval)⟩)
      rcases hzF with ⟨r, rfl⟩
      exact pointSector_ne_point θ j hz r rfl

/-- Every unary semialgebraic set over an ordered real closed field is a finite union of points and
open intervals. -/
theorem TauCeti.IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_fin_one
    {s : Set (Fin 1 → R)} (hs : TauCeti.IsSemialgebraic s) :
    {x : R | ![x] ∈ s}.IsFiniteUnionOfPointsAndIntervals := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  let q : Fin m → R[X] := fun i ↦ finOneToPoly (p i)
  let D : ℕ := Finset.univ.sup fun i : Fin m ↦ (q i).natDegree
  have hdeg : ∀ i : Fin m, (q i).natDegree ≤ D := fun i ↦
    Finset.le_sup (f := fun j : Fin m ↦ (q j).natDegree) (Finset.mem_univ i)
  have h_eq :
      {x : R | ![x] ∈ {v : Fin 1 → R | Φ fun i ↦ SignType.sign (MvPolynomial.eval v (p i))}} =
        {x : R | Φ fun i ↦ SignType.sign ((q i).eval x)} := by
    ext x
    have hev : ∀ i : Fin m, MvPolynomial.eval ![x] (p i) = (q i).eval x :=
      fun i ↦ (eval_finOneToPoly (p i) x).symm
    simp only [mem_ofPred_eq, hev]
  rw [h_eq]
  exact (hasIntervalComplexityLe_sign_family q Φ hdeg).isFiniteUnionOfPointsAndIntervals
end UnivariatePolynomialSigns

namespace FirstOrder.Language
section SemialgebraicProjections
private noncomputable def specializeLastPoly {R γ : Type*} [CommRing R]
    (p : MvPolynomial (γ ⊕ Fin 1) ℤ) (a : γ → R) : R[X] :=
  MvPolynomial.aeval (R := ℤ) (S₁ := R[X])
    (Sum.elim (fun g ↦ Polynomial.C (a g)) (fun _ ↦ Polynomial.X)) p

private lemma eval_specializeLastPoly {R γ : Type*} [CommRing R]
    (p : MvPolynomial (γ ⊕ Fin 1) ℤ) (a : γ → R) (y : R) :
    (specializeLastPoly p a).eval y = MvPolynomial.aeval (Sum.elim a ![y]) p := by
  have hhom : (Polynomial.evalRingHom y).comp
      (MvPolynomial.aeval (R := ℤ) (S₁ := R[X])
        (Sum.elim (fun g ↦ Polynomial.C (a g)) (fun _ ↦ Polynomial.X))).toRingHom =
      (MvPolynomial.aeval (R := ℤ) (S₁ := R) (Sum.elim a ![y])).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · rintro (g | i); · simp
      rw [Subsingleton.elim i 0]; simp
  exact RingHom.congr_fun hhom p

private lemma natDegree_specializeLastPoly_le {R γ : Type*} [CommRing R]
    (p : MvPolynomial (γ ⊕ Fin 1) ℤ) (a : γ → R) :
    (specializeLastPoly p a).natDegree ≤ p.totalDegree := by
  rw [specializeLastPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦
    Polynomial.natDegree_mul_le.trans ?_)
  have h0 : (algebraMap ℤ R[X] (p.coeff d)).natDegree = 0 := by
    rw [eq_intCast]; exact Polynomial.natDegree_intCast _
  rw [h0, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun v _ ↦ ?_).trans (MvPolynomial.le_totalDegree hd))
  rcases v with g | _
  · rw [Sum.elim_inl, ← Polynomial.C_pow, Polynomial.natDegree_C]; exact Nat.zero_le _
  · exact Polynomial.natDegree_X_pow_le _

private def sumOrderToRingTerm {γ : Type*} :
    (Language.ring.sum Language.order).Term γ → Language.ring.Term γ
  | .var x => .var x
  | .func (.inl f) ts => .func f fun i ↦ sumOrderToRingTerm (ts i)
  | .func (.inr f) _ => Empty.elim f

private def expandRingRel {α : Type*} {k : ℕ} :
    ∀ {l : ℕ}, (Language.ring.sum Language.order).Relations l →
      (Fin l → (Language.ring.sum Language.order).Term (α ⊕ Fin k)) →
      Language.ring.BoundedFormula α k
  | _, .inl r, _ => Empty.elim r
  | _, .inr .le, ts =>
      BoundedFormula.ex <| BoundedFormula.equal
        (Ring.addFunc.apply₂ ((sumOrderToRingTerm (ts 1)).relabel (Sum.map id Fin.castSucc))
          (Ring.negFunc.apply₁ ((sumOrderToRingTerm (ts 0)).relabel (Sum.map id Fin.castSucc))))
        (Ring.mulFunc.apply₂ (Term.var (Sum.inr (Fin.last _))) (Term.var (Sum.inr (Fin.last _))))

private def expandRingBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, (Language.ring.sum Language.order).BoundedFormula α n →
      Language.ring.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => BoundedFormula.equal (sumOrderToRingTerm t₁) (sumOrderToRingTerm t₂)
  | _, .rel r ts => expandRingRel r ts
  | _, .imp φ₁ φ₂ => (expandRingBoundedFormula φ₁).imp (expandRingBoundedFormula φ₂)
  | _, .all φ => (expandRingBoundedFormula φ).all

private lemma realize_sumOrderToRingTerm {S γ : Type*} [Language.ring.Structure S]
    [(Language.ring.sum Language.order).Structure S]
    [hExp : (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).IsExpansionOn S]
    (t : (Language.ring.sum Language.order).Term γ) (v : γ → S) :
    (sumOrderToRingTerm t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [sumOrderToRingTerm, Term.realize, ih]
      exact (LHom.IsExpansionOn.map_onFunction
        (ϕ := (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order))
        f fun i ↦ (ts i).realize v).symm
    · exact Empty.elim f

section RingFormulaEquiv
variable {S : Type*} [Language.ring.Structure S] [(Language.ring.sum Language.order).Structure S]
  [LinearOrder S]
  [(Language.ring.sum Language.order).OrderedStructure S]
  [(LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).IsExpansionOn S]
private lemma realize_expandRingRel
    (hle : ∀ u v : S, u ≤ v ↔ ∃ z : S,
      Structure.funMap Ring.addFunc ![v, Structure.funMap Ring.negFunc ![u] ] =
        Structure.funMap Ring.mulFunc ![z, z])
    {α : Type*} {k l : ℕ} (r : (Language.ring.sum Language.order).Relations l)
    (ts : Fin l → (Language.ring.sum Language.order).Term (α ⊕ Fin k))
    (v : α → S) (xs : Fin k → S) :
    (expandRingRel r ts).Realize v xs ↔ (BoundedFormula.rel r ts).Realize v xs := by
  rcases r with r | r
  · exact Empty.elim r
  · cases r
    change (BoundedFormula.ex (BoundedFormula.equal _ _)).Realize v xs ↔
      Structure.RelMap (L := Language.ring.sum Language.order)
        (leSymb : (Language.ring.sum Language.order).Relations 2)
        (fun i ↦ (ts i).realize (Sum.elim v xs))
    rw [BoundedFormula.realize_ex, relMap_leSymb (L := Language.ring.sum Language.order), hle]
    refine exists_congr fun z ↦ ?_
    have hsub : Sum.elim v (Fin.snoc xs z) ∘ Sum.map id Fin.castSucc = Sum.elim v xs := by
      ext (a | i) <;> simp
    have hadd_eq :
        (fun i : Fin 2 ↦ Term.realize (Sum.elim v (Fin.snoc xs z))
          (![Term.relabel (Sum.map id Fin.castSucc) (sumOrderToRingTerm (ts 1)),
             Functions.apply₁ Ring.negFunc
               (Term.relabel (Sum.map id Fin.castSucc) (sumOrderToRingTerm (ts 0)))] i)) =
        ![(ts 1).realize (Sum.elim v xs),
          Structure.funMap Ring.negFunc ![(ts 0).realize (Sum.elim v xs)] ] := by
      ext i; fin_cases i
      · simp [Term.realize_relabel, hsub, realize_sumOrderToRingTerm]
      · change Structure.funMap (L := Language.ring) Ring.negFunc
            (fun j : Fin 1 ↦ Term.realize (Sum.elim v (Fin.snoc xs z))
              (![Term.relabel (Sum.map id Fin.castSucc) (sumOrderToRingTerm (ts 0))] j)) =
          Structure.funMap (L := Language.ring) Ring.negFunc ![(ts 0).realize (Sum.elim v xs)]
        exact congr_arg (Structure.funMap (L := Language.ring) Ring.negFunc)
          (funext fun j ↦ by
            fin_cases j
            simp [Term.realize_relabel, hsub, realize_sumOrderToRingTerm])
    have hmul_eq :
        (fun i : Fin 2 ↦ Term.realize (L := Language.ring) (Sum.elim v (Fin.snoc xs z))
          ((![Term.var (Sum.inr (Fin.last k)),
              Term.var (Sum.inr (Fin.last k))] : Fin 2 → Language.ring.Term _) i)) =
        ![z, z] := by
      ext i; fin_cases i <;> simp
    simp only [BoundedFormula.Realize, Functions.apply₂, Term.realize_func]
    exact Eq.to_iff (congr_arg₂ Eq
      (congr_arg (Structure.funMap Ring.addFunc) hadd_eq)
      (congr_arg (Structure.funMap Ring.mulFunc) hmul_eq))

private lemma realize_expandRingBoundedFormula
    (hle : ∀ u v : S, u ≤ v ↔ ∃ z : S,
      Structure.funMap Ring.addFunc ![v, Structure.funMap Ring.negFunc ![u] ] =
        Structure.funMap Ring.mulFunc ![z, z])
    {α : Type*} {n : ℕ}
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) (v : α → S) (xs : Fin n → S) :
    (expandRingBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [expandRingBoundedFormula, BoundedFormula.Realize, realize_sumOrderToRingTerm]
  | rel r ts => exact realize_expandRingRel hle r ts v xs
  | imp φ₁ φ₂ ih₁ ih₂ => simp [expandRingBoundedFormula, ih₁, ih₂]
  | all φ ih => simp [expandRingBoundedFormula, ih]
end RingFormulaEquiv

private def sqOrNegSqSentence : Language.ring.Sentence :=
  BoundedFormula.all <|
    (BoundedFormula.ex <| BoundedFormula.equal
      (Term.var (Sum.inr 0))
      (Ring.mulFunc.apply₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 1)))) ⊔
    (BoundedFormula.ex <| BoundedFormula.equal
      (Ring.negFunc.apply₁ (Term.var (Sum.inr 0)))
      (Ring.mulFunc.apply₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 1))))

private lemma realize_sqOrNegSqSentence_iff {S : Type*} [Ring S] [Ring.CompatibleRing S] :
    S ⊨ sqOrNegSqSentence ↔ ∀ w : S, (∃ z : S, w = z * z) ∨ (∃ z : S, -w = z * z) := by
  simp only [Sentence.Realize, Formula.Realize, sqOrNegSqSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex]
  refine forall_congr' fun w ↦ or_congr (exists_congr fun z ↦ ?_) (exists_congr fun z ↦ ?_) <;>
    simp [BoundedFormula.Realize, Fin.snoc]

private lemma le_iff_exists_sq_of_elementarilyEquivalent_isRealClosed {R S : Type*}
    [Field R] [Ring.CompatibleRing R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Ring S] [Ring.CompatibleRing S] [LinearOrder S] [IsStrictOrderedRing S]
    (hee : R ≅[Language.ring] S) (u v : S) :
    u ≤ v ↔ ∃ z : S,
      Structure.funMap Ring.addFunc ![v, Structure.funMap Ring.negFunc ![u] ] =
        Structure.funMap Ring.mulFunc ![z, z] := by
  have hR_sent : R ⊨ sqOrNegSqSentence := realize_sqOrNegSqSentence_iff.mpr fun w ↦ by
    rcases le_total 0 w with hw | hw
    · obtain ⟨z, hz⟩ := IsRealClosed.nonneg_iff_isSquare.mp hw
      exact Or.inl ⟨z, hz⟩
    · obtain ⟨z, hz⟩ := IsRealClosed.nonneg_iff_isSquare.mp (neg_nonneg.mpr hw)
      exact Or.inr ⟨z, hz⟩
  have hS_sq : ∀ w : S, (∃ z : S, w = z * z) ∨ (∃ z : S, -w = z * z) :=
    realize_sqOrNegSqSentence_iff.mp ((hee.realize_sentence sqOrNegSqSentence).mp hR_sent)
  simp only [Ring.CompatibleRing.funMap_add, Ring.CompatibleRing.funMap_neg,
    Ring.CompatibleRing.funMap_mul, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_eq_add_neg]
  refine ⟨fun huv ↦ ?_, fun ⟨z, hz⟩ ↦ sub_nonneg.mp (hz ▸ mul_self_nonneg z)⟩
  rcases hS_sq (v - u) with ⟨z, hz⟩ | ⟨z, hnz⟩
  · exact ⟨z, hz⟩
  · have hnonpos : v - u ≤ 0 := neg_nonneg.mp (hnz ▸ mul_self_nonneg z)
    have hzero : v - u = 0 := le_antisymm hnonpos (sub_nonneg.mpr huv)
    exact ⟨0, by simp [hzero]⟩

/-- Every ordered real closed field with semialgebraic projections is o-minimal in ordered rings. -/
theorem isOMinimal_orderedRing_of_isRealClosed (R : Type*) [Field R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [(Language.ring.sum Language.order).OrderedStructure R] [HasSemialgebraicProjections R] :
    (Language.ring.sum Language.order).IsOMinimal R where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ _ hs := by
    simpa using (Set.Definable.isSemialgebraic hs).isFiniteUnionOfPointsAndIntervals_fin_one

/-- Every ordered real closed field with semialgebraic projections is o-minimal in `Language.ring`.
-/
theorem isOMinimal_ring_of_isRealClosed (R : Type*) [Field R] [Ring.CompatibleRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [HasSemialgebraicProjections R] :
    Language.ring.IsOMinimal R where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ _ hs := by
    simpa using (Set.Definable.isSemialgebraic_of_ring hs).isFiniteUnionOfPointsAndIntervals_fin_one

/-- Every ordered real closed field with semialgebraic projections is strongly o-minimal in
`Language.ring.sum Language.order`. -/
theorem isStronglyOMinimal_orderedRing_of_isRealClosed (R : Type*) [Field R]
    [Ring.CompatibleRing R] [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [(Language.ring.sum Language.order).OrderedStructure R]
    [HasSemialgebraicProjections R] :
    (Language.ring.sum Language.order).IsStronglyOMinimal R := by
  classical
  rw [isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn]
  intro n φ
  let φ' : (Language.ring.sum Language.order).Formula (R ⊕ (Fin n ⊕ Fin 1)) := φ.relabel Sum.inr
  obtain ⟨ψ, hψ, hiff⟩ := TauCeti.exists_isQF_realize_iff (R := R) φ'
  obtain ⟨m, q, Φ, hq⟩ := hψ.exists_realize_iff_sign
  let e : (R ⊕ (Fin n ⊕ Fin 1)) ⊕ Fin 0 → (R ⊕ Fin n) ⊕ Fin 1 :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id)) finZeroElim
  let p : Fin m → MvPolynomial ((R ⊕ Fin n) ⊕ Fin 1) ℤ := fun i ↦ MvPolynomial.rename e (q i)
  let D : ℕ := Finset.univ.sup fun i : Fin m ↦ (p i).totalDegree
  refine ⟨m * D + 1, fun a ↦ ?_⟩
  let pa : Fin m → R[X] := fun i ↦ specializeLastPoly (p i) (Sum.elim id a)
  have hdeg : ∀ i : Fin m, (pa i).natDegree ≤ D := fun i ↦
    (natDegree_specializeLastPoly_le (p i) (Sum.elim id a)).trans
      (Finset.le_sup (f := fun j : Fin m ↦ (p j).totalDegree) (Finset.mem_univ i))
  have hset : {y : R | φ.Realize (Sum.elim a ![y])} =
      {y : R | Φ fun i ↦ SignType.sign ((pa i).eval y)} := by
    ext y
    have hrel : φ'.Realize (Sum.elim id (Sum.elim a ![y])) ↔ φ.Realize (Sum.elim a ![y]) := by
      simp [φ', Formula.realize_relabel]
    rw [mem_ofPred_eq, ← hrel, hiff (Sum.elim a ![y]), Formula.Realize,
      hq R (Sum.elim id (Sum.elim a ![y])) default, mem_ofPred_eq]
    refine Eq.to_iff (congr_arg Φ (funext fun i ↦ congr_arg SignType.sign ?_))
    rw [eval_specializeLastPoly]; simp only [p, MvPolynomial.aeval_rename]
    refine congr_arg (fun f ↦ MvPolynomial.aeval f (q i)) (funext fun x ↦ ?_)
    rcases x with (r | (b | z)) | z0
    exacts [rfl, rfl, rfl, Fin.elim0 z0]
  rw [hset]
  exact hasIntervalComplexityLe_sign_family pa Φ hdeg

/-- Every partitioned `Language.ring`-formula has uniformly bounded interval complexity in any
ordered real closed field `R` admitting semialgebraic projections. -/
theorem hasUniformIntervalComplexityIn_ring_of_isRealClosed (R : Type*) [Field R]
    [Ring.CompatibleRing R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [HasSemialgebraicProjections R] (n : ℕ) (φ : Language.ring.Formula (Fin n ⊕ Fin 1)) :
    φ.HasUniformIntervalComplexityIn R := by
  let := orderStructure R
  have hstrong := isStronglyOMinimal_orderedRing_of_isRealClosed R
  let ι : Language.ring →ᴸ Language.ring.sum Language.order := LHom.sumInl
  have : ι.IsExpansionOn R := LHom.sumInl_isExpansionOn R
  obtain ⟨k, hk⟩ :=
    (isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn.mp hstrong) n (ι.onFormula φ)
  exact ⟨k, fun a ↦ by simpa [LHom.realize_onFormula] using hk a⟩

/-- Ordered real closed fields with semialgebraic projections satisfy uniform finiteness in
`Language.ring.sum Language.order`. -/
theorem hasUniformFiniteness_orderedRing_of_isRealClosed (R : Type*) [Field R]
    [Ring.CompatibleRing R] [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [(Language.ring.sum Language.order).OrderedStructure R]
    [HasSemialgebraicProjections R] : (Language.ring.sum Language.order).HasUniformFiniteness R :=
  (isStronglyOMinimal_orderedRing_of_isRealClosed R).hasUniformFiniteness

/-- Ordered real closed fields with semialgebraic projections satisfy uniform finiteness in
`Language.ring`. -/
theorem hasUniformFiniteness_ring_of_isRealClosed (R : Type*) [Field R] [Ring.CompatibleRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [HasSemialgebraicProjections R] :
    Language.ring.HasUniformFiniteness R := by
  let := orderStructure R
  have hunif := hasUniformFiniteness_orderedRing_of_isRealClosed R
  refine ⟨fun n φ ↦ ?_⟩
  let ι : Language.ring →ᴸ Language.ring.sum Language.order := LHom.sumInl
  have : ι.IsExpansionOn R := LHom.sumInl_isExpansionOn R
  obtain ⟨k, hk⟩ := hunif.hasUniformFiniteFibersIn n (ι.onFormula φ)
  exact ⟨k, fun a hfin ↦ by
    simpa [LHom.realize_onFormula] using hk a (by simpa [LHom.realize_onFormula] using hfin)⟩

/-- Any linearly ordered `Language.ring`-structure `S ≅[Language.ring] R` over a projection-closed
real closed field `R` whose linear order satisfies `u ≤ v ↔ ∃ z, v + (-u) = z * z` is o-minimal in
`Language.ring`. -/
theorem isOMinimal_of_elementarilyEquivalent_ring_of_le_iff_exists_sq {R S : Type*}
    [Field R] [Ring.CompatibleRing R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [HasSemialgebraicProjections R]
    [Language.ring.Structure S] [LinearOrder S]
    (hee : R ≅[Language.ring] S)
    (hle : ∀ u v : S, u ≤ v ↔ ∃ z : S,
      Structure.funMap Ring.addFunc ![v, Structure.funMap Ring.negFunc ![u] ] =
        Structure.funMap Ring.mulFunc ![z, z]) :
    Language.ring.IsOMinimal S := by
  let := orderStructure R
  let := orderStructure S
  have hle_R : ∀ u v : R, u ≤ v ↔ ∃ z : R,
      Structure.funMap Ring.addFunc ![v, Structure.funMap Ring.negFunc ![u] ] =
        Structure.funMap Ring.mulFunc ![z, z] := fun u v ↦ by
    simp only [Ring.CompatibleRing.funMap_add, Ring.CompatibleRing.funMap_neg,
      Ring.CompatibleRing.funMap_mul, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_eq_add_neg]
    rw [← sub_nonneg (a := v) (b := u), IsRealClosed.nonneg_iff_isSquare, IsSquare]
  have : (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).IsExpansionOn R :=
    LHom.sumInl_isExpansionOn R
  have : (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).IsExpansionOn S :=
    LHom.sumInl_isExpansionOn S
  have hee_ord : R ≅[Language.ring.sum Language.order] S :=
    elementarilyEquivalent_iff.mpr fun σ ↦ by
      have hR : R ⊨ expandRingBoundedFormula σ ↔ R ⊨ σ := by
        simpa only [Sentence.Realize, Formula.Realize] using
          realize_expandRingBoundedFormula (S := R) hle_R σ default default
      have hS : S ⊨ expandRingBoundedFormula σ ↔ S ⊨ σ := by
        simpa only [Sentence.Realize, Formula.Realize] using
          realize_expandRingBoundedFormula (S := S) hle σ default default
      exact hR.symm.trans ((hee.realize_sentence (expandRingBoundedFormula σ)).trans hS)
  have : (Language.ring.sum Language.order).IsOMinimal S :=
    (isStronglyOMinimal_orderedRing_of_isRealClosed R).isOMinimal_of_elementarilyEquivalent hee_ord
  let ι : Language.ring →ᴸ Language.ring.sum Language.order := LHom.sumInl
  exact ι.isOMinimal_of_isExpansionOn

/-- Every compatibly strictly ordered ring `S ≅[Language.ring] R` elementarily equivalent in the
pure language of rings to a projection-closed real closed field `R` is o-minimal in `Language.ring`
(without assuming `S` is a field or real closed). -/
theorem isOMinimal_elementarilyEquivalent_ring_of_isRealClosed {R S : Type*}
    [Field R] [Ring.CompatibleRing R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [HasSemialgebraicProjections R]
    [Ring S] [Ring.CompatibleRing S] [LinearOrder S] [IsStrictOrderedRing S]
    (hee : R ≅[Language.ring] S) : Language.ring.IsOMinimal S :=
  isOMinimal_of_elementarilyEquivalent_ring_of_le_iff_exists_sq hee
    (le_iff_exists_sq_of_elementarilyEquivalent_isRealClosed hee)

/-- The field of real numbers `ℝ` is o-minimal in the pure language of rings `Language.ring`. -/
theorem isOMinimal_real_ring :
    @IsOMinimal Language.ring ℝ _ (Ring.compatibleRingOfRing ℝ).toStructure := by
  let := Ring.compatibleRingOfRing ℝ; exact isOMinimal_ring_of_isRealClosed ℝ

/-- Every partitioned `Language.ring`-formula has uniformly bounded interval complexity in `ℝ`. -/
theorem hasUniformIntervalComplexityIn_real_ring (n : ℕ)
    (φ : Language.ring.Formula (Fin n ⊕ Fin 1)) :
    @Formula.HasUniformIntervalComplexityIn Language.ring _ φ ℝ _
      (Ring.compatibleRingOfRing ℝ).toStructure := by
  let := Ring.compatibleRingOfRing ℝ
  exact hasUniformIntervalComplexityIn_ring_of_isRealClosed ℝ n φ

/-- `ℝ` satisfies uniform finiteness in the pure language of rings `Language.ring`. -/
theorem hasUniformFiniteness_real_ring :
    @HasUniformFiniteness Language.ring ℝ (Ring.compatibleRingOfRing ℝ).toStructure := by
  let := Ring.compatibleRingOfRing ℝ; exact hasUniformFiniteness_ring_of_isRealClosed ℝ

/-- Every compatibly strictly ordered ring elementarily equivalent to `ℝ` in `Language.ring` is
o-minimal in `Language.ring`. -/
theorem isOMinimal_of_elementarilyEquivalent_real_ring {S : Type*}
    [Ring S] [Ring.CompatibleRing S] [LinearOrder S] [IsStrictOrderedRing S] :
    let _ := Ring.compatibleRingOfRing ℝ
    ℝ ≅[Language.ring] S → Language.ring.IsOMinimal S := by
  let := Ring.compatibleRingOfRing ℝ
  exact isOMinimal_elementarilyEquivalent_ring_of_isRealClosed

/-- The ordered field of real numbers `ℝ` is o-minimal in `Language.ring.sum Language.order`. -/
theorem isOMinimal_real_orderedRing : @IsOMinimal (Language.ring.sum Language.order) ℝ _
      (@Language.sumStructure _ _ ℝ (Ring.compatibleRingOfRing ℝ).toStructure
        (orderStructure ℝ)) := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  exact isOMinimal_orderedRing_of_isRealClosed ℝ

/-- `ℝ` is strongly o-minimal in `Language.ring.sum Language.order`. -/
theorem isStronglyOMinimal_real_orderedRing :
    @IsStronglyOMinimal (Language.ring.sum Language.order) _ ℝ _
      (@Language.sumStructure _ _ ℝ (Ring.compatibleRingOfRing ℝ).toStructure (orderStructure ℝ))
      (@orderedStructure_sum Language.ring ℝ (Ring.compatibleRingOfRing ℝ).toStructure _
        (orderStructure ℝ) (orderedStructure_orderStructure ℝ)) := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  exact isStronglyOMinimal_orderedRing_of_isRealClosed ℝ

private lemma rat_sq_ne_two (c : ℚ) : c ^ 2 ≠ 2 := fun hc ↦ by
  have hden : (c.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr c.den_nz)
  have hq : (c.num : ℚ) ^ 2 / (c.den : ℚ) ^ 2 = 2 := by rw [← div_pow, Rat.num_div_den, hc]
  have hz : c.num ^ 2 = 2 * (c.den : ℤ) ^ 2 := by exact_mod_cast (div_eq_iff hden).mp hq
  have hn : c.num.natAbs ^ 2 = 2 * c.den ^ 2 := by
    have habs : (c.num.natAbs : ℤ) ^ 2 = c.num ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    exact_mod_cast habs.trans hz
  rcases Nat.prime_two.dvd_of_dvd_pow ⟨c.den ^ 2, hn⟩ with ⟨k, hk⟩
  have h4 : 2 * c.den ^ 2 = 2 * (2 * k ^ 2) := by rw [← hn, hk]; ring
  have hbk : c.den ^ 2 = 2 * k ^ 2 := (Nat.mul_right_inj (by decide : 2 ≠ 0)).mp h4
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ⟨k, hk⟩
    (Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hbk⟩) c.reduced

private lemma not_exists_isLUB_sq_lt_two_rat : ¬ ∃ c : ℚ, IsLUB {q : ℚ | q ^ 2 < 2} c := by
  rintro ⟨c, hc⟩
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (hc.1 (show (1 : ℚ) ^ 2 < 2 by norm_num))
  let c' : ℚ := (3 * c + 4) / (2 * c + 3)
  have hden : 0 < 2 * c + 3 := by linarith
  rcases lt_trichotomy (c ^ 2) 2 with hlt | heq | hgt
  · have hgt_c : c < c' := by dsimp [c']; rw [lt_div_iff₀ hden]; nlinarith
    have hsq_c' : c' ^ 2 < 2 := by dsimp [c']; rw [div_pow, div_lt_iff₀ (pow_pos hden 2)]; nlinarith
    exact not_lt_of_ge (hc.1 hsq_c') hgt_c
  · exact rat_sq_ne_two c heq
  · have hlt_c : c' < c := by dsimp [c']; rw [div_lt_iff₀ hden]; nlinarith
    have hc'_pos : 0 < c' := div_pos (by linarith) hden
    have hsq_c' : 2 < c' ^ 2 := by dsimp [c']; rw [div_pow, lt_div_iff₀ (pow_pos hden 2)]; nlinarith
    exact not_lt_of_ge (hc.2 fun q hq ↦ by by_contra! hcq; have : q ^ 2 < 2 := hq; nlinarith) hlt_c

/-- `(ℚ, +, -, ·, 0, 1, ≤)` is not o-minimal, as `{q : ℚ | q ^ 2 < 2}` has no supremum in `ℚ`. -/
theorem not_isOMinimal_rat_orderedRing : ¬ @IsOMinimal (Language.ring.sum Language.order) ℚ _
      (@Language.sumStructure _ _ ℚ (Ring.compatibleRingOfRing ℚ).toStructure
        (orderStructure ℚ)) := by
  let := Ring.compatibleRingOfRing ℚ; let := orderStructure ℚ
  intro hOMin
  have : (Language.ring.sum Language.order).IsOMinimal ℚ := hOMin
  have hsemi : TauCeti.IsSemialgebraic {v : Fin 1 → ℚ | (v 0) ^ 2 < 2} := by
    convert TauCeti.isSemialgebraic_eval_lt (R := ℚ)
      (MvPolynomial.X (0 : Fin 1) ^ 2) (MvPolynomial.C 2) using 1
    ext v; simp
  exact not_exists_isLUB_sq_lt_two_rat (exists_isLUB_of_definable₁ hsemi.definable ⟨0, by norm_num⟩
    ⟨2, fun q hq ↦ by have : q ^ 2 < 2 := hq; nlinarith⟩)
end SemialgebraicProjections
end FirstOrder.Language
end RealClosedFields
