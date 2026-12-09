/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/LocalMonotonicity.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/LocalMonotonicity.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.DefinableMap

import Mathlib.Order.Interval.Set.Infinite

/-!
# Local Monotonicity Germs and Subinterval Monotonicity in O-Minimal Structures

This module proves the local and subinterval monotonicity foundations of one-dimensional o-minimal
structures (`lem:aom-subinterval-monotonicity`(b)–(c)):

- Unary definability of local constancy, local strict-monotonicity, and local order-continuity
  loci on open intervals `(a, b)`.
- Local-to-global strict monotonicity bootstrap (`FirstOrder.Language.strictMonoOn_Ioo_of_local_lt`,
  `FirstOrder.Language.strictAntiOn_Ioo_of_local_gt`) via definable Dedekind completeness.
- Constant-or-injective subinterval reduction
  (`FirstOrder.Language.exists_const_or_injOn_Ioo_of_isDefinable₁On`).
- Elimination of ubiquitous local extrema and existence of strictly monotone or strictly antitone
  open subintervals (`FirstOrder.Language.exists_Ioo_subset_strictMonoOn_or_strictAntiOn`,
  `FirstOrder.Language.exists_Ioo_subset_hasStrictMonotonicityRegimeOn`).

## Main declarations

- `FirstOrder.Language.definable₁_setOf_local_const`,
  `FirstOrder.Language.definable₁_setOf_local_strictMono`,
  `FirstOrder.Language.definable₁_setOf_local_strictAnti`,
  `FirstOrder.Language.definable₁_setOf_local_lowerCont`,
  `FirstOrder.Language.definable₁_setOf_local_upperCont`.
- `FirstOrder.Language.strictMonoOn_Ioo_of_local_lt`,
  `FirstOrder.Language.strictAntiOn_Ioo_of_local_gt`.
- `FirstOrder.Language.exists_const_or_injOn_Ioo_of_isDefinable₁On`,
  `FirstOrder.Language.exists_Ioo_subset_strictMonoOn_or_strictAntiOn`,
  `FirstOrder.Language.exists_Ioo_subset_hasStrictMonotonicityRegimeOn`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section DefinableFunDSL

variable (L : Language) {M : Type*} [L.Structure M]

private noncomputable def extendId (f : M → M) (D : Set M) (x : M) : M :=
  have := Classical.propDecidable (x ∈ D)
  if x ∈ D then f x else x

private lemma extendId_eq {f : M → M} {D : Set M} {x : M} (hx : x ∈ D) :
    extendId f D x = f x := by
  classical dsimp only [extendId]; rw [ite_eq_left_iff]; exact fun h ↦ False.elim (h hx)

variable {L} in
private lemma definableFun_extendId {A : Set M} {α : Type*} {f : M → M} {D : Set M}
    (hf : L.IsDefinable₁On A f D) {g : (α → M) → M} (hg : A.DefinableFun L g := by fun_prop) :
    A.DefinableFun L (fun v : α → M ↦ extendId f D (g v)) := by
  refine DefinableFun.comp (f := fun u : Fin 1 → M ↦ extendId f D (u 0)) (fun _ ↦ hg) (by
    rw [Set.DefinableFun]
    have hEq : A.Definable L {w : Option (Fin 1) → M | w (some 0) = w none} :=
      ((L.definableFun_var (some 0)).of_empty).ofPred_eq ((L.definableFun_var none).of_empty)
    convert (hf.2.preimage_comp ![some (0 : Fin 1), none]).union
      ((Set.Definable.preimage_comp (fun _ : Fin 1 ↦ some (0 : Fin 1)) hf.1).compl.inter hEq)
      using 1
    ext w; by_cases hw : w (some 0) ∈ D <;> simp [Function.tupleGraph, extendId, hw, eq_comm])

@[fun_prop]
private lemma definableFun_univ_const {α : Type*} (c : M) :
    (Set.univ : Set M).DefinableFun L (fun _ : α → M ↦ c) := L.definableFun_const α (mem_univ c)

private lemma def_ex {α : Type*} {P : ((α ⊕ Unit) → M) → Prop}
    (hP : (Set.univ : Set M).Definable L {w | P w}) :
    (Set.univ : Set M).Definable L {v : α → M | ∃ y : M, P (Sum.elim v (fun _ ↦ y))} := by
  convert hP.exists_of_finite using 1; ext v; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, hy⟩, fun ⟨u, hu⟩ ↦ ⟨u (), by convert hu⟩⟩

private lemma def_all {α : Type*} {P : ((α ⊕ Unit) → M) → Prop}
    (hP : (Set.univ : Set M).Definable L {w | P w}) :
    (Set.univ : Set M).Definable L {v : α → M | ∀ y : M, P (Sum.elim v (fun _ ↦ y))} := by
  convert (def_ex L hP.compl).compl using 1; ext v; simp

private lemma def_imp {α : Type*} {P Q : (α → M) → Prop}
    (hP : (Set.univ : Set M).Definable L {v | P v})
    (hQ : (Set.univ : Set M).Definable L {v | Q v}) :
    (Set.univ : Set M).Definable L {v | P v → Q v} := by
  convert hP.compl.union hQ using 1; ext v; simp [imp_iff_not_or]

private lemma def_to₁ {P : (Unit → M) → Prop} (hP : (Set.univ : Set M).Definable L {v | P v}) :
    (Set.univ : Set M).Definable₁ L {x | P (fun _ ↦ x)} :=
  Set.Definable.preimage_comp (fun _ : Unit ↦ (0 : Fin 1)) hP

end DefinableFunDSL

section OrderedDefinableFunDSL

variable (L : Language) {M : Type*} [LinearOrder M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]

private lemma def_le {α : Type*} (g₁ g₂ : (α → M) → M)
    (h₁ : (Set.univ : Set M).DefinableFun L g₁ := by fun_prop)
    (h₂ : (Set.univ : Set M).DefinableFun L g₂ := by fun_prop) :
    (Set.univ : Set M).Definable L {v : α → M | g₁ v ≤ g₂ v} := by
  have h0 : (∅ : Set M).Definable L {u : Fin 2 → M | u 0 ≤ u 1} :=
    Set.empty_definable_iff.mpr ⟨Term.le (α := Fin 2) (n := 0)
      (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)), by ext u; simp [Formula.Realize]⟩
  have hF : (Set.univ : Set M).DefinableMap L (fun v : α → M ↦ ![g₁ v, g₂ v]) := fun j ↦ by
    fin_cases j <;> [exact h₁; exact h₂]
  exact (h0.mono (empty_subset _)).preimage_map hF

private lemma def_lt {α : Type*} (g₁ g₂ : (α → M) → M)
    (h₁ : (Set.univ : Set M).DefinableFun L g₁ := by fun_prop)
    (h₂ : (Set.univ : Set M).DefinableFun L g₂ := by fun_prop) :
    (Set.univ : Set M).Definable L {v : α → M | g₁ v < g₂ v} := by
  convert (def_le L g₂ g₁ h₂ h₁).compl using 1; ext v; simp

private lemma def_Ioo {α : Type*} (l g u : (α → M) → M)
    (hl : (Set.univ : Set M).DefinableFun L l := by fun_prop)
    (hg : (Set.univ : Set M).DefinableFun L g := by fun_prop)
    (hu : (Set.univ : Set M).DefinableFun L u := by fun_prop) :
    (Set.univ : Set M).Definable L {v : α → M | g v ∈ Set.Ioo (l v) (u v)} :=
  (def_lt L l g hl hg).inter (def_lt L g u hg hu)

private lemma def_Icc {α : Type*} (l g u : (α → M) → M)
    (hl : (Set.univ : Set M).DefinableFun L l := by fun_prop)
    (hg : (Set.univ : Set M).DefinableFun L g := by fun_prop)
    (hu : (Set.univ : Set M).DefinableFun L u := by fun_prop) :
    (Set.univ : Set M).Definable L {v : α → M | g v ∈ Set.Icc (l v) (u v)} :=
  (def_le L l g hl hg).inter (def_le L g u hg hu)

variable {L}

private lemma definable₁_upperBounds_of {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    (Set.univ : Set M).Definable₁ L (upperBounds S) := by
  have hSr : (Set.univ : Set M).Definable L {w : Unit ⊕ Unit → M | w (Sum.inr ()) ∈ S} :=
    Set.Definable.preimage_comp (fun _ : Fin 1 ↦ Sum.inr ()) hS
  convert def_to₁ L (def_all L (def_imp L hSr (def_le L (· (Sum.inr ())) (· (Sum.inl ()))))) using 1
  ext x; simp [upperBounds]

private lemma definable₁_lowerBounds_of {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    (Set.univ : Set M).Definable₁ L (lowerBounds S) := by
  have hSr : (Set.univ : Set M).Definable L {w : Unit ⊕ Unit → M | w (Sum.inr ()) ∈ S} :=
    Set.Definable.preimage_comp (fun _ : Fin 1 ↦ Sum.inr ()) hS
  convert def_to₁ L (def_all L (def_imp L hSr (def_le L (· (Sum.inl ())) (· (Sum.inr ()))))) using 1
  ext x; simp [lowerBounds]

private lemma def_cmp {α : Type*} (b : Bool) (g₁ g₂ : (α → M) → M)
    (h₁ : (Set.univ : Set M).DefinableFun L g₁) (h₂ : (Set.univ : Set M).DefinableFun L g₂) :
    (Set.univ : Set M).Definable L {w : α → M | if b then g₁ w < g₂ w else g₂ w < g₁ w} := by
  cases b <;> [exact def_lt L _ _ h₂ h₁; exact def_lt L _ _ h₁ h₂]

private lemma definable₁_localMonoGerm (leftLt rightLt : Bool) {f : M → M} {a₁ b₁ : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a₁ b₁)) :
    (Set.univ : Set M).Definable₁ L {x : M | x ∈ Set.Ioo a₁ b₁ ∧
      (∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo a₁ b₁ → (if leftLt then f y < f x else f x < f y)) ∧
      (∃ d > x, ∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo a₁ b₁ →
        (if rightLt then f x < f y else f y < f x))} := by
  let g := extendId f (Set.Ioo a₁ b₁)
  have hL := def_ex L <| (def_lt L (· (.inr ())) (· (.inl ()))).inter <| def_all L <|
    def_imp L (def_Ioo L (· (.inl (.inr ()))) (· (.inr ())) (· (.inl (.inl ())))) <|
    def_imp L (def_Ioo L (fun _ ↦ a₁) (· (.inr ())) (fun _ ↦ b₁))
      (def_cmp leftLt (fun w ↦ g (w (.inr ()))) (fun w ↦ g (w (.inl (.inl ()))))
        (definableFun_extendId hf) (definableFun_extendId hf))
  have hR := def_ex L <| (def_lt L (· (.inl ())) (· (.inr ()))).inter <| def_all L <|
    def_imp L (def_Ioo L (· (.inl (.inl ()))) (· (.inr ())) (· (.inl (.inr ())))) <|
    def_imp L (def_Ioo L (fun _ ↦ a₁) (· (.inr ())) (fun _ ↦ b₁))
      (def_cmp rightLt (fun w ↦ g (w (.inl (.inl ())))) (fun w ↦ g (w (.inr ())))
        (definableFun_extendId hf) (definableFun_extendId hf))
  rw [Set.Definable₁]; convert hf.1.inter (def_to₁ L (hL.inter hR)) using 1
  ext v; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun hx ↦ and_congr
    (exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦
      imp_congr_right fun hyI ↦ by
        rw [show g (v 0) = f (v 0) from extendId_eq hx, show g y = f y from extendId_eq hyI])
    (exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦
      imp_congr_right fun hyI ↦ by
        rw [show g (v 0) = f (v 0) from extendId_eq hx, show g y = f y from extendId_eq hyI])

private lemma definable₁_C_upper {f : M → M} {u₁ v₁ : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo u₁ v₁)) {x : M} (hx : x ∈ Set.Ioo u₁ v₁)
    (inc : Bool) :
    (Set.univ : Set M).Definable₁ L
      {t : M | t ∈ Set.Ioo x v₁ ∧ ∀ y ∈ Set.Ioc x t, if inc then f x < f y else f y < f x} := by
  let g := extendId f (Set.Ioo u₁ v₁)
  convert def_to₁ L ((def_Ioo L (fun _ ↦ x) (· ()) (fun _ ↦ v₁)).inter <|
    def_all L <| def_imp L
      ((def_lt L (fun _ ↦ x) (· (.inr ()))).inter (def_le L (· (.inr ())) (· (.inl ()))))
      (def_cmp inc (fun _ ↦ f x) (fun w ↦ g (w (.inr ()))) (by fun_prop)
        (definableFun_extendId hf))) using 1
  ext t; simp only [mem_ofPred_eq, mem_Ioc, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun ⟨_, htv₁⟩ ↦ forall_congr' fun y ↦ imp_congr_right fun ⟨hxy, hyt⟩ ↦ by
    rw [show g y = f y from extendId_eq ⟨hx.1.trans hxy, hyt.trans_lt htv₁⟩]

private lemma definable₁_Q_side (rightSide rev : Bool) {f : M → M} {a₀ b₀ v : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a₀ b₀)) (hv : v ∈ Set.Ioo a₀ b₀) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ (if rightSide then Set.Ioo v b₀ else Set.Ioo a₀ v) ∧
        ∃ d ∈ (if rightSide then Set.Ioo v x else Set.Ioo x v),
          ∀ y ∈ (if rightSide then Set.Ioo v d else Set.Ioo d v),
            if rev then f x < f y else f y < f x} := by
  let g := extendId f (Set.Ioo a₀ b₀)
  have hcmp := def_cmp (α := (Unit ⊕ Unit) ⊕ Unit) rev (fun w ↦ g (w (.inl (.inl ()))))
    (fun w ↦ g (w (.inr ()))) (definableFun_extendId hf) (definableFun_extendId hf)
  cases rightSide
  · have h := (def_Ioo L (fun _ ↦ a₀) (· ()) (fun _ ↦ v)).inter <|
      def_ex L <| (def_Ioo L (· (.inl ())) (· (.inr ())) (fun _ ↦ v)).inter <|
      def_all L <| def_imp L (def_Ioo L (· (.inl (.inr ()))) (· (.inr ())) (fun _ ↦ v)) hcmp
    convert def_to₁ L h using 1; ext x; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact and_congr_right fun ⟨ha₀x, hxv⟩ ↦ exists_congr fun _ ↦ and_congr_right fun ⟨hxd, _⟩ ↦
      forall_congr' fun y ↦ imp_congr_right fun ⟨hdy, hyv⟩ ↦ by
        rw [show g x = f x from extendId_eq ⟨ha₀x, hxv.trans hv.2⟩,
            show g y = f y from extendId_eq ⟨ha₀x.trans (hxd.trans hdy), hyv.trans hv.2⟩]
  · have h := (def_Ioo L (fun _ ↦ v) (· ()) (fun _ ↦ b₀)).inter <|
      def_ex L <| (def_Ioo L (fun _ ↦ v) (· (.inr ())) (· (.inl ()))).inter <|
      def_all L <| def_imp L (def_Ioo L (fun _ ↦ v) (· (.inr ())) (· (.inl (.inr ())))) hcmp
    convert def_to₁ L h using 1; ext x; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact and_congr_right fun ⟨hvx, hxb₀⟩ ↦ exists_congr fun _ ↦ and_congr_right fun ⟨_, hdx⟩ ↦
      forall_congr' fun y ↦ imp_congr_right fun ⟨hvy, hyd⟩ ↦ by
        rw [show g x = f x from extendId_eq ⟨hv.1.trans hvx, hxb₀⟩,
            show g y = f y from extendId_eq ⟨hv.1.trans hvy, (hyd.trans hdx).trans hxb₀⟩]

private lemma definable₁_A_sub {f : M → M} {a₀ b₀ r s : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a₀ b₀))
    (har : a₀ ≤ r) (hsb : s ≤ b₀) (rightSide rev : Bool) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo r s ∧ ∀ y ∈ (if rightSide then Set.Ioo x s else Set.Ioo r x),
        if rev then f x < f y else f y < f x} := by
  let g := extendId f (Set.Ioo a₀ b₀)
  have hcmp := def_cmp (α := Unit ⊕ Unit) rev (fun w ↦ g (w (.inl ()))) (fun w ↦ g (w (.inr ())))
    (definableFun_extendId hf) (definableFun_extendId hf)
  cases rightSide
  · convert def_to₁ L ((def_Ioo L (fun _ ↦ r) (· ()) (fun _ ↦ s)).inter <|
      def_all L <| def_imp L (def_Ioo L (fun _ ↦ r) (· (.inr ())) (· (.inl ()))) hcmp) using 1
    ext x; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact and_congr_right fun ⟨hrx, hxs⟩ ↦ forall_congr' fun y ↦ imp_congr_right fun ⟨hry, hyx⟩ ↦ by
      rw [show g x = f x from extendId_eq ⟨har.trans_lt hrx, hxs.trans_le hsb⟩,
          show g y = f y from extendId_eq ⟨har.trans_lt hry, (hyx.trans hxs).trans_le hsb⟩]
  · convert def_to₁ L ((def_Ioo L (fun _ ↦ r) (· ()) (fun _ ↦ s)).inter <|
      def_all L <| def_imp L (def_Ioo L (· (.inl ())) (· (.inr ())) (fun _ ↦ s)) hcmp) using 1
    ext x; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact and_congr_right fun ⟨hrx, hxs⟩ ↦ forall_congr' fun y ↦ imp_congr_right fun ⟨hxy, hys⟩ ↦ by
      rw [show g x = f x from extendId_eq ⟨har.trans_lt hrx, hxs.trans_le hsb⟩,
          show g y = f y from extendId_eq ⟨har.trans_lt (hrx.trans hxy), hys.trans_le hsb⟩]

private lemma definable₁_D_set {f : M → M} {a₀ b₀ p q : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a₀ b₀))
    (ha₀p : a₀ < p) (hqb₀ : q < b₀) (μ : M) (rev : Bool) :
    (Set.univ : Set M).Definable₁ L
      {t : M | t ∈ Set.Icc p q ∧ ∀ ε : M, (if rev then ε < μ else μ < ε) →
        ∃ y ∈ Set.Icc p t, if rev then ε < f y else f y < ε} := by
  let g := extendId f (Set.Ioo a₀ b₀)
  convert def_to₁ L ((def_Icc L (fun _ ↦ p) (· ()) (fun _ ↦ q)).inter <|
    def_all L <| def_imp L (def_cmp rev (· (.inr ())) (fun _ ↦ μ) (by fun_prop) (by fun_prop)) <|
    def_ex L <| (def_Icc L (fun _ ↦ p) (· (.inr ())) (· (.inl (.inl ())))).inter
      (def_cmp rev (· (.inl (.inr ()))) (fun w ↦ g (w (.inr ()))) (by fun_prop)
        (definableFun_extendId hf))) using 1
  ext t; simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun ⟨_, htq⟩ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun y ↦ and_congr_right fun ⟨hpy, hyt⟩ ↦ by
      rw [show g y = f y from extendId_eq ⟨ha₀p.trans_le hpy, (hyt.trans htq).trans_lt hqb₀⟩]

/-- Unary `M`-definability of the local constancy locus of `f` on `Set.Ioo a b`. -/
theorem definable₁_setOf_local_const {f : M → M} {a b : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo a b ∧ ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b,
        ∀ y ∈ Set.Ioo p q, f y = f x} := by
  have h4 := def_imp L
    (def_Ioo L (α := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit)
      (· (.inl (.inl (.inr ())))) (· (.inr ())) (· (.inl (.inr ()))))
    ((definableFun_extendId hf (g := fun w : (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) → M ↦ w (.inr ())))
      |>.ofPred_eq (definableFun_extendId hf (g := fun w ↦ w (.inl (.inl (.inl ()))))))
  have h1 := (def_Ioo L (fun _ ↦ a) (· (.inr ())) (· (.inl ()))).inter <| def_ex L <|
    (def_Ioo L (· (.inl (.inl ()))) (· (.inr ())) (fun _ ↦ b)).inter (def_all L h4)
  rw [Set.Definable₁]; convert hf.1.inter (def_to₁ L (def_ex L h1)) using 1
  ext v; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun hx ↦ exists_congr fun _ ↦ and_congr_right fun hp ↦
    exists_congr fun _ ↦ and_congr_right fun hq ↦ forall_congr' fun y ↦ imp_congr_right fun hy ↦ by
      rw [extendId_eq (D := Set.Ioo a b) ⟨hp.1.trans hy.1, hy.2.trans hq.2⟩, extendId_eq hx]

private lemma definable₁_U_strict (inc : Bool) {f : M → M} {a b : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo a b ∧ ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b,
        ∀ y ∈ Set.Ioo p q, ∀ z ∈ Set.Ioo p q, y < z →
          (if inc then f y < f z else f z < f y)} := by
  let g := extendId f (Set.Ioo a b)
  have h5 := def_imp L (def_Ioo L (α := (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit)
    (· (.inl (.inl (.inl (.inr ()))))) (· (.inr ())) (· (.inl (.inl (.inr ())))))
    (def_imp L (def_lt L (· (.inl (.inr ()))) (· (.inr ())))
      (def_cmp inc (fun w ↦ g (w (.inl (.inr ())))) (fun w ↦ g (w (.inr ())))
        (definableFun_extendId hf) (definableFun_extendId hf)))
  have h4 := def_imp L (def_Ioo L (α := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit)
    (· (.inl (.inl (.inr ())))) (· (.inr ())) (· (.inl (.inr ())))) (def_all L h5)
  have h1 := (def_Ioo L (fun _ ↦ a) (· (.inr ())) (· (.inl ()))).inter <| def_ex L <|
    (def_Ioo L (· (.inl (.inl ()))) (· (.inr ())) (fun _ ↦ b)).inter (def_all L h4)
  rw [Set.Definable₁]; convert hf.1.inter (def_to₁ L (def_ex L h1)) using 1
  ext v; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun hp ↦
    exists_congr fun _ ↦ and_congr_right fun hq ↦ forall_congr' fun y ↦ imp_congr_right fun hy ↦
      forall_congr' fun z ↦ imp_congr_right fun hz ↦ imp_congr_right fun _ ↦ by
        rw [show g y = f y from extendId_eq ⟨hp.1.trans hy.1, hy.2.trans hq.2⟩,
            show g z = f z from extendId_eq ⟨hp.1.trans hz.1, hz.2.trans hq.2⟩]

/-- Unary `M`-definability of the local strict-increase locus of `f` on `Set.Ioo a b`. -/
theorem definable₁_setOf_local_strictMono {f : M → M} {a b : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo a b ∧ ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b,
        ∀ y ∈ Set.Ioo p q, ∀ z ∈ Set.Ioo p q, y < z → f y < f z} := by
  simpa using definable₁_U_strict true hf

/-- Unary `M`-definability of the local strict-decrease locus of `f` on `Set.Ioo a b`. -/
theorem definable₁_setOf_local_strictAnti {f : M → M} {a b : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo a b ∧ ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b,
        ∀ y ∈ Set.Ioo p q, ∀ z ∈ Set.Ioo p q, y < z → f z < f y} := by
  simpa using definable₁_U_strict false hf

private lemma definable₁_U_cont_half (lower : Bool) {f : M → M} {a b : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo a b ∧ ∀ y : M, (if lower then y < f x else f x < y) →
        ∃ p ∈ Set.Ioo a x, ∃ q ∈ Set.Ioo x b, ∀ z ∈ Set.Ioo p q,
          (if lower then y < f z else f z < y)} := by
  let g := extendId f (Set.Ioo a b)
  have h5 := def_imp L (def_Ioo L (α := (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit)
    (· (.inl (.inl (.inr ())))) (· (.inr ())) (· (.inl (.inr ()))))
    (def_cmp lower (· (.inl (.inl (.inl (.inr ()))))) (fun w ↦ g (w (.inr ()))) (by fun_prop)
      (definableFun_extendId hf))
  have h2 := (def_Ioo L (α := (Unit ⊕ Unit) ⊕ Unit) (fun _ ↦ a) (· (.inr ()))
    (· (.inl (.inl ())))).inter <| def_ex L <|
    (def_Ioo L (α := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) (· (.inl (.inl (.inl ())))) (· (.inr ()))
      (fun _ ↦ b)).inter (def_all L h5)
  have hcond := def_cmp (α := Unit ⊕ Unit) lower (· (.inr ())) (fun w ↦ g (w (.inl ())))
    (by fun_prop) (definableFun_extendId hf)
  rw [Set.Definable₁]
  convert hf.1.inter (def_to₁ L (def_all L (def_imp L hcond (def_ex L h2)))) using 1
  ext v; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun hx ↦ forall_congr' fun _ ↦ imp_congr
    (by rw [show g (v 0) = f (v 0) from extendId_eq hx])
    (exists_congr fun _ ↦ and_congr_right fun hp ↦ exists_congr fun _ ↦
      and_congr_right fun hq ↦ forall_congr' fun z ↦ imp_congr_right fun hz ↦ by
        rw [show g z = f z from extendId_eq ⟨hp.1.trans hz.1, hz.2.trans hq.2⟩])

/-- Unary `M`-definability of the lower order-semicontinuity locus of `f` on `Set.Ioo a b`. -/
theorem definable₁_setOf_local_lowerCont {f : M → M} {a b : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo a b ∧ ∀ y₁ < f x, ∃ p₁ ∈ Set.Ioo a x, ∃ q₁ ∈ Set.Ioo x b,
        ∀ z ∈ Set.Ioo p₁ q₁, y₁ < f z} := by
  simpa using definable₁_U_cont_half true hf

/-- Unary `M`-definability of the upper order-semicontinuity locus of `f` on `Set.Ioo a b`. -/
theorem definable₁_setOf_local_upperCont {f : M → M} {a b : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (Set.univ : Set M).Definable₁ L
      {x : M | x ∈ Set.Ioo a b ∧ ∀ y₂ > f x, ∃ p₂ ∈ Set.Ioo a x, ∃ q₂ ∈ Set.Ioo x b,
        ∀ z ∈ Set.Ioo p₂ q₂, f z < y₂} := by
  simpa using definable₁_U_cont_half false hf

end OrderedDefinableFunDSL

section OrderAbstractHelpers

private lemma exists_isLUB_of_isFiniteUnion {M : Type*} [LinearOrder M] [DenselyOrdered M]
    {S : Set M} (hU : (upperBounds S).IsFiniteUnionOfPointsAndIntervals)
    (hne : S.Nonempty) (hbdd : BddAbove S) : ∃ c : M, IsLUB S c := by
  by_cases hB_univ : upperBounds S = Set.univ
  · obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨s₀, hB_univ ▸ mem_univ s₀, fun u _ ↦ (hB_univ ▸ mem_univ u : u ∈ upperBounds S) hs₀⟩
  · rcases hU.exists_Ici_or_Ioi_of_isUpperSet hbdd hB_univ
        (fun _ _ hu h₁ _ hx ↦ (h₁ hx).trans hu) with ⟨c, hc | hc⟩
    · exact ⟨c, hc.symm ▸ self_mem_Ici, fun u hu ↦ show u ∈ Set.Ici c from hc ▸ hu⟩
    · have hc_not : c ∉ upperBounds S := by simp [hc]
      simp only [upperBounds, mem_ofPred_eq, not_forall] at hc_not
      rcases hc_not with ⟨s, hsS, hnotle⟩
      obtain ⟨d, hcd, hds⟩ := exists_between (lt_of_not_ge hnotle)
      exact False.elim (lt_irrefl d (hds.trans_le ((hc.symm ▸ hcd : d ∈ upperBounds S) hsS)))

private lemma exists_isGLB_of_isFiniteUnion {M : Type*} [LinearOrder M] [DenselyOrdered M]
    {S : Set M} (hL : (lowerBounds S).IsFiniteUnionOfPointsAndIntervals)
    (hne : S.Nonempty) (hbdd : BddBelow S) : ∃ c : M, IsGLB S c := by
  obtain ⟨c, hc⟩ := exists_isLUB_of_isFiniteUnion (M := Mᵒᵈ) (S := OrderDual.ofDual ⁻¹' S)
    hL.ofDual_preimage (hne.preimage OrderDual.ofDual.surjective) hbdd
  exact ⟨OrderDual.ofDual c, hc⟩

private lemma rel_on_Ioo_of_local_both {M N : Type*} [LinearOrder M] [DenselyOrdered M]
    (R : N → N → Prop) (htrans : ∀ a b c : N, R a b → R b c → R a c) (f : M → N) {u₁ v₁ : M}
    (hleft : ∀ x ∈ Set.Ioo u₁ v₁, ∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo u₁ v₁ → R (f y) (f x))
    (hright : ∀ x ∈ Set.Ioo u₁ v₁, ∃ d > x, ∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo u₁ v₁ → R (f x) (f y))
    (hlub : ∀ x ∈ Set.Ioo u₁ v₁,
      let C := {t : M | t ∈ Set.Ioo x v₁ ∧ ∀ y ∈ Set.Ioc x t, R (f x) (f y)}
      C.Nonempty → BddAbove C → ∃ s : M, IsLUB C s) :
    ∀ x ∈ Set.Ioo u₁ v₁, ∀ y ∈ Set.Ioo u₁ v₁, x < y → R (f x) (f y) := by
  intro x hx z hz hxz
  let C : Set M := {t : M | t ∈ Set.Ioo x v₁ ∧ ∀ y ∈ Set.Ioc x t, R (f x) (f y)}
  obtain ⟨d₀, hxd₀, hd₀⟩ := hright x hx
  obtain ⟨t₀, hxt₀, ht₀⟩ := exists_between (lt_min hxd₀ hx.2)
  have ht₀C : t₀ ∈ C := ⟨⟨hxt₀, ht₀.trans_le (min_le_right d₀ v₁)⟩, fun y hy ↦
    hd₀ y ⟨hy.1, hy.2.trans_lt (ht₀.trans_le (min_le_left d₀ v₁))⟩
      ⟨hx.1.trans hy.1, hy.2.trans_lt (ht₀.trans_le (min_le_right d₀ v₁))⟩⟩
  obtain ⟨s, hsLUB⟩ := hlub x hx ⟨t₀, ht₀C⟩ ⟨v₁, fun t ht ↦ ht.1.2.le⟩
  have hxs : x < s := hxt₀.trans_le (hsLUB.1 ht₀C)
  have hR_below : ∀ y ∈ Set.Ioo x s, R (f x) (f y) := fun y hy ↦ by
    have hnot_ub : y ∉ upperBounds C := fun hyub ↦ lt_irrefl y (hy.2.trans_le (hsLUB.2 hyub))
    simp only [upperBounds, mem_ofPred_eq, not_forall] at hnot_ub
    rcases hnot_ub with ⟨t, htC, hnotle⟩
    exact htC.2 y ⟨hy.1, (lt_of_not_ge hnotle).le⟩
  have hs_eq : s = v₁ := eq_of_le_of_not_lt (hsLUB.2 fun t ht ↦ ht.1.2.le) fun hsv_lt ↦ by
    have hs_mem : s ∈ Set.Ioo u₁ v₁ := ⟨hx.1.trans hxs, hsv_lt⟩
    obtain ⟨c, hcs, hc⟩ := hleft s hs_mem
    obtain ⟨y₀, hy₀_lo, hy₀_hi⟩ := exists_between (max_lt hxs hcs)
    have hR_xs : R (f x) (f s) := htrans _ _ _
      (hR_below y₀ ⟨(le_max_left x c).trans_lt hy₀_lo, hy₀_hi⟩)
      (hc y₀ ⟨(le_max_right x c).trans_lt hy₀_lo, hy₀_hi⟩
        ⟨hx.1.trans ((le_max_left x c).trans_lt hy₀_lo), hy₀_hi.trans hsv_lt⟩)
    obtain ⟨d, hsd, hd⟩ := hright s hs_mem
    obtain ⟨d', hsd', hd'⟩ := exists_between (lt_min hsd hsv_lt)
    refine lt_irrefl s (hsd'.trans_le (hsLUB.1 ⟨⟨hxs.trans hsd', hd'.trans_le (min_le_right d v₁)⟩,
      fun y hy ↦ ?_⟩))
    rcases lt_trichotomy y s with hys | rfl | hsy
    exacts [hR_below y ⟨hy.1, hys⟩, hR_xs,
      htrans _ _ _ hR_xs (hd y ⟨hsy, hy.2.trans_lt (hd'.trans_le (min_le_left d v₁))⟩
        ⟨hs_mem.1.trans hsy, hy.2.trans_lt (hd'.trans_le (min_le_right d v₁))⟩)]
  exact (hs_eq ▸ hR_below) z ⟨hxz, hz.2⟩

private lemma exists_left_not_eventually_lt_of_local_max
    {M N : Type*} [LinearOrder M] [DenselyOrdered M] [LinearOrder N]
    (f : M → N) {a₀ b₀ v : M} (hv : v ∈ Set.Ioo a₀ b₀) (hinj : Set.InjOn f (Set.Ioo a₀ b₀))
    (hmax_left : ∀ x ∈ Set.Ioo a₀ b₀, ∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo a₀ b₀ → f y < f x)
    (hno_anti : ∀ u w : M, a₀ ≤ u → u < w → w ≤ b₀ → ¬ StrictAntiOn f (Set.Ioo u w))
    (hfib_lt : ∀ x ∈ Set.Ioo a₀ b₀,
      {y : M | y ∈ Set.Ioo a₀ b₀ ∧ f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hQ_left : {x : M | x ∈ Set.Ioo a₀ v ∧
      ∃ d ∈ Set.Ioo x v, ∀ y ∈ Set.Ioo d v, f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hA_left : ∀ u' : M, a₀ ≤ u' → u' < v →
      {x : M | x ∈ Set.Ioo u' v ∧ ∀ y ∈ Set.Ioo x v, f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hS_lub : ∀ x₀ : M, a₀ < x₀ → x₀ < v →
      (upperBounds {y : M | y ∈ Set.Ioo x₀ v ∧ f x₀ < f y}).IsFiniteUnionOfPointsAndIntervals) :
    ∃ u' ∈ Set.Ico a₀ v, ∀ x ∈ Set.Ioo u' v, ∃ d ∈ Set.Ioo x v, ∀ y ∈ Set.Ioo d v, f x < f y := by
  have hlt_gt : ∀ {x y : M}, x ∈ Set.Ioo a₀ b₀ → y ∈ Set.Ioo a₀ b₀ → x ≠ y →
      f x < f y ∨ f y < f x := fun hx hy hne ↦ by
    rcases lt_trichotomy (f _) (f _) with h | h | h
    exacts [Or.inl h, False.elim (hne (hinj hx hy h)), Or.inr h]
  obtain ⟨u', hu'mem, hQsub | hQdisj⟩ := hQ_left.exists_Ico_subset_or_disjoint_Ioo hv.1
  · exfalso
    obtain ⟨u'', hu''mem, hAsub | hAdisj⟩ :=
      (hA_left u' hu'mem.1 hu'mem.2).exists_Ico_subset_or_disjoint_Ioo hu'mem.2
    · exact hno_anti u'' v (hu'mem.1.trans hu''mem.1) hu''mem.2 hv.2.le
        fun x hx _ hy hxy ↦ (hAsub hx).2 _ ⟨hxy, hy.2⟩
    · obtain ⟨x₀, hx₀⟩ := exists_between hu''mem.2
      have hx₀_u'v : x₀ ∈ Set.Ioo u' v := ⟨hu''mem.1.trans_lt hx₀.1, hx₀.2⟩
      have hx₀_I₀ : x₀ ∈ Set.Ioo a₀ b₀ := ⟨hu'mem.1.trans_lt hx₀_u'v.1, hx₀.2.trans hv.2⟩
      obtain ⟨d₀, hd₀_mem, hd₀⟩ := (hQsub hx₀_u'v).2
      let S₀ := {y : M | y ∈ Set.Ioo x₀ v ∧ f x₀ < f y}
      have hS₀_ne : S₀.Nonempty := by
        by_contra hS₀_emp
        refine Set.disjoint_left.mp hAdisj hx₀ ⟨hx₀_u'v, fun y hy ↦ ?_⟩
        exact (hlt_gt ⟨hx₀_I₀.1.trans hy.1, hy.2.trans hv.2⟩ hx₀_I₀ hy.1.ne').resolve_right
          fun hgt ↦ hS₀_emp ⟨y, hy, hgt⟩
      have hd₀_ub : d₀ ∈ upperBounds S₀ :=
        fun y hy ↦ le_of_not_gt fun hd₀y ↦ lt_irrefl _ (hy.2.trans (hd₀ y ⟨hd₀y, hy.1.2⟩))
      obtain ⟨s, hsLUB⟩ := exists_isLUB_of_isFiniteUnion
        (hS_lub x₀ hx₀_I₀.1 hx₀.2) hS₀_ne ⟨d₀, hd₀_ub⟩
      obtain ⟨y_w, hy_w⟩ := hS₀_ne
      have hx₀s : x₀ < s := hy_w.1.1.trans_le (hsLUB.1 hy_w)
      have hsv : s < v := (hsLUB.2 hd₀_ub).trans_lt hd₀_mem.2
      have hs_I₀ : s ∈ Set.Ioo a₀ b₀ := ⟨hx₀_I₀.1.trans hx₀s, hsv.trans hv.2⟩
      have hall_gt_s : ∀ y ∈ Set.Ioo s v, f y < f x₀ := fun y hy ↦
        (hlt_gt ⟨hs_I₀.1.trans hy.1, hy.2.trans hv.2⟩ hx₀_I₀ (hx₀s.trans hy.1).ne').resolve_right
          fun hgt ↦ lt_irrefl s (hy.1.trans_le (hsLUB.1 ⟨⟨hx₀s.trans hy.1, hy.2⟩, hgt⟩))
      rcases hlt_gt hx₀_I₀ hs_I₀ hx₀s.ne with hlt | hgt
      · exact Set.disjoint_left.mp hAdisj ⟨hx₀.1.trans hx₀s, hsv⟩
          ⟨⟨hx₀_u'v.1.trans hx₀s, hsv⟩, fun y hy ↦ (hall_gt_s y hy).trans hlt⟩
      · obtain ⟨c, hcs, hc⟩ := hmax_left s hs_I₀
        have hnot_ub : max x₀ c ∉ upperBounds S₀ := fun hub ↦
          lt_irrefl _ ((max_lt hx₀s hcs).trans_le (hsLUB.2 hub))
        simp only [upperBounds, mem_ofPred_eq, not_forall] at hnot_ub
        rcases hnot_ub with ⟨y, hyS, hnotle⟩
        have hys : y < s := lt_of_le_of_ne (hsLUB.1 hyS) fun hyseq ↦
          lt_irrefl _ (hyS.2.trans (hyseq ▸ hgt))
        exact lt_irrefl (f s) ((hgt.trans hyS.2).trans
          (hc y ⟨(le_max_right x₀ c).trans_lt (lt_of_not_ge hnotle), hys⟩
            ⟨hx₀_I₀.1.trans hyS.1.1, hyS.1.2.trans hv.2⟩))
  · refine ⟨u', hu'mem, fun x hx ↦ ?_⟩
    have hx_I₀ : x ∈ Set.Ioo a₀ b₀ := ⟨hu'mem.1.trans_lt hx.1, hx.2.trans hv.2⟩
    obtain ⟨d, hd_mem, hsub | hdisj⟩ :=
      ((hfib_lt x hx_I₀).inter (.Ioo x v)).exists_Ico_subset_or_disjoint_Ioo hx.2
    · obtain ⟨d', hdd', hd'v⟩ := exists_between hd_mem.2
      exact False.elim (Set.disjoint_left.mp hQdisj hx ⟨⟨hu'mem.1.trans_lt hx.1, hx.2⟩,
        d', ⟨hd_mem.1.trans_lt hdd', hd'v⟩, fun y hy ↦ (hsub ⟨hdd'.trans hy.1, hy.2⟩).1.2⟩)
    · obtain ⟨d', hdd', hd'v⟩ := exists_between hd_mem.2
      have hd'_mem : d' ∈ Set.Ioo x v := ⟨hd_mem.1.trans_lt hdd', hd'v⟩
      refine ⟨d', hd'_mem, fun y hy ↦ ?_⟩
      have hy_I₀ : y ∈ Set.Ioo a₀ b₀ := ⟨hx_I₀.1.trans (hd'_mem.1.trans hy.1), hy.2.trans hv.2⟩
      exact (hlt_gt hx_I₀ hy_I₀ (hd'_mem.1.trans hy.1).ne).resolve_right fun hgt ↦
        Set.disjoint_left.mp hdisj ⟨hdd'.trans hy.1, hy.2⟩
          ⟨⟨hy_I₀, hgt⟩, hd'_mem.1.trans hy.1, hy.2⟩

private lemma not_local_max_everywhere_on_Ioo
    {M N : Type*} [LinearOrder M] [DenselyOrdered M] [LinearOrder N] [DenselyOrdered N]
    (f : M → N) {a₀ b₀ : M} (m₁ : N) (hab₀ : a₀ < b₀) (hinj : Set.InjOn f (Set.Ioo a₀ b₀))
    (hm₁ : ∀ x ∈ Set.Ioo a₀ b₀, m₁ < f x)
    (hmax : ∀ x ∈ Set.Ioo a₀ b₀,
      (∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo a₀ b₀ → f y < f x) ∧
      (∃ d > x, ∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo a₀ b₀ → f y < f x))
    (hno_mono : ∀ u w : M, a₀ ≤ u → u < w → w ≤ b₀ → ¬ StrictMonoOn f (Set.Ioo u w))
    (hno_anti : ∀ u w : M, a₀ ≤ u → u < w → w ≤ b₀ → ¬ StrictAntiOn f (Set.Ioo u w))
    (hfib_lt : ∀ x ∈ Set.Ioo a₀ b₀,
      {y : M | y ∈ Set.Ioo a₀ b₀ ∧ f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hQ_left : ∀ v ∈ Set.Ioo a₀ b₀, {x : M | x ∈ Set.Ioo a₀ v ∧
      ∃ d ∈ Set.Ioo x v, ∀ y ∈ Set.Ioo d v, f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hQ_right : ∀ v ∈ Set.Ioo a₀ b₀, {x : M | x ∈ Set.Ioo v b₀ ∧
      ∃ c ∈ Set.Ioo v x, ∀ y ∈ Set.Ioo v c, f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hA_left : ∀ u' v : M, a₀ ≤ u' → u' < v → v < b₀ →
      {x : M | x ∈ Set.Ioo u' v ∧ ∀ y ∈ Set.Ioo x v, f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hA_right : ∀ v w' : M, a₀ < v → v < w' → w' ≤ b₀ →
      {x : M | x ∈ Set.Ioo v w' ∧ ∀ y ∈ Set.Ioo v x, f y < f x}.IsFiniteUnionOfPointsAndIntervals)
    (hS_lub : ∀ x₀ v : M, a₀ < x₀ → x₀ < v → v < b₀ →
      (upperBounds {y : M | y ∈ Set.Ioo x₀ v ∧ f x₀ < f y}).IsFiniteUnionOfPointsAndIntervals)
    (hS_glb : ∀ v x₀ : M, a₀ < v → v < x₀ → x₀ < b₀ →
      (lowerBounds {y : M | y ∈ Set.Ioo v x₀ ∧ f x₀ < f y}).IsFiniteUnionOfPointsAndIntervals)
    (himg_glb : ∀ p q : M, a₀ < p → p < q → q < b₀ →
      (lowerBounds (f '' Set.Icc p q)).IsFiniteUnionOfPointsAndIntervals)
    (hD_glb : ∀ (p q : M) (μ : N), a₀ < p → p < q → q < b₀ →
      (lowerBounds {t : M | t ∈ Set.Icc p q ∧
        ∀ ε > μ, ∃ y ∈ Set.Icc p t, f y < ε}).IsFiniteUnionOfPointsAndIntervals) :
    False := by
  have hleft_claim : ∀ v ∈ Set.Ioo a₀ b₀, ∃ u' ∈ Set.Ico a₀ v, ∀ x ∈ Set.Ioo u' v,
      ∃ d ∈ Set.Ioo x v, ∀ y ∈ Set.Ioo d v, f x < f y :=
    fun v hv ↦ exists_left_not_eventually_lt_of_local_max f hv hinj (fun x hx ↦ (hmax x hx).1)
      hno_anti hfib_lt (hQ_left v hv) (fun u' hu'1 hu'2 ↦ hA_left u' v hu'1 hu'2 hv.2)
      (fun x₀ hx₀1 hx₀2 ↦ hS_lub x₀ v hx₀1 hx₀2 hv.2)
  have hright_claim : ∀ v ∈ Set.Ioo a₀ b₀, ∃ w' ∈ Set.Ioc v b₀, ∀ x ∈ Set.Ioo v w',
      ∃ c ∈ Set.Ioo v x, ∀ y ∈ Set.Ioo v c, f x < f y := fun v hv ↦ by
    let f' : Mᵒᵈ → N := fun x ↦ f (OrderDual.ofDual x)
    obtain ⟨w', hw'mem, hw'⟩ := exists_left_not_eventually_lt_of_local_max f'
      (a₀ := OrderDual.toDual b₀) (b₀ := OrderDual.toDual a₀) (v := OrderDual.toDual v) ⟨hv.2, hv.1⟩
      (fun x hx y hy hxy ↦ OrderDual.ofDual.injective (hinj ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩ hxy))
      (fun x hx ↦ let ⟨d, hxd, hd⟩ := (hmax (OrderDual.ofDual x) ⟨hx.2, hx.1⟩).2
        ⟨OrderDual.toDual d, hxd,
          fun y hy hyI ↦ hd (OrderDual.ofDual y) ⟨hy.2, hy.1⟩ ⟨hyI.2, hyI.1⟩⟩)
      (fun u w hbu huw hwa hanti ↦ hno_mono (OrderDual.ofDual w) (OrderDual.ofDual u) hwa huw hbu
        fun x hx y hy hxy ↦
          hanti (a := OrderDual.toDual y) ⟨hy.2, hy.1⟩ (b := OrderDual.toDual x) ⟨hx.2, hx.1⟩ hxy)
      (fun x hx ↦ by
        convert (hfib_lt (OrderDual.ofDual x) ⟨hx.2, hx.1⟩).ofDual_preimage using 1
        ext y; exact and_congr and_comm Iff.rfl)
      (by
        convert (hQ_right v hv).ofDual_preimage using 1
        ext x; simp only [mem_ofPred_eq, mem_Ioo, mem_preimage, f']
        exact and_congr and_comm ⟨fun ⟨d, hd, hall⟩ ↦
            ⟨OrderDual.ofDual d, ⟨hd.2, hd.1⟩, fun y hy ↦ @hall (OrderDual.toDual y) ⟨hy.2, hy.1⟩⟩,
          fun ⟨c, hc, hall⟩ ↦
            ⟨OrderDual.toDual c, ⟨hc.2, hc.1⟩, fun y hy ↦ hall (OrderDual.ofDual y) ⟨hy.2, hy.1⟩⟩⟩)
      (fun u' hbu' hu'v ↦ by
        convert (hA_right v (OrderDual.ofDual u') hv.1 hu'v hbu').ofDual_preimage using 1
        ext x; simp only [mem_ofPred_eq, mem_Ioo, mem_preimage, f']
        exact and_congr and_comm ⟨fun hall y hy ↦ @hall (OrderDual.toDual y) ⟨hy.2, hy.1⟩,
          fun hall y hy ↦ hall (OrderDual.ofDual y) ⟨hy.2, hy.1⟩⟩)
      (fun x₀ hbx₀ hx₀v ↦ by
        convert (hS_glb v (OrderDual.ofDual x₀) hv.1 hx₀v hbx₀).ofDual_preimage using 1
        ext z; simp only [upperBounds, lowerBounds, mem_ofPred_eq, mem_Ioo, mem_preimage, f']
        exact ⟨fun hall y ⟨⟨hvy, hyx₀⟩, hfy⟩ ↦ @hall (OrderDual.toDual y) ⟨⟨hyx₀, hvy⟩, hfy⟩,
          fun hall y ⟨⟨hyx₀, hvy⟩, hfy⟩ ↦ @hall (OrderDual.ofDual y) ⟨⟨hvy, hyx₀⟩, hfy⟩⟩)
    refine ⟨OrderDual.ofDual w', ⟨hw'mem.2, hw'mem.1⟩, fun x hx ↦ ?_⟩
    obtain ⟨c, hcmem, hc⟩ := hw' (OrderDual.toDual x) ⟨hx.2, hx.1⟩
    exact ⟨OrderDual.ofDual c, ⟨hcmem.2, hcmem.1⟩,
      fun y hy ↦ hc (OrderDual.ofDual y) ⟨hy.2, hy.1⟩⟩
  obtain ⟨p, ha₀p, hp⟩ := exists_between hab₀
  obtain ⟨q, hpq, hqb₀⟩ := exists_between hp
  have hpq_sub : Set.Icc p q ⊆ Set.Ioo a₀ b₀ := fun z hz ↦ ⟨ha₀p.trans_le hz.1, hz.2.trans_lt hqb₀⟩
  obtain ⟨μ, hμGLB⟩ := exists_isGLB_of_isFiniteUnion (himg_glb p q ha₀p hpq hqb₀)
    ⟨f p, p, left_mem_Icc.mpr hpq.le, rfl⟩
    ⟨m₁, by rintro _ ⟨z, hz, rfl⟩; exact (hm₁ z (hpq_sub hz)).le⟩
  have hμ_lt : ∀ z ∈ Set.Icc p q, μ < f z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.2 with rfl | hzq
    · obtain ⟨c, hcq, hc⟩ := (hmax z (hpq_sub hz)).1
      obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hpq hcq)
      have hy_Icc : y ∈ Set.Icc p z := ⟨(le_max_left p c).trans hy1.le, hy2.le⟩
      exact (hμGLB.1 ⟨y, hy_Icc, rfl⟩).trans_lt
        (hc y ⟨(le_max_right p c).trans_lt hy1, hy2⟩ (hpq_sub hy_Icc))
    · obtain ⟨d, hzd, hd⟩ := (hmax z (hpq_sub hz)).2
      obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hzd hzq)
      have hy_Icc : y ∈ Set.Icc p q := ⟨hz.1.trans hy1.le, (hy2.trans_le (min_le_right d q)).le⟩
      exact (hμGLB.1 ⟨y, hy_Icc, rfl⟩).trans_lt
        (hd y ⟨hy1, hy2.trans_le (min_le_left d q)⟩ (hpq_sub hy_Icc))
  let D : Set M := {t : M | t ∈ Set.Icc p q ∧ ∀ ε > μ, ∃ y ∈ Set.Icc p t, f y < ε}
  have hqD : q ∈ D := ⟨right_mem_Icc.mpr hpq.le, fun ε hμε ↦ by
    have hnot_lb : ε ∉ lowerBounds (f '' Set.Icc p q) := fun hlb ↦
      lt_irrefl μ (hμε.trans_le (hμGLB.2 hlb))
    simp only [lowerBounds, mem_ofPred_eq, not_forall, mem_image] at hnot_lb
    rcases hnot_lb with ⟨_, ⟨y, hy, rfl⟩, hnotle⟩
    exact ⟨y, hy, lt_of_not_ge hnotle⟩⟩
  obtain ⟨v, hvGLB⟩ := exists_isGLB_of_isFiniteUnion (hD_glb p q μ ha₀p hpq hqb₀)
    ⟨q, hqD⟩ ⟨p, fun t ht ↦ ht.1.1⟩
  have hpv : p ≤ v := hvGLB.2 fun t ht ↦ ht.1.1
  have hvq : v ≤ q := hvGLB.1 hqD
  by_cases hvD : v ∈ D
  · have hpv_lt : p < v := lt_of_le_of_ne hpv fun hpveq ↦ by
      subst hpveq
      obtain ⟨y, hy, hfy⟩ := hvD.2 (f p) (hμ_lt p (left_mem_Icc.mpr hpq.le))
      exact lt_irrefl (f p) (le_antisymm hy.2 hy.1 ▸ hfy)
    obtain ⟨u', hu'mem, hu'⟩ := hleft_claim v (hpq_sub ⟨hpv, hvq⟩)
    obtain ⟨x₁, hx₁_lo, hx₁_hi⟩ := exists_between (max_lt hpv_lt hu'mem.2)
    obtain ⟨d₁, hd₁_mem, hd₁⟩ := hu' x₁ ⟨(le_max_right p u').trans_lt hx₁_lo, hx₁_hi⟩
    have hnot_all : ¬ ∀ ε > μ, ∃ y ∈ Set.Icc p d₁, f y < ε := fun hall ↦
      lt_irrefl v ((hvGLB.1 ⟨⟨((le_max_left p u').trans hx₁_lo.le).trans hd₁_mem.1.le,
        hd₁_mem.2.le.trans hvq⟩, hall⟩).trans_lt hd₁_mem.2)
    push Not at hnot_all
    rcases hnot_all with ⟨ε₁, hμε₁, hε₁_le⟩
    obtain ⟨y, hy_pv, hfy⟩ := hvD.2 (min ε₁ (min (f x₁) (f v))) (lt_min hμε₁ (lt_min
      (hμ_lt x₁ ⟨(le_max_left p u').trans hx₁_lo.le, hx₁_hi.le.trans hvq⟩)
      (hμ_lt v ⟨hpv, hvq⟩)))
    rcases le_or_gt y d₁ with hyd₁ | hd₁y
    · exact lt_irrefl (f y) ((hfy.trans_le (min_le_left _ _)).trans_le (hε₁_le y ⟨hy_pv.1, hyd₁⟩))
    · rcases eq_or_lt_of_le hy_pv.2 with rfl | hyv
      · exact lt_irrefl (f y) (hfy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      · exact lt_irrefl (f y) ((hfy.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans
          (hd₁ y ⟨hd₁y, hyv⟩))
  · have hnot_all : ¬ ∀ ε > μ, ∃ y ∈ Set.Icc p v, f y < ε := fun hall ↦ hvD ⟨⟨hpv, hvq⟩, hall⟩
    push Not at hnot_all
    rcases hnot_all with ⟨ε₀, hμε₀, hε₀_le⟩
    obtain ⟨w', hw'mem, hw'⟩ := hright_claim v (hpq_sub ⟨hpv, hvq⟩)
    obtain ⟨x₂, hvx₂, hx₂_hi⟩ := exists_between (lt_min hw'mem.1
      (lt_of_le_of_ne hvq fun hvqeq ↦ hvD (hvqeq ▸ hqD)))
    obtain ⟨c₂, hc₂_mem, hc₂⟩ := hw' x₂ ⟨hvx₂, hx₂_hi.trans_le (min_le_left w' q)⟩
    obtain ⟨c₃, hvc₃, hc₃c₂⟩ := exists_between hc₂_mem.1
    refine lt_irrefl v (hvc₃.trans_le (hvGLB.2 fun t htD ↦ le_of_not_gt fun htc₃ ↦ ?_))
    obtain ⟨y, hy_pt, hfy⟩ := htD.2 (min ε₀ (f x₂))
      (lt_min hμε₀ (hμ_lt x₂ ⟨hpv.trans hvx₂.le, (hx₂_hi.trans_le (min_le_right w' q)).le⟩))
    rcases le_or_gt y v with hyv | hvy
    · exact lt_irrefl (f y) ((hfy.trans_le (min_le_left _ _)).trans_le (hε₀_le y ⟨hy_pt.1, hyv⟩))
    · exact lt_irrefl (f y) ((hfy.trans_le (min_le_right _ _)).trans
        (hc₂ y ⟨hvy, (hy_pt.2.trans_lt htc₃).trans hc₃c₂⟩))

end OrderAbstractHelpers

section SubintervalMonotonicity

variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- **Local-to-global strict increase on open intervals.** If `f` is unary `M`-definable on
`Set.Ioo u₁ v₁` and locally strictly increasing from both sides at every `x ∈ Set.Ioo u₁ v₁`, then
`f` is globally strictly increasing on `Set.Ioo u₁ v₁`. -/
theorem strictMonoOn_Ioo_of_local_lt {f : M → M} {u₁ v₁ : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo u₁ v₁))
    (hleft : ∀ x ∈ Set.Ioo u₁ v₁, ∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo u₁ v₁ → f y < f x)
    (hright : ∀ x ∈ Set.Ioo u₁ v₁, ∃ d > x, ∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo u₁ v₁ → f x < f y) :
    StrictMonoOn f (Set.Ioo u₁ v₁) :=
  rel_on_Ioo_of_local_both (· < ·) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) f hleft hright
    (fun _ hx ↦ exists_isLUB_of_definable₁ (definable₁_C_upper hf hx true))

/-- **Local-to-global strict decrease on open intervals.** If `f` is unary `M`-definable on
`Set.Ioo u₁ v₁` and locally strictly decreasing from both sides at every `x ∈ Set.Ioo u₁ v₁`, then
`f` is globally strictly decreasing on `Set.Ioo u₁ v₁`. -/
theorem strictAntiOn_Ioo_of_local_gt {f : M → M} {u₁ v₁ : M}
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo u₁ v₁))
    (hleft : ∀ x ∈ Set.Ioo u₁ v₁, ∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo u₁ v₁ → f x < f y)
    (hright : ∀ x ∈ Set.Ioo u₁ v₁, ∃ d > x, ∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo u₁ v₁ → f y < f x) :
    StrictAntiOn f (Set.Ioo u₁ v₁) :=
  rel_on_Ioo_of_local_both (fun y₁ y₂ ↦ y₂ < y₁) (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁) f hleft hright
    (fun _ hx ↦ exists_isLUB_of_definable₁ (definable₁_C_upper hf hx false))

/-- **Constant-or-injective subinterval reduction.** Every unary `M`-definable `f` on `Set.Ioo a b`
(`a < b`) is either constant on a nonempty open subinterval or has finite fibers and is injective
on a nonempty open subinterval. -/
theorem exists_const_or_injOn_Ioo_of_isDefinable₁On {f : M → M} {a b : M} (hab : a < b)
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    (∃ a₁ b₁ : M, a ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ b ∧ ∃ c : M, ∀ x ∈ Set.Ioo a₁ b₁, f x = c) ∨
      ((∀ y : M, {x : M | x ∈ Set.Ioo a b ∧ f x = y}.Finite) ∧
        ∃ a₁ b₁ : M, a ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ b ∧ Set.InjOn f (Set.Ioo a₁ b₁)) := by
  classical
  by_cases hinf : ∃ y : M, {x : M | x ∈ Set.Ioo a b ∧ f x = y}.Infinite
  · obtain ⟨y, hy⟩ := hinf
    obtain ⟨a₁, b₁, ha₁b₁, hsub⟩ :=
      (infinite_iff_exists_Ioo_subset_of_definable₁ (hf.fiber (mem_univ y))).mp hy
    have hbounds := (Set.Ioo_subset_Ioo_iff ha₁b₁).mp fun x hx ↦ (hsub hx).1
    exact Or.inl ⟨a₁, b₁, hbounds.1, ha₁b₁, hbounds.2, y, fun x hx ↦ (hsub hx).2⟩
  · push Not at hinf
    refine Or.inr ⟨hinf, ?_⟩
    let S : Set M := {x : M | x ∈ Set.Ioo a b ∧ ∀ z ∈ Set.Ioo a b, f z = f x → x ≤ z}
    have hS_def : (Set.univ : Set M).Definable₁ L S := by
      have h2 := def_imp L
        ((def_Ioo L (α := Unit ⊕ Unit) (fun _ ↦ a) (· (.inr ())) (fun _ ↦ b)).inter
          ((definableFun_extendId hf (g := fun w : Unit ⊕ Unit → M ↦ w (.inr ())))
            |>.ofPred_eq (definableFun_extendId hf (g := fun w ↦ w (.inl ())))))
        (def_le L (· (.inl ())) (· (.inr ())))
      rw [Set.Definable₁]; convert hf.1.inter (def_to₁ L (def_all L h2)) using 1
      ext v
      simp only [S, mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
      exact and_congr_right fun hx ↦ forall_congr' fun z ↦
        ⟨fun h ⟨hz, hfz⟩ ↦ h hz (by rwa [extendId_eq hz, extendId_eq hx] at hfz),
         fun h hz hfz ↦ h ⟨hz, by rwa [extendId_eq hz, extendId_eq hx]⟩⟩
    have hS_inf : S.Infinite := fun hS_fin ↦ Set.Ioo_infinite hab
      ((hS_fin.toFinset.finite_toSet.biUnion fun s _ ↦ hinf (f s)).subset fun x hx ↦ by
        have hFfin := hinf (f x)
        have hFne : hFfin.toFinset.Nonempty := ⟨x, hFfin.mem_toFinset.mpr ⟨hx, rfl⟩⟩
        let s := hFfin.toFinset.min' hFne
        have hs_mem := hFfin.mem_toFinset.mp (Finset.min'_mem _ hFne)
        exact mem_biUnion (hS_fin.mem_toFinset.mpr ⟨hs_mem.1, fun z hz hfz ↦
          Finset.min'_le _ z (hFfin.mem_toFinset.mpr ⟨hz, hfz.trans hs_mem.2⟩)⟩)
          ⟨hx, hs_mem.2.symm⟩)
    have hS_inj : Set.InjOn f S := fun x hx y hy hfxy ↦
      le_antisymm (hx.2 y hy.1 hfxy.symm) (hy.2 x hx.1 hfxy)
    obtain ⟨a₁, b₁, ha₁b₁, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hS_def).mp hS_inf
    have hbounds := (Set.Ioo_subset_Ioo_iff ha₁b₁).mp fun x hx ↦ (hsub hx).1
    exact ⟨a₁, b₁, hbounds.1, ha₁b₁, hbounds.2, hS_inj.mono hsub⟩

private lemma exists_bounded_subinterval_of_injOn {f : M → M} {u₁ v₁ : M} (hu₁v₁ : u₁ < v₁)
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo u₁ v₁)) (hinj : Set.InjOn f (Set.Ioo u₁ v₁)) :
    ∃ a₀ b₀ m₁ m₂ : M, u₁ ≤ a₀ ∧ a₀ < b₀ ∧ b₀ ≤ v₁ ∧ m₁ < m₂ ∧
      ∀ x ∈ Set.Ioo a₀ b₀, m₁ < f x ∧ f x < m₂ := by
  obtain ⟨m₁, m₂, hm₁m₂, hsub_img⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁
    (hf.image hf.1 Subset.rfl)).mp ((Set.Ioo_infinite hu₁v₁).image hinj)
  have hpre_inf : (Set.Ioo u₁ v₁ ∩ f ⁻¹' Set.Ioo m₁ m₂).Infinite := fun hfin ↦
    Set.Ioo_infinite hm₁m₂ ((hfin.image f).subset fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hsub_img hy; exact ⟨x, ⟨hx, hy⟩, rfl⟩)
  obtain ⟨a₀, b₀, ha₀b₀, hsub_pre⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁
    (hf.inter_preimage (definable₁_Ioo (mem_univ m₁) (mem_univ m₂)))).mp hpre_inf
  have hbounds := (Set.Ioo_subset_Ioo_iff ha₀b₀).mp fun x hx ↦ (hsub_pre hx).1
  exact ⟨a₀, b₀, m₁, m₂, hbounds.1, ha₀b₀, hbounds.2, hm₁m₂, fun x hx ↦ (hsub_pre hx).2⟩

private lemma false_of_local_extr_subinterval (rev : Bool) {f : M → M} {a₁ b₁ u₁ v₁ : M}
    (hu₁v₁ : u₁ < v₁) (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a₁ b₁))
    (hinj : Set.InjOn f (Set.Ioo a₁ b₁))
    (hno : ∀ a₂ b₂ : M, a₁ ≤ a₂ → a₂ < b₂ → b₂ ≤ b₁ →
      ¬ StrictMonoOn f (Set.Ioo a₂ b₂) ∧ ¬ StrictAntiOn f (Set.Ioo a₂ b₂))
    (hsub : Set.Ioo u₁ v₁ ⊆ {x : M | x ∈ Set.Ioo a₁ b₁ ∧
      (∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo a₁ b₁ →
        (if !rev then f y < f x else f x < f y)) ∧
      (∃ d > x, ∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo a₁ b₁ →
        (if rev then f x < f y else f y < f x))}) :
    False := by
  have hbnd := (Set.Ioo_subset_Ioo_iff hu₁v₁).mp fun x hx ↦ (hsub hx).1
  obtain ⟨a₀, b₀, m₁, m₂, hu₁a₀, ha₀b₀, hb₀v₁, _, hm_lu⟩ := exists_bounded_subinterval_of_injOn
    hu₁v₁ (hf.mono (definable₁_Ioo (mem_univ u₁) (mem_univ v₁)) fun x hx ↦ (hsub hx).1)
    (hinj.mono fun x hx ↦ (hsub hx).1)
  have ha₁a₀ : a₁ ≤ a₀ := hbnd.1.trans hu₁a₀
  have hb₀b₁ : b₀ ≤ b₁ := hb₀v₁.trans hbnd.2
  have hsub₀ : Set.Ioo a₀ b₀ ⊆ Set.Ioo u₁ v₁ :=
    fun x hx ↦ ⟨hu₁a₀.trans_lt hx.1, hx.2.trans_le hb₀v₁⟩
  have hf₀ := hf.mono (definable₁_Ioo (mem_univ a₀) (mem_univ b₀)) fun x hx ↦ (hsub (hsub₀ hx)).1
  cases rev
  · exact not_local_max_everywhere_on_Ioo (M := M) (N := M) f m₁ ha₀b₀
      (hinj.mono fun x hx ↦ (hsub (hsub₀ hx)).1) (fun x hx ↦ (hm_lu x hx).1)
      (fun x hx ↦ let ⟨⟨c, hcx, hc⟩, ⟨d, hxd, hd⟩⟩ := (hsub (hsub₀ hx)).2
        ⟨⟨c, hcx, fun y hy hyI ↦ hc y hy (hsub (hsub₀ hyI)).1⟩,
          ⟨d, hxd, fun y hy hyI ↦ hd y hy (hsub (hsub₀ hyI)).1⟩⟩)
      (fun u w ha₀u huw hwb₀ ↦ (hno u w (ha₁a₀.trans ha₀u) huw (hwb₀.trans hb₀b₁)).1)
      (fun u w ha₀u huw hwb₀ ↦ (hno u w (ha₁a₀.trans ha₀u) huw (hwb₀.trans hb₀b₁)).2)
      (fun x _ ↦ (hf₀.definable₁_setOf_lt
        (isDefinable₁On_const hf₀.1 (mem_univ (f x)))).isFiniteUnionOfPointsAndIntervals)
      (fun v hv ↦ (definable₁_Q_side false false hf₀ hv).isFiniteUnionOfPointsAndIntervals)
      (fun v hv ↦ (definable₁_Q_side true false hf₀ hv).isFiniteUnionOfPointsAndIntervals)
      (fun u' v hu'1 _ hv2 ↦
        (definable₁_A_sub hf₀ hu'1 hv2.le true false).isFiniteUnionOfPointsAndIntervals)
      (fun v w' hv1 _ hw'2 ↦
        (definable₁_A_sub hf₀ hv1.le hw'2 false false).isFiniteUnionOfPointsAndIntervals)
      (fun x₀ v hx₀1 _ hv2 ↦ (definable₁_upperBounds_of
        ((isDefinable₁On_const (definable₁_Ioo (mem_univ x₀) (mem_univ v)) (mem_univ (f x₀)))
          |>.definable₁_setOf_lt (hf₀.mono (definable₁_Ioo (mem_univ x₀) (mem_univ v))
            fun z hz ↦ ⟨hx₀1.trans hz.1, hz.2.trans hv2⟩))).isFiniteUnionOfPointsAndIntervals)
      (fun v x₀ hv1 _ hx₀2 ↦ (definable₁_lowerBounds_of
        ((isDefinable₁On_const (definable₁_Ioo (mem_univ v) (mem_univ x₀)) (mem_univ (f x₀)))
          |>.definable₁_setOf_lt (hf₀.mono (definable₁_Ioo (mem_univ v) (mem_univ x₀))
            fun z hz ↦ ⟨hv1.trans hz.1, hz.2.trans hx₀2⟩))).isFiniteUnionOfPointsAndIntervals)
      (fun p q ha₀p _ hqb₀ ↦ (definable₁_lowerBounds_of
        (hf₀.image (definable₁_Icc (mem_univ p) (mem_univ q))
          fun z hz ↦ ⟨ha₀p.trans_le hz.1, hz.2.trans_lt hqb₀⟩)).isFiniteUnionOfPointsAndIntervals)
      (fun p q μ ha₀p _ hqb₀ ↦ (definable₁_lowerBounds_of
        (definable₁_D_set hf₀ ha₀p hqb₀ μ false)).isFiniteUnionOfPointsAndIntervals)
  · let g : M → Mᵒᵈ := fun x ↦ OrderDual.toDual (f x)
    refine not_local_max_everywhere_on_Ioo (M := M) (N := Mᵒᵈ) g (OrderDual.toDual m₂) ha₀b₀
      (fun x hx y hy hxy ↦ hinj (hsub (hsub₀ hx)).1 (hsub (hsub₀ hy)).1
        (OrderDual.toDual.injective hxy)) (fun x hx ↦ (hm_lu x hx).2)
      (fun x hx ↦ let ⟨⟨c, hcx, hc⟩, ⟨d, hxd, hd⟩⟩ := (hsub (hsub₀ hx)).2
        ⟨⟨c, hcx, fun y hy hyI ↦ hc y hy (hsub (hsub₀ hyI)).1⟩,
          ⟨d, hxd, fun y hy hyI ↦ hd y hy (hsub (hsub₀ hyI)).1⟩⟩)
      (fun u w ha₀u huw hwb₀ hmono ↦ (hno u w (ha₁a₀.trans ha₀u) huw (hwb₀.trans hb₀b₁)).2
        fun x hx y hy hxy ↦ hmono hx hy hxy)
      (fun u w ha₀u huw hwb₀ hanti ↦ (hno u w (ha₁a₀.trans ha₀u) huw (hwb₀.trans hb₀b₁)).1
        fun x hx y hy hxy ↦ hanti hx hy hxy)
      (fun x _ ↦ ((isDefinable₁On_const hf₀.1 (mem_univ (f x))).definable₁_setOf_lt
        hf₀).isFiniteUnionOfPointsAndIntervals)
      (fun v hv ↦ (definable₁_Q_side false true hf₀ hv).isFiniteUnionOfPointsAndIntervals)
      (fun v hv ↦ (definable₁_Q_side true true hf₀ hv).isFiniteUnionOfPointsAndIntervals)
      (fun u' v hu'1 _ hv2 ↦
        (definable₁_A_sub hf₀ hu'1 hv2.le true true).isFiniteUnionOfPointsAndIntervals)
      (fun v w' hv1 _ hw'2 ↦
        (definable₁_A_sub hf₀ hv1.le hw'2 false true).isFiniteUnionOfPointsAndIntervals)
      (fun x₀ v hx₀1 _ hv2 ↦ (definable₁_upperBounds_of
        ((hf₀.mono (definable₁_Ioo (mem_univ x₀) (mem_univ v))
            fun z hz ↦ ⟨hx₀1.trans hz.1, hz.2.trans hv2⟩)
          |>.definable₁_setOf_lt (isDefinable₁On_const
            (definable₁_Ioo (mem_univ x₀) (mem_univ v))
            (mem_univ (f x₀))))).isFiniteUnionOfPointsAndIntervals)
      (fun v x₀ hv1 _ hx₀2 ↦ (definable₁_lowerBounds_of
        ((hf₀.mono (definable₁_Ioo (mem_univ v) (mem_univ x₀))
            fun z hz ↦ ⟨hv1.trans hz.1, hz.2.trans hx₀2⟩)
          |>.definable₁_setOf_lt (isDefinable₁On_const
            (definable₁_Ioo (mem_univ v) (mem_univ x₀))
            (mem_univ (f x₀))))).isFiniteUnionOfPointsAndIntervals)
      (fun p q ha₀p _ hqb₀ ↦ by
        have himg_pq := hf₀.image (definable₁_Icc (mem_univ p) (mem_univ q))
          fun z hz ↦ ⟨ha₀p.trans_le hz.1, hz.2.trans_lt hqb₀⟩
        convert (definable₁_upperBounds_of himg_pq).isFiniteUnionOfPointsAndIntervals
          |>.ofDual_preimage using 1
        ext w; simp only [lowerBounds, upperBounds, mem_ofPred_eq, mem_image, mem_preimage, g]
        exact ⟨fun h z ⟨x, hx, hfx⟩ ↦ hfx ▸ @h (OrderDual.toDual (f x)) ⟨x, hx, rfl⟩,
          fun h z ⟨x, hx, hzx⟩ ↦ hzx ▸ @h (f x) ⟨x, hx, rfl⟩⟩)
      (fun p q μ ha₀p _ hqb₀ ↦ (definable₁_lowerBounds_of
        (definable₁_D_set hf₀ ha₀p hqb₀ (OrderDual.ofDual μ) true))
          |>.isFiniteUnionOfPointsAndIntervals)

/-- **Strict monotonicity on a subinterval from injectivity.** Any injective unary `M`-definable
function on `Set.Ioo a₁ b₁` (`a₁ < b₁`) is strictly monotone or antitone on a nonempty open
subinterval. -/
theorem exists_Ioo_subset_strictMonoOn_or_strictAntiOn {f : M → M} {a₁ b₁ : M} (ha₁b₁ : a₁ < b₁)
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a₁ b₁))
    (hinj : Set.InjOn f (Set.Ioo a₁ b₁)) :
    ∃ a₂ b₂ : M, a₁ ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ b₁ ∧
      (StrictMonoOn f (Set.Ioo a₂ b₂) ∨ StrictAntiOn f (Set.Ioo a₂ b₂)) := by
  by_contra! hno
  let B : Bool → Bool → Set M := fun l r ↦ {x : M | x ∈ Set.Ioo a₁ b₁ ∧
    (∃ c < x, ∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo a₁ b₁ → (if l then f y < f x else f x < f y)) ∧
    (∃ d > x, ∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo a₁ b₁ → (if r then f x < f y else f y < f x))}
  have hcov : Set.Ioo a₁ b₁ ⊆ B true true ∪ B false false ∪ B false true ∪ B true false := by
    intro x hx
    have hfx := isDefinable₁On_const hf.1 (mem_univ (f x))
    obtain ⟨c, hcmem, hLcases⟩ := (hf.definable₁_setOf_lt hfx)
      |>.isFiniteUnionOfPointsAndIntervals.exists_Ico_subset_or_disjoint_Ioo hx.1
    obtain ⟨d, hdmem, hRcases⟩ := (hfx.definable₁_setOf_lt hf)
      |>.isFiniteUnionOfPointsAndIntervals.exists_Ioc_subset_or_disjoint_Ioo hx.2
    have hL : (∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo a₁ b₁ → f y < f x) ∨
        (∀ y ∈ Set.Ioo c x, y ∈ Set.Ioo a₁ b₁ → f x < f y) := by
      rcases hLcases with hsub | hdisj
      · exact Or.inl fun y hy _ ↦ (hsub hy).2
      · refine Or.inr fun y hy hyI ↦ ?_
        rcases lt_trichotomy (f y) (f x) with hlt | heq | hgt
        exacts [False.elim (Set.disjoint_left.mp hdisj hy ⟨hyI, hlt⟩),
          False.elim (hy.2.ne (hinj hyI hx heq)), hgt]
    have hR : (∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo a₁ b₁ → f x < f y) ∨
        (∀ y ∈ Set.Ioo x d, y ∈ Set.Ioo a₁ b₁ → f y < f x) := by
      rcases hRcases with hsub | hdisj
      · exact Or.inl fun y hy _ ↦ (hsub hy).2
      · refine Or.inr fun y hy hyI ↦ ?_
        rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
        exacts [False.elim (Set.disjoint_left.mp hdisj hy ⟨hyI, hlt⟩),
          False.elim (hy.1.ne (hinj hx hyI heq)), hgt]
    rcases hL with hL1 | hL2 <;> rcases hR with hR1 | hR2
    exacts [Or.inl (Or.inl (Or.inl ⟨hx, ⟨c, hcmem.2, hL1⟩, ⟨d, hdmem.1, hR1⟩⟩)),
      Or.inr ⟨hx, ⟨c, hcmem.2, hL1⟩, ⟨d, hdmem.1, hR2⟩⟩,
      Or.inl (Or.inr ⟨hx, ⟨c, hcmem.2, hL2⟩, ⟨d, hdmem.1, hR1⟩⟩),
      Or.inl (Or.inl (Or.inr ⟨hx, ⟨c, hcmem.2, hL2⟩, ⟨d, hdmem.1, hR2⟩⟩))]
  have hnot_fin : (B true true).Infinite ∨ (B false false).Infinite ∨
      (B false true).Infinite ∨ (B true false).Infinite := by
    by_contra! hfin
    exact Set.Ioo_infinite ha₁b₁
      ((((hfin.1.union hfin.2.1).union hfin.2.2.1).union hfin.2.2.2).subset hcov)
  rcases hnot_fin with hinf | hinf | hinf | hinf
  · obtain ⟨u₁, v₁, hu₁v₁, hsub⟩ :=
      (infinite_iff_exists_Ioo_subset_of_definable₁ (definable₁_localMonoGerm true true hf)).mp hinf
    have hbnd := (Set.Ioo_subset_Ioo_iff hu₁v₁).mp fun x hx ↦ (hsub hx).1
    have hf_sub := hf.mono (definable₁_Ioo (mem_univ u₁) (mem_univ v₁)) fun x hx ↦ (hsub hx).1
    exact (hno u₁ v₁ hbnd.1 hu₁v₁ hbnd.2).1 <| strictMonoOn_Ioo_of_local_lt hf_sub
      (fun x hx ↦ let ⟨c, hcx, hc⟩ := (hsub hx).2.1; ⟨c, hcx, fun y hy hyI ↦ hc y hy (hsub hyI).1⟩)
      (fun x hx ↦ let ⟨d, hxd, hd⟩ := (hsub hx).2.2; ⟨d, hxd, fun y hy hyI ↦ hd y hy (hsub hyI).1⟩)
  · obtain ⟨u₁, v₁, hu₁v₁, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁
      (definable₁_localMonoGerm false false hf)).mp hinf
    have hbnd := (Set.Ioo_subset_Ioo_iff hu₁v₁).mp fun x hx ↦ (hsub hx).1
    have hf_sub := hf.mono (definable₁_Ioo (mem_univ u₁) (mem_univ v₁)) fun x hx ↦ (hsub hx).1
    exact (hno u₁ v₁ hbnd.1 hu₁v₁ hbnd.2).2 <| strictAntiOn_Ioo_of_local_gt hf_sub
      (fun x hx ↦ let ⟨c, hcx, hc⟩ := (hsub hx).2.1; ⟨c, hcx, fun y hy hyI ↦ hc y hy (hsub hyI).1⟩)
      (fun x hx ↦ let ⟨d, hxd, hd⟩ := (hsub hx).2.2; ⟨d, hxd, fun y hy hyI ↦ hd y hy (hsub hyI).1⟩)
  · have hdef := definable₁_localMonoGerm false true hf
    obtain ⟨u₁, v₁, hu₁v₁, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hdef).mp hinf
    exact false_of_local_extr_subinterval true hu₁v₁ hf hinj hno hsub
  · have hdef := definable₁_localMonoGerm true false hf
    obtain ⟨u₁, v₁, hu₁v₁, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hdef).mp hinf
    exact false_of_local_extr_subinterval false hu₁v₁ hf hinj hno hsub

/-- Every unary `M`-definable function on `Set.Ioo a b` (`a < b`) admits a nonempty open
subinterval `Set.Ioo u v ⊆ Set.Ioo a b` on which it has a strict monotonicity regime. -/
theorem exists_Ioo_subset_hasStrictMonotonicityRegimeOn {f : M → M} {a b : M} (hab : a < b)
    (hf : L.IsDefinable₁On Set.univ f (Set.Ioo a b)) :
    ∃ u v : M, a ≤ u ∧ u < v ∧ v ≤ b ∧ Set.HasStrictMonotonicityRegimeOn f (Set.Ioo u v) := by
  rcases exists_const_or_injOn_Ioo_of_isDefinable₁On hab hf with
    ⟨a₁, b₁, haa₁, ha₁b₁, hb₁b, c, hc⟩ | ⟨_, a₁, b₁, haa₁, ha₁b₁, hb₁b, hinj⟩
  · exact ⟨a₁, b₁, haa₁, ha₁b₁, hb₁b, .const c hc⟩
  · obtain ⟨u, v, ha₁u, huv, hvb₁, hmono | hanti⟩ := exists_Ioo_subset_strictMonoOn_or_strictAntiOn
      ha₁b₁ (hf.mono (definable₁_Ioo (mem_univ a₁) (mem_univ b₁))
        fun x hx ↦ ⟨haa₁.trans_lt hx.1, hx.2.trans_le hb₁b⟩)
      hinj
    exacts [⟨u, v, haa₁.trans ha₁u, huv, hvb₁.trans hb₁b, .strictMonoOn hmono⟩,
      ⟨u, v, haa₁.trans ha₁u, huv, hvb₁.trans hb₁b, .strictAntiOn hanti⟩]

end SubintervalMonotonicity

end FirstOrder.Language
