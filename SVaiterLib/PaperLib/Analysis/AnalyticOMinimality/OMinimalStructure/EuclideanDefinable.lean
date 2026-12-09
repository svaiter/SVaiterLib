/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/EuclideanDefinable.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/EuclideanDefinable.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic

/-!
# Euclidean O-Minimal Definability

Develops o-minimal definability for sets, scalar functions, and maps on canonical Euclidean space
`EuclideanSpace ℝ (Fin n)` over `Real.OMinimalStructure`, together with reusable tuple-splitting,
graph, and fiber-infimum API for `Real.OMinimalStructure.IsDefinableFun` and
`Real.OMinimalStructure.IsDefinableMap`, Euclidean Skolem selection, unique-witness definability,
and positive/negative non-vacuity witnesses under standard Lean axioms.

## Main declarations

- `Real.OMinimalStructure.IsDefinableFun.sum_fin`,
  `Real.OMinimalStructure.IsDefinableMap.splitLeft`,
  `Real.OMinimalStructure.IsDefinableMap.splitRight`,
  `Real.OMinimalStructure.IsDefinableMap.append`,
  `Real.OMinimalStructure.isDefinableMap_iff_graph`,
  `Real.OMinimalStructure.IsDefinableFun.sInf_snoc`: finite-sum, tuple-splitting, graph, and
  parameterized infimum helpers.
- `Real.OMinimalStructure.IsDefinableEuclidean`,
  `Real.OMinimalStructure.IsDefinableEuclideanFun`,
  `Real.OMinimalStructure.IsDefinableEuclideanMap`: Euclidean definability predicates with `_def`,
  `_iff`, `_iff_coord`, and `_iff_graph` characterizations.
- `Real.OMinimalStructure.IsDefinableEuclidean.*`,
  `Real.OMinimalStructure.IsDefinableEuclideanFun.*`,
  `Real.OMinimalStructure.IsDefinableEuclideanMap.*`: Boolean, topological, metric (`norm`,
  `dist`, `dist_const`, `infDist`, `ball`, `closedBall`, `sphere`), algebraic, compositional,
  image/preimage, and inverse (`inv_of_bijOn`) closure properties.
- `Real.OMinimalStructure.exists_definableEuclideanMap_skolem`,
  `Real.OMinimalStructure.isDefinableEuclideanMap_of_unique_witness`: Euclidean Skolem selection
  and unique-witness map definability.
- `Real.OMinimalStructure.exists_isDefinableEuclidean_sphere`,
  `Real.OMinimalStructure.not_isDefinableEuclidean_intCast`,
  `Real.OMinimalStructure.not_isDefinableEuclideanFun_sin`: concrete positive and negative
  Euclidean definability witnesses.
-/

public section

open Set

namespace Real

namespace OMinimalStructure

/-! ### Tuple, Graph, and Fiber Infimum Helpers -/

/-- A finite `Fin k`-indexed sum of definable functions on `U` is definable on `U`. -/
theorem IsDefinableFun.sum_fin {D : OMinimalStructure} {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU : D.IsDefinable U) {F : Fin k → (Fin n → ℝ) → ℝ}
    (hF : ∀ i : Fin k, D.IsDefinableFun U (F i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i : Fin k, F i x) := by
  induction k with
  | zero => exact (IsDefinableFun.const hU 0).congr fun _ _ ↦ by simp
  | succ k ih =>
    exact ((ih fun i ↦ hF i.castSucc).add (hF (Fin.last k))).congr fun x _ ↦
      (Fin.sum_univ_castSucc (fun i ↦ F i x)).symm

/-- The left coordinate projection `splitLeft` is definable on any definable set `U`. -/
theorem IsDefinableMap.splitLeft {D : OMinimalStructure} {p n : ℕ}
    {U : Set (Fin (p + n) → ℝ)} (hU : D.IsDefinable U) :
    D.IsDefinableMap U (splitLeft (p := p) (n := n)) :=
  ⟨hU, fun i ↦ IsDefinableFun.proj hU (Fin.castAdd n i)⟩

/-- The right coordinate projection `splitRight` is definable on any definable set `U`. -/
theorem IsDefinableMap.splitRight {D : OMinimalStructure} {p n : ℕ}
    {U : Set (Fin (p + n) → ℝ)} (hU : D.IsDefinable U) :
    D.IsDefinableMap U (splitRight (p := p) (n := n)) :=
  ⟨hU, fun j ↦ IsDefinableFun.proj hU (Fin.natAdd p j)⟩

/-- Tuple concatenation `z ↦ Fin.append (f z) (g z)` of two definable maps on `U` is definable on
`U`. -/
theorem IsDefinableMap.append {D : OMinimalStructure} {d p n : ℕ}
    {U : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin p → ℝ)} {g : (Fin d → ℝ) → (Fin n → ℝ)}
    (hf : D.IsDefinableMap U f) (hg : D.IsDefinableMap U g) :
    D.IsDefinableMap U (fun z ↦ Fin.append (f z) (g z)) :=
  ⟨hf.1, fun k ↦ Fin.addCases
    (fun i ↦ (hf.2 i).congr fun z _ ↦ (Fin.append_left (f z) (g z) i).symm)
    (fun j ↦ (hg.2 j).congr fun z _ ↦ (Fin.append_right (f z) (g z) j).symm) k⟩

/-- A map `f : (Fin n → ℝ) → (Fin k → ℝ)` is definable on `U` in `D` if and only if its graph
over `U` is definable in `D`. -/
theorem isDefinableMap_iff_graph {D : OMinimalStructure} {n k : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin k → ℝ)} :
    D.IsDefinableMap U f ↔
      D.IsDefinable {z : Fin (n + k) → ℝ | splitLeft z ∈ U ∧ splitRight z = f (splitLeft z)} := by
  refine ⟨IsDefinable.graph_map, fun hG ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · refine hG.exists_append.of_eq (Set.ext fun x ↦ ?_)
    simp only [mem_ofPred_eq, splitLeft_append, splitRight_append]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, hx, rfl⟩⟩
  · have huniv := IsDefinable.univ D ((n + 1) + k)
    have hinitL : D.IsDefinableMap Set.univ
        (fun w : Fin ((n + 1) + k) → ℝ ↦ Fin.init (splitLeft w)) :=
      ⟨huniv, fun i ↦ IsDefinableFun.proj huniv (Fin.castAdd k i.castSucc)⟩
    have hmap := IsDefinableMap.append hinitL (IsDefinableMap.splitRight huniv)
    have h2 : D.IsDefinable {w : Fin ((n + 1) + k) → ℝ |
        splitLeft w (Fin.last n) = splitRight w j} :=
      IsDefinable.eq_coord D (Fin.castAdd k (Fin.last n)) (Fin.natAdd (n + 1) j)
    refine ((hG.preimage_map hmap).inter h2).exists_append.of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, splitLeft_append,
      splitRight_append]
    exact ⟨fun ⟨y, ⟨hzU, hy⟩, hzj⟩ ↦ ⟨hzU, hzj.trans (congrFun hy j)⟩,
      fun ⟨hzU, hzj⟩ ↦ ⟨f (Fin.init z), ⟨hzU, rfl⟩, hzj⟩⟩

/-- Fiberwise infimum `w ↦ sInf {v : ℝ | Fin.snoc w v ∈ G}` of a definable relation `G` is
definable on `W` whenever each fiber over `w ∈ W` is nonempty and bounded below. -/
theorem IsDefinableFun.sInf_snoc {D : OMinimalStructure} {p : ℕ}
    {W : Set (Fin p → ℝ)} {G : Set (Fin (p + 1) → ℝ)}
    (hW : D.IsDefinable W) (hG : D.IsDefinable G)
    (hne : ∀ w ∈ W, ({v : ℝ | Fin.snoc w v ∈ G}).Nonempty)
    (hbdd : ∀ w ∈ W, BddBelow {v : ℝ | Fin.snoc w v ∈ G}) :
    D.IsDefinableFun W (fun w ↦ sInf {v : ℝ | Fin.snoc w v ∈ G}) := by
  have hu1 := IsDefinable.univ D ((p + 1) + 1)
  have hΦ₁ : D.IsDefinableMap Set.univ
      (fun q : Fin ((p + 1) + 1) → ℝ ↦ Fin.snoc (Fin.init (Fin.init q)) (q (Fin.last (p + 1)))) :=
    ⟨hu1, fun k ↦ Fin.lastCases
      ((IsDefinableFun.proj hu1 (Fin.last (p + 1))).congr fun q _ ↦
        (Fin.snoc_last (α := fun _ ↦ ℝ) (q (Fin.last (p + 1))) (Fin.init (Fin.init q))).symm)
      (fun i ↦ (IsDefinableFun.proj hu1 i.castSucc.castSucc).congr fun q _ ↦
        (Fin.snoc_castSucc (α := fun _ ↦ ℝ)
          (q (Fin.last (p + 1))) (Fin.init (Fin.init q)) i).symm)
      k⟩
  have hlb : D.IsDefinable {u : Fin (p + 1) → ℝ |
      ∀ v : ℝ, Fin.snoc (Fin.init u) v ∈ G → u (Fin.last p) ≤ v} := by
    refine (((hG.preimage_map hΦ₁).compl).union
      (IsDefinable.le_coord D (Fin.last p).castSucc (Fin.last (p + 1)))).forall_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_univ, true_and, Fin.init_snoc,
      Fin.snoc_last, Fin.snoc_castSucc, or_iff_not_imp_left, not_not]
  have hu2 := IsDefinable.univ D (((p + 1) + 1) + 1)
  have hΦ₂ : D.IsDefinableMap Set.univ (fun q : Fin (((p + 1) + 1) + 1) → ℝ ↦
      Fin.snoc (Fin.init (Fin.init (Fin.init q))) (q (Fin.last ((p + 1) + 1)))) :=
    ⟨hu2, fun k ↦ Fin.lastCases
      ((IsDefinableFun.proj hu2 (Fin.last ((p + 1) + 1))).congr fun q _ ↦
        (Fin.snoc_last (α := fun _ ↦ ℝ) (q (Fin.last ((p + 1) + 1)))
          (Fin.init (Fin.init (Fin.init q)))).symm)
      (fun i ↦ (IsDefinableFun.proj hu2 i.castSucc.castSucc.castSucc).congr fun q _ ↦
        (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (q (Fin.last ((p + 1) + 1)))
          (Fin.init (Fin.init (Fin.init q))) i).symm) k⟩
  have hub_ex : D.IsDefinable {q : Fin ((p + 1) + 1) → ℝ |
      ∃ v : ℝ, Fin.snoc (Fin.init (Fin.init q)) v ∈ G ∧ v < q (Fin.last (p + 1))} := by
    refine ((hG.preimage_map hΦ₂).inter
      (IsDefinable.lt_coord D (Fin.last ((p + 1) + 1))
        (Fin.last (p + 1)).castSucc)).exists_snoc.of_eq (Set.ext fun q ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc]
  have hub : D.IsDefinable {u : Fin (p + 1) → ℝ |
      ∀ s : ℝ, u (Fin.last p) < s → ∃ v : ℝ, Fin.snoc (Fin.init u) v ∈ G ∧ v < s} := by
    refine (((IsDefinable.lt_coord D (Fin.last p).castSucc (Fin.last (p + 1))).compl).union
      hub_ex).forall_snoc.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc, or_iff_not_imp_left, not_not]
  rw [isDefinableFun_iff]
  refine ((hW.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine and_congr_right fun hwW ↦ ?_
  refine ⟨fun ⟨hle, hlt⟩ ↦ le_antisymm (le_csInf (hne _ hwW) hle) ?_, fun hr ↦ hr ▸ ⟨?_, ?_⟩⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, hvS, hvs⟩ := hlt (u (Fin.last p) + ε) (by linarith)
    exact (csInf_le (hbdd _ hwW) hvS).trans hvs.le
  · exact fun v hv ↦ csInf_le (hbdd _ hwW) hv
  · exact fun s hs ↦ (csInf_lt_iff (hbdd _ hwW) (hne _ hwW)).mp hs

/-! ### Euclidean Definability Predicates and Characterizations -/

/-- A subset `A` of `EuclideanSpace ℝ (Fin n)` is definable in `D` if its preimage in `Fin n → ℝ`
under `WithLp.toLp 2` is `D`-definable. -/
def IsDefinableEuclidean (D : OMinimalStructure) {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A}

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableEuclidean`. -/
lemma isDefinableEuclidean_def (D : OMinimalStructure) {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    D.IsDefinableEuclidean A = D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} := by rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableEuclidean`. -/
@[simp, grind =] lemma isDefinableEuclidean_iff {D : OMinimalStructure} {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    D.IsDefinableEuclidean A ↔ D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} := Iff.rfl

/-- A scalar function `f : EuclideanSpace ℝ (Fin n) → ℝ` is definable on `A` in `D` if its
pullback to `Fin n → ℝ` via `WithLp.toLp 2` is `D`-definable on `{x | WithLp.toLp 2 x ∈ A}`. -/
def IsDefinableEuclideanFun (D : OMinimalStructure) {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  D.IsDefinableFun {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} (fun x ↦ f (WithLp.toLp 2 x))

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableEuclideanFun`. -/
lemma isDefinableEuclideanFun_def (D : OMinimalStructure) {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.IsDefinableEuclideanFun A f =
      D.IsDefinableFun {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} (fun x ↦ f (WithLp.toLp 2 x)) := by
  rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableEuclideanFun`. -/
@[simp, grind =] lemma isDefinableEuclideanFun_iff {D : OMinimalStructure} {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    D.IsDefinableEuclideanFun A f ↔
      D.IsDefinableFun {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A} (fun x ↦ f (WithLp.toLp 2 x)) :=
  Iff.rfl

/-- A map `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` is definable on `A` in `D` if
its coordinate map `(Fin n → ℝ) → (Fin k → ℝ)` is `D`-definable on `{x | WithLp.toLp 2 x ∈ A}`. -/
def IsDefinableEuclideanMap (D : OMinimalStructure) {n k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) : Prop :=
  D.IsDefinableMap {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A}
    (fun x ↦ WithLp.ofLp (f (WithLp.toLp 2 x)))

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableEuclideanMap`. -/
lemma isDefinableEuclideanMap_def (D : OMinimalStructure) {n k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) :
    D.IsDefinableEuclideanMap A f =
      D.IsDefinableMap {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A}
        (fun x ↦ WithLp.ofLp (f (WithLp.toLp 2 x))) := by rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableEuclideanMap`. -/
@[simp, grind =] lemma isDefinableEuclideanMap_iff {D : OMinimalStructure} {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} :
    D.IsDefinableEuclideanMap A f ↔
      D.IsDefinableMap {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A}
        (fun x ↦ WithLp.ofLp (f (WithLp.toLp 2 x))) := Iff.rfl

/-- Coordinatewise characterization of `Real.OMinimalStructure.IsDefinableEuclideanMap`. -/
lemma isDefinableEuclideanMap_iff_coord {D : OMinimalStructure} {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} :
    D.IsDefinableEuclideanMap A f ↔
      D.IsDefinableEuclidean A ∧ ∀ i : Fin k, D.IsDefinableEuclideanFun A (fun x ↦ f x i) :=
  isDefinableMap_iff

/-- Graph characterization of `Real.OMinimalStructure.IsDefinableEuclideanMap`. -/
lemma isDefinableEuclideanMap_iff_graph {D : OMinimalStructure} {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} :
    D.IsDefinableEuclideanMap A f ↔
      D.IsDefinable {z : Fin (n + k) → ℝ |
        WithLp.toLp 2 (splitLeft z) ∈ A ∧
        WithLp.toLp 2 (splitRight z) = f (WithLp.toLp 2 (splitLeft z))} := by
  rw [isDefinableEuclideanMap_iff, isDefinableMap_iff_graph]
  refine iff_of_eq (congrArg D.IsDefinable (Set.ext fun z ↦ and_congr_right fun _ ↦ ?_))
  exact ⟨fun h ↦ congrArg (WithLp.toLp 2) h, fun h ↦ congrArg WithLp.ofLp h⟩

/-! ### Closure Properties for Euclidean Definability -/

namespace IsDefinableEuclidean

variable {D : OMinimalStructure} {n k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}

/-- The empty subset of `EuclideanSpace ℝ (Fin n)` is definable in `D`. -/
theorem empty (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableEuclidean (∅ : Set (EuclideanSpace ℝ (Fin n))) := IsDefinable.empty D n

/-- The whole space `Set.univ` in `EuclideanSpace ℝ (Fin n)` is definable in `D`. -/
theorem univ (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableEuclidean (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := IsDefinable.univ D n

/-- The complement of a Euclidean definable set is definable in `D`. -/
theorem compl (hA : D.IsDefinableEuclidean A) : D.IsDefinableEuclidean Aᶜ := IsDefinable.compl hA

/-- The union of two Euclidean definable sets is definable in `D`. -/
theorem union (hA : D.IsDefinableEuclidean A) (hB : D.IsDefinableEuclidean B) :
    D.IsDefinableEuclidean (A ∪ B) := IsDefinable.union hA hB

/-- The intersection of two Euclidean definable sets is definable in `D`. -/
theorem inter (hA : D.IsDefinableEuclidean A) (hB : D.IsDefinableEuclidean B) :
    D.IsDefinableEuclidean (A ∩ B) := IsDefinable.inter hA hB

/-- The set difference of two Euclidean definable sets is definable in `D`. -/
theorem sdiff (hA : D.IsDefinableEuclidean A) (hB : D.IsDefinableEuclidean B) :
    D.IsDefinableEuclidean (A \ B) := IsDefinable.sdiff hA hB

/-- Transport of Euclidean definability across set equality. -/
theorem of_eq (hA : D.IsDefinableEuclidean A) (h : A = B) : D.IsDefinableEuclidean B := h ▸ hA

/-- The Euclidean closure of a definable set is definable in `D`. -/
theorem closure (hA : D.IsDefinableEuclidean A) : D.IsDefinableEuclidean (_root_.closure A) := by
  let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) := (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm
  exact (IsDefinable.closure hA).of_eq (e.preimage_closure A).symm

/-- The Euclidean interior of a definable set is definable in `D`. -/
theorem interior (hA : D.IsDefinableEuclidean A) :
    D.IsDefinableEuclidean (_root_.interior A) := by
  let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) := (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm
  exact (IsDefinable.interior hA).of_eq (e.preimage_interior A).symm

/-- The Euclidean frontier of a definable set is definable in `D`. -/
theorem frontier (hA : D.IsDefinableEuclidean A) : D.IsDefinableEuclidean (_root_.frontier A) :=
  hA.closure.sdiff hA.interior

/-- Every singleton `{x₀}` in `EuclideanSpace ℝ (Fin n)` is definable in `D`. -/
theorem singleton (D : OMinimalStructure) (x₀ : EuclideanSpace ℝ (Fin n)) :
    D.IsDefinableEuclidean ({x₀} : Set (EuclideanSpace ℝ (Fin n))) := by
  refine (IsDefinable.iInter_fin fun i : Fin n ↦ IsDefinable.coord_eq_const D i (x₀ i)).of_eq ?_
  ext x; simp only [mem_iInter, mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ congrArg (fun z ↦ z i) h⟩

/-- Strict comparison locus `{x ∈ A | f x < g x}` for Euclidean definable functions. -/
theorem lt_fun {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclidean {x ∈ A | f x < g x} := IsDefinable.lt_fun hf hg

/-- Non-strict comparison locus `{x ∈ A | f x ≤ g x}` for Euclidean definable functions. -/
theorem le_fun {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclidean {x ∈ A | f x ≤ g x} := IsDefinable.le_fun hf hg

/-- Equality locus `{x ∈ A | f x = g x}` for Euclidean definable functions. -/
theorem eq_fun {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclidean {x ∈ A | f x = g x} := IsDefinable.eq_fun hf hg

/-- Preimage `{x ∈ A | f x ∈ B'}` of a definable set under a definable Euclidean map. -/
theorem preimage {B' : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hf : D.IsDefinableEuclideanMap A f) (hB : D.IsDefinableEuclidean B') :
    D.IsDefinableEuclidean {x ∈ A | f x ∈ B'} :=
  (IsDefinable.preimage_map hf hB).of_eq (Set.ext fun x ↦ by simp)

/-- Image `f '' A` of a definable subset `A ⊆ U` under a definable Euclidean map `f` on `U`. -/
theorem image {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hf : D.IsDefinableEuclideanMap U f) (hA : D.IsDefinableEuclidean A) (hAU : A ⊆ U) :
    D.IsDefinableEuclidean (f '' A) := by
  refine (IsDefinable.image_map hf hA fun x hx ↦ hAU hx).of_eq (Set.ext fun y ↦ ?_)
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨WithLp.toLp 2 x, hx, congrArg (WithLp.toLp 2) hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x.ofLp, hx, congrArg WithLp.ofLp hxy⟩⟩

end IsDefinableEuclidean

namespace IsDefinableEuclideanFun

variable {D : OMinimalStructure} {n k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The domain of a Euclidean definable function is definable in `D`. -/
theorem definable_domain (hf : D.IsDefinableEuclideanFun A f) : D.IsDefinableEuclidean A :=
  IsDefinableFun.definable_domain hf

/-- Every constant scalar function on a Euclidean definable set is definable in `D`. -/
theorem const (hA : D.IsDefinableEuclidean A) (c : ℝ) :
    D.IsDefinableEuclideanFun A (fun _ ↦ c) := IsDefinableFun.const hA c

/-- Every coordinate projection `x ↦ x i` on a Euclidean definable set is definable in `D`. -/
theorem coord (hA : D.IsDefinableEuclidean A) (i : Fin n) :
    D.IsDefinableEuclideanFun A (fun x ↦ x i) := IsDefinableFun.proj hA i

/-- Restriction of a Euclidean definable function to a definable subset. -/
theorem mono (hf : D.IsDefinableEuclideanFun A f) (hB : D.IsDefinableEuclidean B) (hBA : B ⊆ A) :
    D.IsDefinableEuclideanFun B f := IsDefinableFun.mono hf hB fun _ hx ↦ hBA hx

/-- Congruence of `IsDefinableEuclideanFun` under `Set.EqOn`. -/
theorem congr (hf : D.IsDefinableEuclideanFun A f) (hfg : Set.EqOn f g A) :
    D.IsDefinableEuclideanFun A g := IsDefinableFun.congr hf fun _ hx ↦ hfg hx

/-- Piecewise gluing of Euclidean definable functions along `A` and `B \ A`. -/
theorem glue {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun B g)
    (hh₁ : Set.EqOn h f A) (hh₂ : Set.EqOn h g (B \ A)) :
    D.IsDefinableEuclideanFun (A ∪ B) h :=
  IsDefinableFun.glue hf hg (fun _ hx ↦ hh₁ hx) (fun _ hx ↦ hh₂ hx)

/-- Pointwise sum of Euclidean definable functions. -/
theorem add (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclideanFun A (fun x ↦ f x + g x) := IsDefinableFun.add hf hg

/-- Pointwise negation of a Euclidean definable function. -/
theorem neg (hf : D.IsDefinableEuclideanFun A f) :
    D.IsDefinableEuclideanFun A (fun x ↦ -f x) := IsDefinableFun.neg hf

/-- Pointwise difference of Euclidean definable functions. -/
theorem sub (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclideanFun A (fun x ↦ f x - g x) := IsDefinableFun.sub hf hg

/-- Pointwise product of Euclidean definable functions. -/
theorem mul (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclideanFun A (fun x ↦ f x * g x) := IsDefinableFun.mul hf hg

/-- Scalar multiple `c • f` of a Euclidean definable function. -/
theorem smul (c : ℝ) (hf : D.IsDefinableEuclideanFun A f) :
    D.IsDefinableEuclideanFun A (fun x ↦ c • f x) := (const hf.definable_domain c).mul hf

/-- Pointwise reciprocal of a nonvanishing Euclidean definable function. -/
theorem inv (hf : D.IsDefinableEuclideanFun A f) (hne : ∀ x ∈ A, f x ≠ 0) :
    D.IsDefinableEuclideanFun A (fun x ↦ (f x)⁻¹) := IsDefinableFun.inv hf fun _ hx ↦ hne _ hx

/-- Pointwise quotient of Euclidean definable functions with nonvanishing denominator. -/
theorem div (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g)
    (hne : ∀ x ∈ A, g x ≠ 0) :
    D.IsDefinableEuclideanFun A (fun x ↦ f x / g x) :=
  IsDefinableFun.div hf hg fun _ hx ↦ hne _ hx

/-- Pointwise absolute value of a Euclidean definable function. -/
theorem abs (hf : D.IsDefinableEuclideanFun A f) :
    D.IsDefinableEuclideanFun A (fun x ↦ |f x|) := IsDefinableFun.abs hf

/-- Nonnegative square root of a Euclidean definable function. -/
theorem sqrt (hf : D.IsDefinableEuclideanFun A f) (hnn : ∀ x ∈ A, 0 ≤ f x) :
    D.IsDefinableEuclideanFun A (fun x ↦ Real.sqrt (f x)) :=
  IsDefinableFun.sqrt hf fun _ hx ↦ hnn _ hx

/-- Pointwise minimum of two Euclidean definable functions. -/
theorem min (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclideanFun A (fun x ↦ Min.min (f x) (g x)) := IsDefinableFun.inf hf hg

/-- Pointwise maximum of two Euclidean definable functions. -/
theorem max (hf : D.IsDefinableEuclideanFun A f) (hg : D.IsDefinableEuclideanFun A g) :
    D.IsDefinableEuclideanFun A (fun x ↦ Max.max (f x) (g x)) := IsDefinableFun.sup hf hg

/-- Composition `g' ∘ f'` of a Euclidean definable scalar function with a Euclidean definable
map. -/
theorem comp {B' : Set (EuclideanSpace ℝ (Fin k))}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {g' : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : D.IsDefinableEuclideanFun B' g') (hf : D.IsDefinableEuclideanMap A f')
    (hAB : Set.MapsTo f' A B') :
    D.IsDefinableEuclideanFun A (g' ∘ f') :=
  (IsDefinableFun.comp_map hg hf fun _ hx ↦ hAB hx).congr fun _ _ ↦ rfl

/-- The Euclidean `L²` norm `x ↦ ‖x‖` is definable on any definable set `A`. -/
theorem norm (hA : D.IsDefinableEuclidean A) :
    D.IsDefinableEuclideanFun A (fun x ↦ ‖x‖) := by
  have hsq : D.IsDefinableFun {x : Fin n → ℝ | WithLp.toLp 2 x ∈ A}
      (fun x ↦ ∑ i : Fin n, (x i) ^ 2) :=
    IsDefinableFun.sum_fin hA fun i ↦
      ((IsDefinableFun.proj hA i).mul (IsDefinableFun.proj hA i)).congr fun _ _ ↦ (sq _).symm
  refine (hsq.sqrt fun x _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)).congr fun x _ ↦ ?_
  dsimp only []
  have h1 : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 :=
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

/-- Euclidean infimum distance `x ↦ Metric.infDist x S` to a nonempty definable set `S` is
definable on any definable set `A`. -/
theorem infDist {S : Set (EuclideanSpace ℝ (Fin n))}
    (hA : D.IsDefinableEuclidean A) (hS : D.IsDefinableEuclidean S) (hSne : S.Nonempty) :
    D.IsDefinableEuclideanFun A (fun x ↦ Metric.infDist x S) := by
  let S₀ : Set (Fin n → ℝ) := {y | WithLp.toLp 2 y ∈ S}
  have hS₀ : D.IsDefinable S₀ := hS
  have sqF : ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ}, D.IsDefinableFun Set.univ f →
      D.IsDefinableFun Set.univ (fun w ↦ f w ^ 2) :=
    fun hf ↦ (hf.mul hf).congr fun _ _ ↦ (sq _).symm
  have hu1 := IsDefinable.univ D ((n + 1) + n)
  have hdSq1 := IsDefinableFun.sum_fin hu1 fun i : Fin n ↦
    sqF ((IsDefinableFun.proj hu1 (Fin.castAdd n i.castSucc)).sub
      (IsDefinableFun.proj hu1 (Fin.natAdd (n + 1) i)))
  have hrSq1 := sqF (IsDefinableFun.proj hu1 (Fin.castAdd n (Fin.last n)))
  have hlb : D.IsDefinable {u : Fin (n + 1) → ℝ | ∀ y : Fin n → ℝ,
      y ∈ S₀ → (u (Fin.last n)) ^ 2 ≤ ∑ i : Fin n, (Fin.init u i - y i) ^ 2} := by
    refine (((hS₀.preimage_splitRight).compl).union
      (IsDefinable.le_fun hrSq1 hdSq1)).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_univ, true_and, Fin.append_left,
      Fin.append_right, splitRight_append, or_iff_not_imp_left, not_not]; rfl
  have hu2 := IsDefinable.univ D (((n + 1) + 1) + n)
  have hdSq2 := IsDefinableFun.sum_fin hu2 fun i : Fin n ↦
    sqF ((IsDefinableFun.proj hu2 (Fin.castAdd n i.castSucc.castSucc)).sub
      (IsDefinableFun.proj hu2 (Fin.natAdd ((n + 1) + 1) i)))
  have hsSq2 := sqF (IsDefinableFun.proj hu2 (Fin.castAdd n (Fin.last (n + 1))))
  have hub_ex : D.IsDefinable {q : Fin ((n + 1) + 1) → ℝ |
      ∃ y : Fin n → ℝ, y ∈ S₀ ∧
        ∑ i : Fin n, (Fin.init (Fin.init q) i - y i) ^ 2 < (q (Fin.last (n + 1))) ^ 2} := by
    refine ((hS₀.preimage_splitRight).inter (IsDefinable.lt_fun hdSq2 hsSq2)).exists_append.of_eq
      (Set.ext fun q ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, Fin.append_left,
      Fin.append_right, splitRight_append]; rfl
  have hub : D.IsDefinable {u : Fin (n + 1) → ℝ |
      ∀ s : ℝ, u (Fin.last n) < s →
        ∃ y : Fin n → ℝ, y ∈ S₀ ∧ ∑ i : Fin n, (Fin.init u i - y i) ^ 2 < s ^ 2} := by
    refine (((IsDefinable.lt_coord D (Fin.last n).castSucc (Fin.last (n + 1))).compl).union
      hub_ex).forall_snoc.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc, or_iff_not_imp_left, not_not]
  rw [isDefinableEuclideanFun_iff, isDefinableFun_iff]
  refine ((hA.preimage_coord Fin.castSucc).inter
    ((IsDefinable.const_le_coord D 0 (Fin.last n)).inter (hlb.inter hub))).of_eq
    (Set.ext fun u ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  set X : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.init u)
  have hdist_sq : ∀ y : Fin n → ℝ,
      (Dist.dist X (WithLp.toLp 2 y)) ^ 2 = ∑ i : Fin n, (Fin.init u i - y i) ^ 2 := fun y ↦ by
    rw [EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
  constructor
  · rintro ⟨hr0, hle, hlt⟩
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hSne).mpr fun Y hYS ↦ ?_
      have hsq := hle Y.ofLp hYS
      rw [← hdist_sq Y.ofLp] at hsq
      change (u (Fin.last n)) ^ 2 ≤ (Dist.dist X Y) ^ 2 at hsq
      nlinarith [sq_le_sq.mp hsq, abs_of_nonneg hr0,
        abs_of_nonneg (dist_nonneg (x := X) (y := Y))]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, hyS, hyd⟩ := hlt (u (Fin.last n) + ε) (by linarith)
      rw [← hdist_sq y] at hyd
      have hlt_d : Dist.dist X (WithLp.toLp 2 y) < u (Fin.last n) + ε := by
        nlinarith [sq_lt_sq.mp hyd,
          abs_of_nonneg (dist_nonneg (x := X) (y := WithLp.toLp 2 y)),
          abs_of_pos (by linarith : 0 < u (Fin.last n) + ε)]
      exact (Metric.infDist_le_dist_of_mem (show WithLp.toLp 2 y ∈ S from hyS)).trans hlt_d.le
  · intro hr
    rw [hr]
    refine ⟨Metric.infDist_nonneg, fun y hyS ↦ ?_, fun s hs ↦ ?_⟩
    · rw [← hdist_sq y]
      exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem (x := X) hyS) 2
    · obtain ⟨Y, hYS, hd⟩ := (Metric.infDist_lt_iff hSne).mp hs
      refine ⟨Y.ofLp, hYS, ?_⟩
      rw [← hdist_sq Y.ofLp]
      exact pow_lt_pow_left₀ hd dist_nonneg two_ne_zero

end IsDefinableEuclideanFun

namespace IsDefinableEuclideanMap

variable {D : OMinimalStructure} {n k m : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
  {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}

/-- The domain of a Euclidean definable map is definable in `D`. -/
theorem definable_domain (hf : D.IsDefinableEuclideanMap A f) : D.IsDefinableEuclidean A := hf.1

/-- Each coordinate `x ↦ f x i` of a Euclidean definable map is a Euclidean definable function. -/
theorem coord (hf : D.IsDefinableEuclideanMap A f) (i : Fin k) :
    D.IsDefinableEuclideanFun A (fun x ↦ f x i) := hf.2 i

/-- Construct a Euclidean definable map from definability of its domain and coordinates. -/
theorem of_coord (hA : D.IsDefinableEuclidean A)
    (hf : ∀ i : Fin k, D.IsDefinableEuclideanFun A (fun x ↦ f x i)) :
    D.IsDefinableEuclideanMap A f := ⟨hA, hf⟩

/-- The identity map on any Euclidean definable set is definable in `D`. -/
theorem id (hA : D.IsDefinableEuclidean A) : D.IsDefinableEuclideanMap A (fun x ↦ x) :=
  of_coord hA fun i ↦ IsDefinableEuclideanFun.coord hA i

/-- Every constant Euclidean map on a definable domain is definable in `D`. -/
theorem const (hA : D.IsDefinableEuclidean A) (y₀ : EuclideanSpace ℝ (Fin k)) :
    D.IsDefinableEuclideanMap A (fun _ ↦ y₀) :=
  of_coord hA fun i ↦ IsDefinableEuclideanFun.const hA (y₀ i)

/-- Restriction of a Euclidean definable map to a definable subset. -/
theorem mono (hf : D.IsDefinableEuclideanMap A f) (hB : D.IsDefinableEuclidean B) (hBA : B ⊆ A) :
    D.IsDefinableEuclideanMap B f := of_coord hB fun i ↦ (hf.coord i).mono hB hBA

/-- Congruence of `IsDefinableEuclideanMap` under `Set.EqOn`. -/
theorem congr (hf : D.IsDefinableEuclideanMap A f) (hfg : Set.EqOn f g A) :
    D.IsDefinableEuclideanMap A g :=
  of_coord hf.definable_domain fun i ↦
    (hf.coord i).congr fun _ hx ↦ congrArg (fun z ↦ z i) (hfg hx)

/-- Pointwise sum of Euclidean definable maps. -/
theorem add (hf : D.IsDefinableEuclideanMap A f) (hg : D.IsDefinableEuclideanMap A g) :
    D.IsDefinableEuclideanMap A (fun x ↦ f x + g x) :=
  of_coord hf.definable_domain fun i ↦ (hf.coord i).add (hg.coord i)

/-- Pointwise negation of a Euclidean definable map. -/
theorem neg (hf : D.IsDefinableEuclideanMap A f) :
    D.IsDefinableEuclideanMap A (fun x ↦ -f x) :=
  of_coord hf.definable_domain fun i ↦ (hf.coord i).neg

/-- Pointwise difference of Euclidean definable maps. -/
theorem sub (hf : D.IsDefinableEuclideanMap A f) (hg : D.IsDefinableEuclideanMap A g) :
    D.IsDefinableEuclideanMap A (fun x ↦ f x - g x) :=
  of_coord hf.definable_domain fun i ↦ (hf.coord i).sub (hg.coord i)

/-- Pointwise scalar multiplication of a Euclidean definable map by a definable scalar
function. -/
theorem smul {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : D.IsDefinableEuclideanFun A c) (hf : D.IsDefinableEuclideanMap A f) :
    D.IsDefinableEuclideanMap A (fun x ↦ c x • f x) :=
  of_coord hf.definable_domain fun i ↦ hc.mul (hf.coord i)

/-- Pointwise norm `x ↦ ‖f x‖` of a Euclidean definable map. -/
theorem norm (hf : D.IsDefinableEuclideanMap A f) :
    D.IsDefinableEuclideanFun A (fun x ↦ ‖f x‖) :=
  (IsDefinableEuclideanFun.norm (IsDefinableEuclidean.univ D k)).comp hf (mapsTo_univ _ _)

/-- Composition `g' ∘ f` of Euclidean definable maps on compatible domains. -/
theorem comp {B' : Set (EuclideanSpace ℝ (Fin k))}
    {g' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hg : D.IsDefinableEuclideanMap B' g') (hf : D.IsDefinableEuclideanMap A f)
    (hAB : Set.MapsTo f A B') :
    D.IsDefinableEuclideanMap A (g' ∘ f) :=
  of_coord hf.definable_domain fun j ↦ (hg.coord j).comp hf hAB

/-- Inverse of a bijective Euclidean definable map is definable on its target. -/
theorem inv_of_bijOn {B' : Set (EuclideanSpace ℝ (Fin k))}
    {g' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hf : D.IsDefinableEuclideanMap A f) (hbij : Set.BijOn f A B')
    (hg : ∀ y ∈ B', g' y ∈ A ∧ f (g' y) = y) :
    D.IsDefinableEuclideanMap B' g' := by
  rw [isDefinableEuclideanMap_iff_graph] at hf ⊢
  have huniv := IsDefinable.univ D (k + n)
  have hswap := IsDefinableMap.append (IsDefinableMap.splitRight huniv)
    (IsDefinableMap.splitLeft huniv)
  refine (hf.preimage_map hswap).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_univ, true_and, splitLeft_append, splitRight_append]
  set y := WithLp.toLp 2 (splitLeft z)
  refine ⟨fun ⟨hxA, hyf⟩ ↦ ?_, fun ⟨hyB, hxg⟩ ↦ ⟨hxg ▸ (hg y hyB).1, hxg ▸ (hg y hyB).2.symm⟩⟩
  have hyB : y ∈ B' := hyf ▸ hbij.mapsTo hxA
  exact ⟨hyB, hbij.injOn hxA (hg y hyB).1 (by rw [← hyf, (hg y hyB).2])⟩

end IsDefinableEuclideanMap

/-- Euclidean distance `x ↦ dist (f x) (g x)` between two Euclidean definable maps on `A`. -/
theorem IsDefinableEuclideanFun.dist {D : OMinimalStructure} {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hf : D.IsDefinableEuclideanMap A f) (hg : D.IsDefinableEuclideanMap A g) :
    D.IsDefinableEuclideanFun A (fun x ↦ Dist.dist (f x) (g x)) :=
  (hf.sub hg).norm.congr fun x _ ↦ (dist_eq_norm (f x) (g x)).symm

/-- Euclidean distance `x ↦ dist x y₀` to a fixed point `y₀` is definable on `A`. -/
theorem IsDefinableEuclideanFun.dist_const {D : OMinimalStructure} {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : D.IsDefinableEuclidean A)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    D.IsDefinableEuclideanFun A (fun x ↦ Dist.dist x y₀) :=
  IsDefinableEuclideanFun.dist (IsDefinableEuclideanMap.id hA)
    (IsDefinableEuclideanMap.const hA y₀)

/-- Every open Euclidean ball `Metric.ball x₀ r` is definable in `D`. -/
theorem IsDefinableEuclidean.ball (D : OMinimalStructure) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    D.IsDefinableEuclidean (Metric.ball x₀ r) :=
  (lt_fun (IsDefinableEuclideanFun.dist_const (univ D n) x₀)
    (IsDefinableEuclideanFun.const (univ D n) r)).of_eq
    (by ext x; simp only [mem_ofPred_eq, mem_univ, true_and, Metric.mem_ball])

/-- Every closed Euclidean ball `Metric.closedBall x₀ r` is definable in `D`. -/
theorem IsDefinableEuclidean.closedBall (D : OMinimalStructure) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    D.IsDefinableEuclidean (Metric.closedBall x₀ r) :=
  (le_fun (IsDefinableEuclideanFun.dist_const (univ D n) x₀)
    (IsDefinableEuclideanFun.const (univ D n) r)).of_eq
    (by ext x; simp only [mem_ofPred_eq, mem_univ, true_and, Metric.mem_closedBall])

/-- Every Euclidean sphere `Metric.sphere x₀ r` is definable in `D`. -/
theorem IsDefinableEuclidean.sphere (D : OMinimalStructure) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    D.IsDefinableEuclidean (Metric.sphere x₀ r) :=
  (eq_fun (IsDefinableEuclideanFun.dist_const (univ D n) x₀)
    (IsDefinableEuclideanFun.const (univ D n) r)).of_eq
    (by ext x; simp only [mem_ofPred_eq, mem_univ, true_and, Metric.mem_sphere])

/-! ### Skolem Selection and Unique-Witness Definability -/

/-- Definable Skolem selection on Euclidean space: every definable binary relation
`R : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) → Prop` admits a globally definable
Euclidean selector `s`. -/
theorem exists_definableEuclideanMap_skolem {D : OMinimalStructure} {p m : ℕ}
    {R : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) → Prop}
    (hR : D.IsDefinable {z : Fin (p + m) → ℝ |
      R (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z))}) :
    ∃ s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m),
      D.IsDefinableEuclideanMap Set.univ s ∧ ∀ w, (∃ x, R w x) → R w (s w) := by
  obtain ⟨s₀, hs₀_map, hs₀_sel⟩ := exists_definableMap_skolem hR
  refine ⟨fun w ↦ WithLp.toLp 2 (s₀ w.ofLp), ⟨hs₀_map.1, fun j ↦ hs₀_map.2 j⟩, fun w ⟨x, hx⟩ ↦ ?_⟩
  have hmem := hs₀_sel w.ofLp
    ⟨x.ofLp, by simpa only [mem_ofPred_eq, splitLeft_append, splitRight_append] using hx⟩
  simpa only [mem_ofPred_eq, splitLeft_append, splitRight_append] using hmem

/-- Unique-witness definability: if a Euclidean relation `R x y` on `x ∈ A` is uniquely satisfied
by `y = f x` and its graph over `A` is `D`-definable, then `f` is a `D`-definable Euclidean map
on `A`. -/
theorem isDefinableEuclideanMap_of_unique_witness {D : OMinimalStructure} {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Prop}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hR : D.IsDefinable {z : Fin (n + k) → ℝ |
      WithLp.toLp 2 (splitLeft z) ∈ A ∧
      R (WithLp.toLp 2 (splitLeft z)) (WithLp.toLp 2 (splitRight z))})
    (huniq : ∀ x ∈ A, ∀ y, R x y ↔ y = f x) :
    D.IsDefinableEuclideanMap A f := by
  rw [isDefinableEuclideanMap_iff_graph]
  exact hR.of_eq (Set.ext fun _ ↦ and_congr_right fun hxA ↦ huniq _ hxA _)

/-! ### Positive and Negative Witnesses -/

/-- Positive non-vacuity witness: there exists an o-minimal structure on `ℝ` (namely
`Real.semialgebraicOMinimalStructure`) in which the unit circle `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin 2)` is Euclidean definable. -/
theorem exists_isDefinableEuclidean_sphere :
    ∃ D : OMinimalStructure,
      D.IsDefinableEuclidean (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨semialgebraicOMinimalStructure, IsDefinableEuclidean.sphere _ _ _⟩

/-- Negative witness: the integer lattice
`{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}` is not Euclidean definable
in any o-minimal structure on `ℝ`. -/
theorem not_isDefinableEuclidean_intCast (D : OMinimalStructure) :
    ¬ D.IsDefinableEuclidean
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)} := by
  rw [isDefinableEuclidean_iff]
  exact not_isDefinable_intCast D

/-- Negative function witness: the coordinate sine function `x ↦ Real.sin (x 0)` on
`EuclideanSpace ℝ (Fin 1)` is not Euclidean definable on `Set.univ` in any o-minimal structure on
`ℝ`. -/
theorem not_isDefinableEuclideanFun_sin (D : OMinimalStructure) :
    ¬ D.IsDefinableEuclideanFun (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ Real.sin (x 0)) := by
  rw [isDefinableEuclideanFun_iff]
  exact not_isDefinableFun_sin D

end OMinimalStructure

end Real
