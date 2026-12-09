/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/DefinableCalculus.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/DefinableCalculus.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Closure.Selector
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Defs
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Global
import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Local
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone

/-!
# Definable Calculus, Skolem Choice, and Smoothness in O-Minimal Structures

Develops first-order definable-set, definable-function, topological, metric, and differential
calculus for geometric o-minimal structures `Real.OMinimalStructure`, including parameterized
closure/interior/frontier/distance definability, definable Skolem choice via the `D.lang` bridge,
1D piecewise `C¹`/`C²` regularity, and multivariable `C¹`/`C²` criteria from continuous partial
derivatives.

## Main declarations

* `Real.OMinimalStructure.IsDefinable.*`: indexed unions/intersections, products, fiber slicing,
  map preimages/images, topological fiber operations (`closure_fiber`, `interior_fiber`,
  `frontier_fiber`), and continuity/differentiability loci.
* `Real.OMinimalStructure.IsDefinableFun.*`: square roots, maxima/minima, comparison sets,
  parameterized infimum distance (`infDist_fiber`), and partial derivatives.
* `Real.OMinimalStructure.exists_definableMap_skolem`,
  `Real.OMinimalStructure.exists_definableFun_skolem`: definable Skolem choice in
  `Real.OMinimalStructure`.
* `Real.OMinimalStructure.finite_not_differentiableAt_of_isDefinableFun`,
  `Real.OMinimalStructure.finite_not_contDiffAt_one_of_isDefinableFun`,
  `Real.OMinimalStructure.contDiffOn_one_of_continuousOn_partialDeriv`,
  `Real.OMinimalStructure.contDiffOn_two_of_contDiffOn_one_partialDeriv`: 1D and multivariable
  differentiability and smoothness criteria.
-/

@[expose] public section

namespace Real

open Set Filter MvPolynomial Metric

namespace OMinimalStructure

/-! ### Tuple Splitting and Combinator Helpers -/

/-- Left prefix `Fin p → ℝ` extracted from `Fin (p + n) → ℝ`. -/
def splitLeft {p n : ℕ} (z : Fin (p + n) → ℝ) : Fin p → ℝ :=
  fun i ↦ z (Fin.castAdd n i)

/-- Right suffix `Fin n → ℝ` extracted from `Fin (p + n) → ℝ`. -/
def splitRight {p n : ℕ} (z : Fin (p + n) → ℝ) : Fin n → ℝ :=
  fun j ↦ z (Fin.natAdd p j)

@[simp] lemma splitLeft_append {p n : ℕ} (w : Fin p → ℝ) (x : Fin n → ℝ) :
    splitLeft (Fin.append w x) = w :=
  funext fun i ↦ Fin.append_left w x i

@[simp] lemma splitRight_append {p n : ℕ} (w : Fin p → ℝ) (x : Fin n → ℝ) :
    splitRight (Fin.append w x) = x :=
  funext fun j ↦ Fin.append_right w x j

@[simp] lemma append_splitLeft_splitRight {p n : ℕ} (z : Fin (p + n) → ℝ) :
    Fin.append (splitLeft z) (splitRight z) = z := by
  ext k
  exact Fin.addCases (fun i ↦ Fin.append_left ..) (fun j ↦ Fin.append_right ..) k

namespace IsDefinable

variable {D : OMinimalStructure}

/-- Finite indexed intersection of definable sets is definable. -/
theorem iInter_fin {k n : ℕ} {F : Fin k → Set (Fin n → ℝ)}
    (hF : ∀ i : Fin k, D.IsDefinable (F i)) : D.IsDefinable (⋂ i : Fin k, F i) := by
  induction k with
  | zero => exact (univ D n).of_eq (by ext x; simp)
  | succ k ih =>
    exact ((hF 0).inter (ih fun i ↦ hF i.succ)).of_eq (by
      ext x
      simpa only [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (x ∈ F ·)).symm)

/-- Finite indexed union of definable sets is definable. -/
theorem iUnion_fin {k n : ℕ} {F : Fin k → Set (Fin n → ℝ)}
    (hF : ∀ i : Fin k, D.IsDefinable (F i)) : D.IsDefinable (⋃ i : Fin k, F i) := by
  refine (iInter_fin (fun i ↦ (hF i).compl)).compl.of_eq ?_
  ext x; simp

/-- `Finset`-indexed union of definable sets is definable. -/
theorem biUnion_finset {ι : Type*} {n : ℕ} (s : Finset ι) {F : ι → Set (Fin n → ℝ)}
    (hF : ∀ i ∈ s, D.IsDefinable (F i)) : D.IsDefinable (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (empty D n).of_eq (by ext x; simp)
  | insert a s ha ih =>
    refine ((hF a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).of_eq ?_
    ext x; simp

/-- `Finset`-indexed intersection of definable sets is definable. -/
theorem biInter_finset {ι : Type*} {n : ℕ} (s : Finset ι) {F : ι → Set (Fin n → ℝ)}
    (hF : ∀ i ∈ s, D.IsDefinable (F i)) : D.IsDefinable (⋂ i ∈ s, F i) := by
  refine (biUnion_finset s fun i hi ↦ (hF i hi).compl).compl.of_eq ?_
  ext x; simp

/-- Universal quantification over a trailing block of `m` coordinates preserves definability. -/
theorem forall_append {n m : ℕ} {A : Set (Fin (n + m) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ A} :=
  hA.compl.exists_append.compl.of_eq (by ext x; simp)

/-- Left projection preimage `{z | splitLeft z ∈ A}` of a definable set is definable. -/
theorem preimage_splitLeft {p n : ℕ} {A : Set (Fin p → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {z : Fin (p + n) → ℝ | splitLeft z ∈ A} :=
  hA.preimage_coord (Fin.castAdd n)

/-- Right projection preimage `{z | splitRight z ∈ A}` of a definable set is definable. -/
theorem preimage_splitRight {p n : ℕ} {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {z : Fin (p + n) → ℝ | splitRight z ∈ A} :=
  hA.preimage_coord (Fin.natAdd p)

/-- Product cylinder `{z | splitLeft z ∈ A ∧ splitRight z ∈ B}` of definable sets is definable. -/
theorem prod {p n : ℕ} {A : Set (Fin p → ℝ)} {B : Set (Fin n → ℝ)}
    (hA : D.IsDefinable A) (hB : D.IsDefinable B) :
    D.IsDefinable {z : Fin (p + n) → ℝ | splitLeft z ∈ A ∧ splitRight z ∈ B} :=
  (hA.preimage_splitLeft).inter (hB.preimage_splitRight)

/-- Equality of coordinate `i` to a constant `c` is definable. -/
theorem coord_eq_const (D : OMinimalStructure) {n : ℕ} (i : Fin n) (c : ℝ) :
    D.IsDefinable {x : Fin n → ℝ | x i = c} :=
  (poly_zero D (X i - C c)).of_eq (by ext x; simp [sub_eq_zero])

/-- Fixing the left prefix `w : Fin p → ℝ` of a definable set yields a definable fiber. -/
theorem fiber_left {p n : ℕ} {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S)
    (w : Fin p → ℝ) : D.IsDefinable {x : Fin n → ℝ | Fin.append w x ∈ S} := by
  let σ : Fin (p + n) → Fin (n + p) :=
    Fin.addCases (fun i ↦ Fin.natAdd n i) (fun j ↦ Fin.castAdd p j)
  have hE : D.IsDefinable {z : Fin (n + p) → ℝ | z ∘ σ ∈ S} := hS.preimage_coord σ
  have hW : D.IsDefinable {z : Fin (n + p) → ℝ | ∀ i : Fin p, z (Fin.natAdd n i) = w i} :=
    (iInter_fin fun i : Fin p ↦ coord_eq_const D (Fin.natAdd n i) (w i)).of_eq (by ext z; simp)
  refine (hE.inter hW).exists_append.of_eq (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun ⟨y, hyS, hyw⟩ ↦ ?_, fun hxS ↦ ⟨w, ?_, fun i ↦ Fin.append_right x w i⟩⟩
  · have hy : y = w := funext fun i ↦ by simpa [Fin.append_right] using hyw i
    rw [hy] at hyS
    convert hyS using 1
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · change Fin.append w x (Fin.castAdd n i) = Fin.append x w (σ (Fin.castAdd n i))
      rw [Fin.append_left]; dsimp only [σ]; rw [Fin.addCases_left, Fin.append_right]
    · change Fin.append w x (Fin.natAdd p j) = Fin.append x w (σ (Fin.natAdd p j))
      rw [Fin.append_right]; dsimp only [σ]; rw [Fin.addCases_right, Fin.append_left]
  · convert hxS using 1
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · change Fin.append x w (σ (Fin.castAdd n i)) = Fin.append w x (Fin.castAdd n i)
      dsimp only [σ]; rw [Fin.addCases_left, Fin.append_right, Fin.append_left]
    · change Fin.append x w (σ (Fin.natAdd p j)) = Fin.append w x (Fin.natAdd p j)
      dsimp only [σ]; rw [Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- Fixing the right suffix `x : Fin n → ℝ` of a definable set yields a definable fiber. -/
theorem fiber_right {p n : ℕ} {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S)
    (x : Fin n → ℝ) : D.IsDefinable {w : Fin p → ℝ | Fin.append w x ∈ S} := by
  have hX : D.IsDefinable {z : Fin (p + n) → ℝ | ∀ j : Fin n, z (Fin.natAdd p j) = x j} :=
    (iInter_fin fun j : Fin n ↦ coord_eq_const D (Fin.natAdd p j) (x j)).of_eq (by ext z; simp)
  refine (hS.inter hX).exists_append.of_eq (Set.ext fun w ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun ⟨y, hyS, hyx⟩ ↦ ?_, fun hwS ↦ ⟨x, hwS, fun j ↦ Fin.append_right w x j⟩⟩
  have hy : y = x := funext fun j ↦ by simpa [Fin.append_right] using hyx j
  rwa [hy] at hyS

/-- Reindexing through `Fin.cast` preserves definability. -/
theorem cast {n m : ℕ} (h : n = m) {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin m → ℝ | x ∘ Fin.cast h ∈ A} :=
  hA.preimage_coord (Fin.cast h)

/-- Graph `{Fin.append x y | x ∈ U ∧ y = f x}` of a definable map is definable. -/
theorem graph_map {n k : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin k → ℝ)}
    (hf : D.IsDefinableMap U f) :
    D.IsDefinable {z : Fin (n + k) → ℝ | splitLeft z ∈ U ∧ splitRight z = f (splitLeft z)} := by
  let σ : Fin k → Fin (n + 1) → Fin (n + k) := fun j ↦
    Fin.lastCases (Fin.natAdd n j) (fun i ↦ Fin.castAdd k i)
  refine ((hf.1.preimage_splitLeft).inter
    (iInter_fin fun j : Fin k ↦ (hf.2 j).preimage_coord (σ j))).of_eq (Set.ext fun z ↦ ?_)
  have hinit : ∀ j : Fin k, Fin.init (z ∘ σ j) = splitLeft z := fun j ↦
    funext fun i ↦ by simp [Fin.init, σ, splitLeft]
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Function.comp_apply, hinit, σ,
    Fin.lastCases_last]
  refine ⟨fun ⟨hzU, h⟩ ↦ ⟨hzU, funext fun j ↦ (h j).2⟩,
    fun ⟨hzU, h⟩ ↦ ⟨hzU, fun j ↦ ⟨hzU, congrFun h j⟩⟩⟩

/-- Preimage `{x ∈ U | f x ∈ B}` of a definable set under a definable map is definable. -/
theorem preimage_map {n k : ℕ} {U : Set (Fin n → ℝ)} {B : Set (Fin k → ℝ)}
    {f : (Fin n → ℝ) → (Fin k → ℝ)} (hf : D.IsDefinableMap U f) (hB : D.IsDefinable B) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ U ∧ f x ∈ B} := by
  refine ((graph_map hf).inter (hB.preimage_splitRight)).exists_append.of_eq (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, splitLeft_append, splitRight_append]
  exact ⟨fun ⟨y, ⟨hxU, hy⟩, hyB⟩ ↦ ⟨hxU, hy ▸ hyB⟩, fun ⟨hxU, hfB⟩ ↦ ⟨f x, ⟨hxU, rfl⟩, hfB⟩⟩

/-- Image `f '' A` of a definable subset `A ⊆ U` under a definable map `f` on `U` is definable. -/
theorem image_map {n k : ℕ} {U A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin k → ℝ)}
    (hf : D.IsDefinableMap U f) (hA : D.IsDefinable A) (hAU : A ⊆ U) :
    D.IsDefinable (f '' A) := by
  let swap : Fin (n + k) → Fin (k + n) :=
    Fin.addCases (fun i ↦ Fin.natAdd k i) (fun j ↦ Fin.castAdd n j)
  refine (((graph_map hf).inter (hA.preimage_splitLeft)).preimage_coord swap).exists_append.of_eq
    (Set.ext fun y ↦ ?_)
  have hL : ∀ x : Fin n → ℝ, splitLeft (Fin.append y x ∘ swap) = x := fun x ↦
    funext fun i ↦ by
      change Fin.append y x (swap (Fin.castAdd k i)) = x i
      dsimp only [swap]; rw [Fin.addCases_left, Fin.append_right]
  have hR : ∀ x : Fin n → ℝ, splitRight (Fin.append y x ∘ swap) = y := fun x ↦
    funext fun j ↦ by
      change Fin.append y x (swap (Fin.natAdd n j)) = y j
      dsimp only [swap]; rw [Fin.addCases_right, Fin.append_left]
  simp only [mem_ofPred_eq, mem_inter_iff, hL, hR, mem_image]
  exact ⟨fun ⟨x, ⟨_, hyeq⟩, hxA⟩ ↦ ⟨x, hxA, hyeq.symm⟩,
    fun ⟨x, hxA, hfx⟩ ↦ ⟨x, ⟨hAU hxA, hfx.symm⟩, hxA⟩⟩

/-- Comparison `{x ∈ U | f x < g x}` for definable functions `f, g` on `U` is definable. -/
theorem lt_fun {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ U ∧ f x < g x} := by
  have hmap : D.IsDefinableMap U (fun x ↦ ![f x, g x]) :=
    ⟨hf.definable_domain, fun i ↦ by fin_cases i <;> [exact hf; exact hg]⟩
  exact (preimage_map hmap (lt_coord D 0 1)).of_eq (by ext x; simp)

/-- Comparison `{x ∈ U | f x ≤ g x}` for definable functions `f, g` on `U` is definable. -/
theorem le_fun {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ U ∧ f x ≤ g x} := by
  have hmap : D.IsDefinableMap U (fun x ↦ ![f x, g x]) :=
    ⟨hf.definable_domain, fun i ↦ by fin_cases i <;> [exact hf; exact hg]⟩
  exact (preimage_map hmap (le_coord D 0 1)).of_eq (by ext x; simp)

/-- Comparison `{x ∈ U | f x = g x}` for definable functions `f, g` on `U` is definable. -/
theorem eq_fun {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ U ∧ f x = g x} := by
  have hmap : D.IsDefinableMap U (fun x ↦ ![f x, g x]) :=
    ⟨hf.definable_domain, fun i ↦ by fin_cases i <;> [exact hf; exact hg]⟩
  exact (preimage_map hmap (eq_coord D 0 1)).of_eq (by ext x; simp)

/-- The strict sup-distance relation `dist x y < r` on `(Fin n → ℝ) × (Fin n → ℝ) × ℝ` is
definable. -/
theorem dist_lt (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinable {z : Fin ((n + n) + 1) → ℝ |
      dist (splitLeft (Fin.init z)) (splitRight (Fin.init z)) < z (Fin.last (n + n))} := by
  have hpos : D.IsDefinable {z : Fin ((n + n) + 1) → ℝ | (0 : ℝ) < z (Fin.last (n + n))} :=
    const_lt_coord D 0 (Fin.last (n + n))
  have hcoord : ∀ i : Fin n, D.IsDefinable {z : Fin ((n + n) + 1) → ℝ |
      |z (Fin.castAdd n i).castSucc - z (Fin.natAdd n i).castSucc| < z (Fin.last (n + n))} := by
    intro i
    let a : Fin ((n + n) + 1) := (Fin.castAdd n i).castSucc
    let b : Fin ((n + n) + 1) := (Fin.natAdd n i).castSucc
    let r : Fin ((n + n) + 1) := Fin.last (n + n)
    have h1 : D.IsDefinable {z : Fin ((n + n) + 1) → ℝ | z a - z b < z r} :=
      (poly_le D (X r) (X a - X b)).compl.of_eq (by ext z; simp [a, b, r])
    have h2 : D.IsDefinable {z : Fin ((n + n) + 1) → ℝ | z b - z a < z r} :=
      (poly_le D (X r) (X b - X a)).compl.of_eq (by ext z; simp [a, b, r])
    exact (h1.inter h2).of_eq (Set.ext fun z ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
      exact ⟨fun ⟨h1z, h2z⟩ ↦ ⟨by linarith, h1z⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hhi, by linarith⟩⟩)
  refine (hpos.inter (iInter_fin hcoord)).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨hr, hi⟩
    rw [dist_pi_lt_iff hr]
    intro i
    simpa [Real.dist_eq, splitLeft, splitRight, Fin.init] using hi i
  · intro hlt
    have hr : 0 < z (Fin.last (n + n)) := lt_of_le_of_lt dist_nonneg hlt
    refine ⟨hr, fun i ↦ ?_⟩
    simpa [Real.dist_eq, splitLeft, splitRight, Fin.init] using (dist_pi_lt_iff hr).mp hlt i

/-- The non-strict sup-distance relation `dist x y ≤ r` on `(Fin n → ℝ) × (Fin n → ℝ) × ℝ` is
definable. -/
theorem dist_le (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinable {z : Fin ((n + n) + 1) → ℝ |
      dist (splitLeft (Fin.init z)) (splitRight (Fin.init z)) ≤ z (Fin.last (n + n))} := by
  have hnn : D.IsDefinable {z : Fin ((n + n) + 1) → ℝ | (0 : ℝ) ≤ z (Fin.last (n + n))} :=
    const_le_coord D 0 (Fin.last (n + n))
  have hcoord : ∀ i : Fin n, D.IsDefinable {z : Fin ((n + n) + 1) → ℝ |
      |z (Fin.castAdd n i).castSucc - z (Fin.natAdd n i).castSucc| ≤ z (Fin.last (n + n))} := by
    intro i
    let a : Fin ((n + n) + 1) := (Fin.castAdd n i).castSucc
    let b : Fin ((n + n) + 1) := (Fin.natAdd n i).castSucc
    let r : Fin ((n + n) + 1) := Fin.last (n + n)
    have h1 : D.IsDefinable {z : Fin ((n + n) + 1) → ℝ | z a - z b ≤ z r} :=
      (poly_le D (X a - X b) (X r)).of_eq (by ext z; simp [a, b, r])
    have h2 : D.IsDefinable {z : Fin ((n + n) + 1) → ℝ | z b - z a ≤ z r} :=
      (poly_le D (X b - X a) (X r)).of_eq (by ext z; simp [a, b, r])
    exact (h1.inter h2).of_eq (Set.ext fun z ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, abs_le]
      exact ⟨fun ⟨h1z, h2z⟩ ↦ ⟨by linarith, h1z⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hhi, by linarith⟩⟩)
  refine (hnn.inter (iInter_fin hcoord)).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨hr, hi⟩
    rw [dist_pi_le_iff hr]
    intro i
    simpa [Real.dist_eq, splitLeft, splitRight, Fin.init] using hi i
  · intro hle
    have hr : 0 ≤ z (Fin.last (n + n)) := le_trans dist_nonneg hle
    refine ⟨hr, fun i ↦ ?_⟩
    simpa [Real.dist_eq, splitLeft, splitRight, Fin.init] using (dist_pi_le_iff hr).mp hle i

/-- Parameterized fiber closure `{Fin.append w x | x ∈ closure {y | Fin.append w y ∈ S}}` is
definable. -/
theorem closure_fiber {p n : ℕ} {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable {z : Fin (p + n) → ℝ |
      splitRight z ∈ closure {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}} := by
  let σS : Fin (p + n) → Fin (((p + n) + 1) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd n i).castSucc) (fun j ↦ Fin.natAdd _ j)
  let σd : Fin ((n + n) + 1) → Fin (((p + n) + 1) + n) :=
    Fin.lastCases (Fin.castAdd n (Fin.last (p + n)))
      (Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd p i).castSucc) (fun j ↦ Fin.natAdd _ j))
  have hbody : D.IsDefinable {u : Fin ((p + n) + 1) → ℝ |
      ∃ y : Fin n → ℝ,
        Fin.append (splitLeft (Fin.init u)) y ∈ S ∧
        dist (splitRight (Fin.init u)) y < u (Fin.last (p + n))} := by
    refine ((hS.preimage_coord σS).inter ((dist_lt D n).preimage_coord σd)).exists_append.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff]
    refine exists_congr fun y ↦ ?_
    have h1 : Fin.append u y ∘ σS = Fin.append (splitLeft (Fin.init u)) y := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change Fin.append u y (σS (Fin.castAdd n i)) = _
        dsimp only [σS]; rw [Fin.addCases_left, Fin.append_left, Fin.append_left]; rfl
      · change Fin.append u y (σS (Fin.natAdd p j)) = _
        dsimp only [σS]; rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
    have h2 : splitLeft (Fin.init (Fin.append u y ∘ σd)) = splitRight (Fin.init u) := by
      ext i
      change Fin.append u y (σd (Fin.castAdd n i).castSucc) = _
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_left, Fin.append_left]; rfl
    have h3 : splitRight (Fin.init (Fin.append u y ∘ σd)) = y := by
      ext j
      change Fin.append u y (σd (Fin.natAdd n j).castSucc) = y j
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_right]
    have h4 : (Fin.append u y ∘ σd) (Fin.last (n + n)) = u (Fin.last (p + n)) := by
      change Fin.append u y (σd (Fin.last (n + n))) = _
      dsimp only [σd]; rw [Fin.lastCases_last, Fin.append_left]
    rw [h1, h2, h3, h4]
  have himp : D.IsDefinable {u : Fin ((p + n) + 1) → ℝ |
      (0 : ℝ) < u (Fin.last (p + n)) →
        ∃ y : Fin n → ℝ, Fin.append (splitLeft (Fin.init u)) y ∈ S ∧
          dist (splitRight (Fin.init u)) y < u (Fin.last (p + n))} :=
    ((const_lt_coord D 0 (Fin.last (p + n))).compl.union hbody).of_eq
      (by ext u; simp [imp_iff_not_or])
  refine himp.forall_snoc.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Metric.mem_closure_iff]

/-- Parameterized fiber interior `{Fin.append w x | x ∈ interior {y | Fin.append w y ∈ S}}` is
definable. -/
theorem interior_fiber {p n : ℕ} {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable {z : Fin (p + n) → ℝ |
      splitRight z ∈ interior {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}} := by
  refine (closure_fiber hS.compl).compl.of_eq (Set.ext fun z ↦ ?_)
  change splitRight z ∉ closure {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ Sᶜ} ↔
    splitRight z ∈ interior {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}
  have heq : {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ Sᶜ} =
      {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}ᶜ := rfl
  rw [heq, closure_compl, mem_compl_iff, not_not]

/-- Parameterized fiber frontier is definable. -/
theorem frontier_fiber {p n : ℕ} {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable {z : Fin (p + n) → ℝ |
      splitRight z ∈ frontier {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}} :=
  ((closure_fiber hS).sdiff (interior_fiber hS)).of_eq (by ext z; rfl)

/-- Closure of a definable set is definable. -/
theorem closure {n : ℕ} {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable (_root_.closure S) := by
  have hS' : D.IsDefinable {z : Fin (0 + n) → ℝ | splitRight z ∈ S} := hS.preimage_splitRight
  refine ((closure_fiber hS').preimage_coord (Fin.cast (Nat.zero_add n))).of_eq
    (Set.ext fun x ↦ ?_)
  have hR : splitRight (x ∘ Fin.cast (Nat.zero_add n)) = x := by
    ext i; simp [splitRight]
  have hset : {y : Fin n → ℝ |
      splitRight (Fin.append (splitLeft (x ∘ Fin.cast (Nat.zero_add n))) y) ∈ S} = S := by
    ext y; simp
  change splitRight (x ∘ Fin.cast (Nat.zero_add n)) ∈
    _root_.closure {y : Fin n → ℝ |
      splitRight (Fin.append (splitLeft (x ∘ Fin.cast (Nat.zero_add n))) y) ∈ S} ↔
    x ∈ _root_.closure S
  rw [hR, hset]

/-- Interior of a definable set is definable. -/
theorem interior {n : ℕ} {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable (_root_.interior S) := by
  rw [interior_eq_compl_closure_compl]; exact hS.compl.closure.compl

/-- Frontier of a definable set is definable. -/
theorem frontier {n : ℕ} {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable (_root_.frontier S) :=
  hS.closure.sdiff hS.interior

end IsDefinable

namespace IsDefinableFun

variable {D : OMinimalStructure}

/-- Nonnegative square root of a definable function is definable. -/
theorem sqrt {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hnn : ∀ x ∈ U, 0 ≤ f x) :
    D.IsDefinableFun U (fun x ↦ Real.sqrt (f x)) := by
  let g : (Fin 1 → ℝ) → ℝ := fun v ↦ Real.sqrt (v 0)
  have hg : D.IsDefinableFun {v : Fin 1 → ℝ | 0 ≤ v 0} g := by
    refine ((IsDefinable.const_le_coord D 0 (0 : Fin 2)).inter
      ((IsDefinable.const_le_coord D 0 (1 : Fin 2)).inter
        (IsDefinable.poly_zero D (X 1 ^ 2 - X 0)))).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq, map_sub, map_pow, eval_X, sub_eq_zero,
      Fin.init, Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl, g]
    refine ⟨fun ⟨h0, h1, hsq⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1 ▸ Real.sqrt_nonneg _, ?_⟩⟩
    · rw [← Real.sqrt_sq h1, hsq]
    · rw [h1, Real.sq_sqrt h0]
  have hmap : D.IsDefinableMap U (fun x ↦ ![f x]) :=
    ⟨hf.definable_domain, fun i ↦ by fin_cases i; exact hf⟩
  exact (hg.comp_map hmap (fun x hx ↦ hnn x hx)).congr fun _ _ ↦ rfl

/-- Pointwise maximum of two definable functions on `U` is definable. -/
theorem sup {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinableFun U (fun x ↦ max (f x) (g x)) := by
  have hle : D.IsDefinable {x ∈ U | g x ≤ f x} := IsDefinable.le_fun hg hf
  have hgt : D.IsDefinable {x ∈ U | f x < g x} := IsDefinable.lt_fun hf hg
  have hU : {x ∈ U | g x ≤ f x} ∪ {x ∈ U | f x < g x} = U := by
    ext x; simp only [mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_or_gt (g x) (f x)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  rw [← hU]
  exact IsDefinableFun.glue (hf.mono hle fun _ h ↦ h.1) (hg.mono hgt fun _ h ↦ h.1)
    (fun x hx ↦ max_eq_left hx.2) (fun x hx ↦ max_eq_right (le_of_lt hx.1.2))

/-- Pointwise minimum of two definable functions on `U` is definable. -/
theorem inf {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinableFun U (fun x ↦ min (f x) (g x)) :=
  (hf.neg.sup hg.neg).neg.congr fun x _ ↦ by
    dsimp only
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

/-- Parameterized infimum distance `(w, x) ↦ Metric.infDist x {y | Fin.append w y ∈ S}` is
definable on `{(w, x) | {y | Fin.append w y ∈ S}.Nonempty}`. -/
theorem infDist_fiber {p n : ℕ} {S : Set (Fin (p + n) → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinableFun
      {z : Fin (p + n) → ℝ | ({y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}).Nonempty}
      (fun z ↦ Metric.infDist (splitRight z) {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}) := by
  let U : Set (Fin (p + n) → ℝ) :=
    {z | ({y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ S}).Nonempty}
  have hU : D.IsDefinable U :=
    hS.exists_append.preimage_splitLeft.of_eq (by ext z; rfl)
  let σS : Fin (p + n) → Fin (((p + n) + 1) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd n i).castSucc) (fun j ↦ Fin.natAdd _ j)
  let σd : Fin ((n + n) + 1) → Fin (((p + n) + 1) + n) :=
    Fin.lastCases (Fin.castAdd n (Fin.last (p + n)))
      (Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd p i).castSucc) (fun j ↦ Fin.natAdd _ j))
  have hlb : D.IsDefinable {u : Fin ((p + n) + 1) → ℝ |
      ∀ y : Fin n → ℝ, Fin.append (splitLeft (Fin.init u)) y ∈ S →
        u (Fin.last (p + n)) ≤ dist (splitRight (Fin.init u)) y} := by
    refine (((hS.preimage_coord σS).compl).union
      ((IsDefinable.dist_lt D n).preimage_coord σd).compl).forall_append.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    refine forall_congr' fun y ↦ ?_
    have h1 : Fin.append u y ∘ σS = Fin.append (splitLeft (Fin.init u)) y := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change Fin.append u y (σS (Fin.castAdd n i)) = _
        dsimp only [σS]; rw [Fin.addCases_left, Fin.append_left, Fin.append_left]; rfl
      · change Fin.append u y (σS (Fin.natAdd p j)) = _
        dsimp only [σS]; rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
    have h2 : splitLeft (Fin.init (Fin.append u y ∘ σd)) = splitRight (Fin.init u) := by
      ext i
      change Fin.append u y (σd (Fin.castAdd n i).castSucc) = _
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_left, Fin.append_left]; rfl
    have h3 : splitRight (Fin.init (Fin.append u y ∘ σd)) = y := by
      ext j
      change Fin.append u y (σd (Fin.natAdd n j).castSucc) = y j
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_right]
    have h4 : (Fin.append u y ∘ σd) (Fin.last (n + n)) = u (Fin.last (p + n)) := by
      change Fin.append u y (σd (Fin.last (n + n))) = _
      dsimp only [σd]; rw [Fin.lastCases_last, Fin.append_left]
    rw [h1, h2, h3, h4, not_lt, or_iff_not_imp_left, not_not]
  let σS2 : Fin (p + n) → Fin ((((p + n) + 1) + 1) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd n i).castSucc.castSucc)
      (fun j ↦ Fin.natAdd _ j)
  let σd2 : Fin ((n + n) + 1) → Fin ((((p + n) + 1) + 1) + n) :=
    Fin.lastCases (Fin.castAdd n (Fin.last ((p + n) + 1)))
      (Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd p i).castSucc.castSucc)
        (fun j ↦ Fin.natAdd _ j))
  have hub_body : D.IsDefinable {v : Fin (((p + n) + 1) + 1) → ℝ |
      ∃ y : Fin n → ℝ, Fin.append (splitLeft (Fin.init (Fin.init v))) y ∈ S ∧
        dist (splitRight (Fin.init (Fin.init v))) y < v (Fin.last ((p + n) + 1))} := by
    refine ((hS.preimage_coord σS2).inter
      ((IsDefinable.dist_lt D n).preimage_coord σd2)).exists_append.of_eq (Set.ext fun v ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff]
    refine exists_congr fun y ↦ ?_
    have h1 : Fin.append v y ∘ σS2 = Fin.append (splitLeft (Fin.init (Fin.init v))) y := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change Fin.append v y (σS2 (Fin.castAdd n i)) = _
        dsimp only [σS2]; rw [Fin.addCases_left, Fin.append_left, Fin.append_left]; rfl
      · change Fin.append v y (σS2 (Fin.natAdd p j)) = _
        dsimp only [σS2]; rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
    have h2 : splitLeft (Fin.init (Fin.append v y ∘ σd2)) =
        splitRight (Fin.init (Fin.init v)) := by
      ext i
      change Fin.append v y (σd2 (Fin.castAdd n i).castSucc) = _
      dsimp only [σd2]; rw [Fin.lastCases_castSucc, Fin.addCases_left, Fin.append_left]; rfl
    have h3 : splitRight (Fin.init (Fin.append v y ∘ σd2)) = y := by
      ext j
      change Fin.append v y (σd2 (Fin.natAdd n j).castSucc) = y j
      dsimp only [σd2]; rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_right]
    have h4 : (Fin.append v y ∘ σd2) (Fin.last (n + n)) = v (Fin.last ((p + n) + 1)) := by
      change Fin.append v y (σd2 (Fin.last (n + n))) = _
      dsimp only [σd2]; rw [Fin.lastCases_last, Fin.append_left]
    rw [h1, h2, h3, h4]
  have hub : D.IsDefinable {u : Fin ((p + n) + 1) → ℝ |
      ∀ s : ℝ, u (Fin.last (p + n)) < s →
        ∃ y : Fin n → ℝ, Fin.append (splitLeft (Fin.init u)) y ∈ S ∧
          dist (splitRight (Fin.init u)) y < s} := by
    refine (((IsDefinable.lt_coord D (Fin.last (p + n)).castSucc
        (Fin.last ((p + n) + 1))).compl).union hub_body).forall_snoc.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.init_snoc, or_iff_not_imp_left, not_not]
  refine (((hU.preimage_coord Fin.castSucc).inter
    ((IsDefinable.const_le_coord D 0 (Fin.last (p + n))).inter (hlb.inter hub)))).of_eq
      (Set.ext fun u ↦ ?_)
  change (Fin.init u ∈ U ∧ 0 ≤ u (Fin.last (p + n)) ∧
    (∀ y, Fin.append (splitLeft (Fin.init u)) y ∈ S →
      u (Fin.last (p + n)) ≤ dist (splitRight (Fin.init u)) y) ∧
    (∀ s, u (Fin.last (p + n)) < s →
      ∃ y, Fin.append (splitLeft (Fin.init u)) y ∈ S ∧ dist (splitRight (Fin.init u)) y < s)) ↔
    (Fin.init u ∈ U ∧ u (Fin.last (p + n)) =
      Metric.infDist (splitRight (Fin.init u))
        {y : Fin n → ℝ | Fin.append (splitLeft (Fin.init u)) y ∈ S})
  refine and_congr_right fun hne ↦ ?_
  set A : Set (Fin n → ℝ) := {y | Fin.append (splitLeft (Fin.init u)) y ∈ S}
  set x : Fin n → ℝ := splitRight (Fin.init u)
  set r : ℝ := u (Fin.last (p + n))
  refine ⟨fun ⟨_, hle, hlt⟩ ↦ le_antisymm ?_ ?_, fun hr ↦ hr ▸ ⟨Metric.infDist_nonneg,
    fun y hy ↦ Metric.infDist_le_dist_of_mem hy,
    fun s hs ↦ (Metric.infDist_lt_iff hne).mp hs⟩⟩
  · exact (Metric.le_infDist hne).mpr hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyA, hyd⟩ := hlt (r + ε) (by linarith)
    exact (Metric.infDist_le_dist_of_mem (s := A) hyA).trans hyd.le

end IsDefinableFun

/-! ### Definable Continuity and Partial Derivative Loci -/

namespace IsDefinable

variable {D : OMinimalStructure}

/-- For a definable function `f` on `U ⊆ Fin (p + n) → ℝ`, the locus where `y ↦ f (w, y)` is
continuous within the fiber `U_w` at `x` is definable. -/
theorem continuousWithinAt_fiber {p n : ℕ} {U : Set (Fin (p + n) → ℝ)}
    {f : (Fin (p + n) → ℝ) → ℝ} (hf : D.IsDefinableFun U f) :
    D.IsDefinable {z : Fin (p + n) → ℝ |
      z ∈ U ∧ ContinuousWithinAt (fun y : Fin n → ℝ ↦ f (Fin.append (splitLeft z) y))
        {y : Fin n → ℝ | Fin.append (splitLeft z) y ∈ U} (splitRight z)} := by
  have hU : D.IsDefinable U := hf.definable_domain
  let G : Set (Fin ((p + n) + 1) → ℝ) :=
    {t | Fin.init t ∈ U ∧ t (Fin.last (p + n)) = f (Fin.init t)}
  have hG : D.IsDefinable G := hf
  let N := ((p + n) + 1) + 1
  let zIdx : Fin (p + n) → Fin ((N + n) + 2) := fun k ↦
    Fin.castAdd 2 (Fin.castAdd n k.castSucc.castSucc)
  let epsIdx : Fin ((N + n) + 2) := Fin.castAdd 2 (Fin.castAdd n (Fin.last (p + n)).castSucc)
  let yIdx : Fin n → Fin ((N + n) + 2) := fun j ↦ Fin.castAdd 2 (Fin.natAdd N j)
  let v1Idx : Fin ((N + n) + 2) := Fin.natAdd (N + n) 0
  let v2Idx : Fin ((N + n) + 2) := Fin.natAdd (N + n) 1
  let σf1 : Fin ((p + n) + 1) → Fin ((N + n) + 2) := Fin.lastCases v1Idx zIdx
  let σf2 : Fin ((p + n) + 1) → Fin ((N + n) + 2) :=
    Fin.lastCases v2Idx (Fin.addCases (fun i ↦ zIdx (Fin.castAdd n i)) yIdx)
  have habs_lt : D.IsDefinable {q : Fin ((N + n) + 2) → ℝ | |q v2Idx - q v1Idx| < q epsIdx} := by
    have h1 : D.IsDefinable {q : Fin ((N + n) + 2) → ℝ | q v2Idx - q v1Idx < q epsIdx} :=
      (poly_le D (X epsIdx) (X v2Idx - X v1Idx)).compl.of_eq (by ext q; simp)
    have h2 : D.IsDefinable {q : Fin ((N + n) + 2) → ℝ | q v1Idx - q v2Idx < q epsIdx} :=
      (poly_le D (X epsIdx) (X v1Idx - X v2Idx)).compl.of_eq (by ext q; simp)
    exact (h1.inter h2).of_eq (Set.ext fun q ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, a⟩, fun ⟨a, b⟩ ↦ ⟨b, by linarith⟩⟩)
  let Vset : Set (Fin (N + n) → ℝ) :=
    {r | ∃ v : Fin 2 → ℝ, Fin.append r v ∘ σf1 ∈ G ∧ Fin.append r v ∘ σf2 ∈ G ∧
      |Fin.append r v v2Idx - Fin.append r v v1Idx| < Fin.append r v epsIdx}
  have hex_v : D.IsDefinable Vset :=
    ((hG.preimage_coord σf1).inter ((hG.preimage_coord σf2).inter habs_lt)).exists_append
  have hcond : D.IsDefinable {r : Fin (N + n) → ℝ |
      Fin.append (splitLeft (Fin.init (Fin.init (splitLeft r)))) (splitRight r) ∈ U ∧
      dist (splitRight (Fin.init (Fin.init (splitLeft r)))) (splitRight r) <
        splitLeft r (Fin.last ((p + n) + 1))} := by
    let τU : Fin (p + n) → Fin (N + n) :=
      Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd n i).castSucc.castSucc)
        (fun j ↦ Fin.natAdd N j)
    let τd : Fin ((n + n) + 1) → Fin (N + n) :=
      Fin.lastCases (Fin.castAdd n (Fin.last ((p + n) + 1)))
        (Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd p i).castSucc.castSucc)
          (fun j ↦ Fin.natAdd N j))
    refine ((hU.preimage_coord τU).inter ((dist_lt D n).preimage_coord τd)).of_eq
      (Set.ext fun r ↦ ?_)
    have h1 :
        r ∘ τU = Fin.append (splitLeft (Fin.init (Fin.init (splitLeft r)))) (splitRight r) := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change r (τU (Fin.castAdd n i)) = _
        dsimp only [τU]; rw [Fin.addCases_left, Fin.append_left]; rfl
      · change r (τU (Fin.natAdd p j)) = _
        dsimp only [τU]; rw [Fin.addCases_right, Fin.append_right]; rfl
    have h2 : splitLeft (Fin.init (r ∘ τd)) = splitRight (Fin.init (Fin.init (splitLeft r))) := by
      ext i; change r (τd (Fin.castAdd n i).castSucc) = _
      dsimp only [τd]; rw [Fin.lastCases_castSucc, Fin.addCases_left]; rfl
    have h3 : splitRight (Fin.init (r ∘ τd)) = splitRight r := by
      ext j; change r (τd (Fin.natAdd n j).castSucc) = _
      dsimp only [τd]; rw [Fin.lastCases_castSucc, Fin.addCases_right]; rfl
    have h4 : (r ∘ τd) (Fin.last (n + n)) = splitLeft r (Fin.last ((p + n) + 1)) := by
      change r (τd (Fin.last (n + n))) = _
      dsimp only [τd]; rw [Fin.lastCases_last]; rfl
    simp only [mem_inter_iff, mem_ofPred_eq, h1, h2, h3, h4]
  let AllY : Set (Fin N → ℝ) := {u | ∀ y : Fin n → ℝ,
    (Fin.append (splitLeft (Fin.init (Fin.init u))) y ∈ U ∧
      dist (splitRight (Fin.init (Fin.init u))) y < u (Fin.last ((p + n) + 1))) →
    Fin.append u y ∈ Vset}
  have hall_y : D.IsDefinable AllY := by
    refine (hcond.compl.union hex_v).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [AllY, mem_ofPred_eq, mem_union, mem_compl_iff, splitLeft_append, splitRight_append,
      or_iff_not_imp_left, not_not]
  have hex_del : D.IsDefinable {s : Fin ((p + n) + 1) → ℝ |
      ∃ δ : ℝ, 0 < δ ∧ Fin.snoc s δ ∈ AllY} :=
    ((const_lt_coord D 0 (Fin.last ((p + n) + 1))).inter hall_y).exists_snoc.of_eq (by ext s; simp)
  have hall_eps : D.IsDefinable {z : Fin (p + n) → ℝ |
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ Fin.snoc (Fin.snoc z ε) δ ∈ AllY} :=
    (((const_lt_coord D 0 (Fin.last (p + n))).compl).union hex_del).forall_snoc.of_eq
      (by ext z; simp [imp_iff_not_or])
  refine (hU.inter hall_eps).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, Metric.continuousWithinAt_iff]
  refine and_congr_right fun hzU ↦ ?_
  have hinner : ∀ ε δ y,
      Fin.append (splitLeft z) y ∈ U →
      (Fin.append (Fin.snoc (Fin.snoc z ε) δ) y ∈ Vset ↔
        |f (Fin.append (splitLeft z) y) - f (Fin.append (splitLeft z) (splitRight z))| < ε) := by
    intro ε δ y hyU
    let r : Fin (N + n) → ℝ := Fin.append (Fin.snoc (Fin.snoc z ε) δ) y
    have hinit1 : ∀ v : Fin 2 → ℝ, Fin.init (Fin.append r v ∘ σf1) = z := fun v ↦ by
      ext k
      change Fin.append r v (σf1 k.castSucc) = z k
      dsimp only [σf1, zIdx, r]
      rw [Fin.lastCases_castSucc, Fin.append_left, Fin.append_left,
        Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hinit2 : ∀ v : Fin 2 → ℝ,
        Fin.init (Fin.append r v ∘ σf2) = Fin.append (splitLeft z) y := fun v ↦ by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change Fin.append r v (σf2 (Fin.castAdd n i).castSucc) = _
        dsimp only [σf2, zIdx, r]
        rw [Fin.lastCases_castSucc, Fin.addCases_left, Fin.append_left, Fin.append_left,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]; rfl
      · change Fin.append r v (σf2 (Fin.natAdd p j).castSucc) = _
        dsimp only [σf2, yIdx, r]
        rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_left, Fin.append_right,
          Fin.append_right]
    have hlast1 : ∀ v : Fin 2 → ℝ, (Fin.append r v ∘ σf1) (Fin.last (p + n)) = v 0 := fun v ↦ by
      change Fin.append r v (σf1 (Fin.last (p + n))) = v 0
      dsimp only [σf1, v1Idx]; rw [Fin.lastCases_last, Fin.append_right]
    have hlast2 : ∀ v : Fin 2 → ℝ, (Fin.append r v ∘ σf2) (Fin.last (p + n)) = v 1 := fun v ↦ by
      change Fin.append r v (σf2 (Fin.last (p + n))) = v 1
      dsimp only [σf2, v2Idx]; rw [Fin.lastCases_last, Fin.append_right]
    have hv1 : ∀ v : Fin 2 → ℝ, Fin.append r v v1Idx = v 0 := fun v ↦ Fin.append_right r v 0
    have hv2 : ∀ v : Fin 2 → ℝ, Fin.append r v v2Idx = v 1 := fun v ↦ Fin.append_right r v 1
    have heps : ∀ v : Fin 2 → ℝ, Fin.append r v epsIdx = ε := fun v ↦ by
      dsimp only [epsIdx, r]
      rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last]
    change (∃ v : Fin 2 → ℝ, (Fin.init (Fin.append r v ∘ σf1) ∈ U ∧
      (Fin.append r v ∘ σf1) (Fin.last (p + n)) = f (Fin.init (Fin.append r v ∘ σf1))) ∧
      (Fin.init (Fin.append r v ∘ σf2) ∈ U ∧
      (Fin.append r v ∘ σf2) (Fin.last (p + n)) = f (Fin.init (Fin.append r v ∘ σf2))) ∧
      |Fin.append r v v2Idx - Fin.append r v v1Idx| < Fin.append r v epsIdx) ↔ _
    simp only [hinit1, hinit2, hlast1, hlast2, hv1, hv2, heps, append_splitLeft_splitRight]
    exact ⟨fun ⟨v, ⟨_, h0⟩, ⟨_, h1⟩, hlt⟩ ↦ h0 ▸ h1 ▸ hlt,
      fun hlt ↦ ⟨![f z, f (Fin.append (splitLeft z) y)], ⟨hzU, rfl⟩, ⟨hyU, rfl⟩, hlt⟩⟩
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  let u : Fin N → ℝ := Fin.snoc (Fin.snoc z ε) δ
  change (∀ y : Fin n → ℝ,
      (Fin.append (splitLeft (Fin.init (Fin.init u))) y ∈ U ∧
        dist (splitRight (Fin.init (Fin.init u))) y < u (Fin.last ((p + n) + 1))) →
      Fin.append u y ∈ Vset) ↔ _
  have hu_init : Fin.init (Fin.init u) = z := by simp [u]
  have hu_last : u (Fin.last ((p + n) + 1)) = δ := by simp [u]
  rw [hu_init, hu_last]
  refine forall_congr' fun y ↦ ?_
  rw [Real.dist_eq, dist_comm y (splitRight z)]
  exact ⟨fun h hyU hyd ↦ (hinner ε δ y hyU).mp (h ⟨hyU, hyd⟩),
    fun h ⟨hyU, hyd⟩ ↦ (hinner ε δ y hyU).mpr (h hyU hyd)⟩

/-- For a definable function `f` on an open definable set `U ⊆ Fin n → ℝ`, the continuity locus
`{x ∈ U | ContinuousAt f x}` is definable. -/
theorem continuousAt_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hUo : IsOpen U) (hf : D.IsDefinableFun U f) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ U ∧ ContinuousAt f x} := by
  let U' : Set (Fin (0 + n) → ℝ) := {z | splitRight z ∈ U}
  have hf' : D.IsDefinableFun U' (fun z ↦ f (splitRight z)) := by
    have hmap : D.IsDefinableMap U' splitRight :=
      ⟨hf.definable_domain.preimage_splitRight,
        fun j ↦ IsDefinableFun.proj (hf.definable_domain.preimage_splitRight) (Fin.natAdd 0 j)⟩
    exact hf.comp_map hmap (fun _ hz ↦ hz)
  refine ((continuousWithinAt_fiber hf').preimage_coord (Fin.cast (Nat.zero_add n))).of_eq
    (Set.ext fun x ↦ ?_)
  have hR : splitRight (x ∘ Fin.cast (Nat.zero_add n)) = x := by ext i; simp [splitRight]
  have hUset : {y : Fin n → ℝ |
      Fin.append (splitLeft (x ∘ Fin.cast (Nat.zero_add n))) y ∈ U'} = U := by
    ext y; simp [U']
  have hfun : (fun y : Fin n → ℝ ↦
      f (splitRight (Fin.append (splitLeft (x ∘ Fin.cast (Nat.zero_add n))) y))) = f := by
    ext y; simp
  change (x ∘ Fin.cast (Nat.zero_add n) ∈ U' ∧
    ContinuousWithinAt (fun y : Fin n → ℝ ↦
      f (splitRight (Fin.append (splitLeft (x ∘ Fin.cast (Nat.zero_add n))) y)))
      {y : Fin n → ℝ | Fin.append (splitLeft (x ∘ Fin.cast (Nat.zero_add n))) y ∈ U'}
      (splitRight (x ∘ Fin.cast (Nat.zero_add n)))) ↔ (x ∈ U ∧ ContinuousAt f x)
  rw [show (x ∘ Fin.cast (Nat.zero_add n) ∈ U') = (x ∈ U) from by simp [U', hR],
    hR, hUset, hfun]
  exact and_congr_right fun hxU ↦
    ⟨fun h ↦ h.continuousAt (hUo.mem_nhds hxU), fun h ↦ h.continuousWithinAt⟩

end IsDefinable

/-! ### Definable Skolem Choice in `Real.OMinimalStructure` -/

private lemma definableFun_lang_add (D : OMinimalStructure) :
    (∅ : Set ℝ).DefinableFun D.lang (fun v : Fin 2 → ℝ ↦ v 0 + v 1) := by
  let R : Set (Fin 3 → ℝ) := {z | z 2 = z 0 + z 1}
  have hR : D.IsDefinable R :=
    (IsDefinable.poly_zero D (X 2 - X 0 - X 1)).of_eq (by
      ext z; simp only [R, mem_ofPred_eq, map_sub, eval_X]; constructor <;> intro h <;> linarith)
  rw [Set.DefinableFun, Set.empty_definable_iff]
  refine ⟨FirstOrder.Language.Relations.formula
    (R := (⟨R, hR⟩ : D.lang.Relations 3))
    ![FirstOrder.Language.Term.var (some (0 : Fin 2)),
      FirstOrder.Language.Term.var (some (1 : Fin 2)),
      FirstOrder.Language.Term.var none], Set.ext fun w ↦ ?_⟩
  simp only [Function.tupleGraph, mem_ofPred_eq, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.Relations.formula, FirstOrder.Language.Relations.boundedFormula,
    FirstOrder.Language.BoundedFormula.Realize]
  change w (some 0) + w (some 1) = w none ↔ w none = w (some 0) + w (some 1)
  exact eq_comm

private lemma one_mem_dcl_lang (D : OMinimalStructure) : (1 : ℝ) ∈ D.lang.dcl ℝ Set.univ := by
  rw [FirstOrder.Language.mem_dcl_iff, Set.Definable₁]
  refine definable_lang_iff.mpr ((IsDefinable.coord_eq_const D (0 : Fin 1) 1).of_eq ?_)
  ext v; simp

/-- **Definable Skolem Map Selection** for `Real.OMinimalStructure`: every definable relation
`S ⊆ Fin (p + m) → ℝ` admits a globally definable selector map `s : (Fin p → ℝ) → (Fin m → ℝ)`
satisfying `Fin.append w (s w) ∈ S` whenever the fiber over `w` is nonempty. -/
theorem exists_definableMap_skolem {D : OMinimalStructure} {p m : ℕ}
    {S : Set (Fin (p + m) → ℝ)} (hS : D.IsDefinable S) :
    ∃ s : (Fin p → ℝ) → (Fin m → ℝ), D.IsDefinableMap Set.univ s ∧
      ∀ w : Fin p → ℝ, (∃ x : Fin m → ℝ, Fin.append w x ∈ S) → Fin.append w (s w) ∈ S := by
  let e : Fin p ⊕ Fin m ≃ Fin (p + m) := finSumFinEquiv
  let R : Set (Fin p ⊕ Fin m → ℝ) := {u | u ∘ e.symm ∈ S}
  have hR : (Set.univ : Set ℝ).Definable D.lang R :=
    (definable_lang_iff.mpr hS).preimage_comp e.symm
  obtain ⟨s, hs_map, hs_sel⟩ := FirstOrder.Language.exists_definableMap_skolem
    (definableFun_lang_add D) (fun z ↦ ⟨z / 2, add_halves z⟩)
    ⟨1, one_mem_dcl_lang D, one_pos⟩ m hR
  refine ⟨s, ⟨IsDefinable.univ D p, fun j ↦ ?_⟩, fun w ⟨x, hx⟩ ↦ ?_⟩
  · have hgj : (Set.univ : Set ℝ).Definable D.lang
        {z : Fin (p + 1) → ℝ | z (Fin.last p) = s (Fin.init z) j} := by
      let σ : Option (Fin p) → Fin (p + 1) := Option.elim' (Fin.last p) Fin.castSucc
      have hpre := (hs_map j).preimage_comp σ
      convert hpre using 1
      ext z
      change (z (Fin.last p) = s (Fin.init z) j) ↔ (s (fun i ↦ z (σ (some i))) j = z (σ none))
      simp only [σ, Option.elim']
      exact eq_comm
    exact (definable_lang_iff.mp hgj).of_eq (by ext z; simp)
  · have hEq : ∀ y : Fin m → ℝ, Sum.elim w y ∘ e.symm = Fin.append w y := fun y ↦ by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [e, Fin.append_left]
      · simp [e, Fin.append_right]
    have hne : ∃ y : Fin m → ℝ, Sum.elim w y ∈ R := ⟨x, by simpa [R, hEq x] using hx⟩
    simpa [R, hEq (s w)] using hs_sel w hne

/-- **Definable Skolem Function Selection** for `Real.OMinimalStructure`: every definable relation
`S ⊆ Fin (p + 1) → ℝ` admits a globally definable selector function `s : (Fin p → ℝ) → ℝ`
satisfying `Fin.snoc w (s w) ∈ S` whenever the fiber over `w` is nonempty. -/
theorem exists_definableFun_skolem {D : OMinimalStructure} {p : ℕ}
    {S : Set (Fin (p + 1) → ℝ)} (hS : D.IsDefinable S) :
    ∃ s : (Fin p → ℝ) → ℝ, D.IsDefinableFun Set.univ s ∧
      ∀ w : Fin p → ℝ, (∃ t : ℝ, Fin.snoc w t ∈ S) → Fin.snoc w (s w) ∈ S := by
  obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem (p := p) (m := 1) hS
  refine ⟨fun w ↦ s w 0, hs_map.2 0, fun w ⟨t, ht⟩ ↦ ?_⟩
  have hsnoc : ∀ r : Fin 1 → ℝ, Fin.append w r = Fin.snoc w (r 0) := fun r ↦ by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change Fin.append w r (Fin.natAdd p 0) = _; simp [Fin.append_right]
    · change Fin.append w r (Fin.castAdd 1 i) = _; simp [Fin.append_left]
  rw [← hsnoc (s w)]
  exact hs_sel w ⟨![t], by simpa [hsnoc ![t]] using ht⟩

/-! ### Partial Derivatives and 1D/Multivariable Smoothness -/

/-- The `i`-th partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)

namespace IsDefinable

variable {D : OMinimalStructure}

/-- For a definable function `f` on an open definable set `U ⊆ Fin n → ℝ` and coordinate
`i : Fin n`, the graph `{Fin.snoc x v | x ∈ U ∧ HasDerivAt (fun t ↦ f (update x i t)) v (x i)}`
is definable. -/
theorem hasPartialDerivAt_graph {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hUo : IsOpen U) (hf : D.IsDefinableFun U f) (i : Fin n) :
    D.IsDefinable {z : Fin (n + 1) → ℝ |
      Fin.init z ∈ U ∧ HasDerivAt (fun t : ℝ ↦ f (Function.update (Fin.init z) i t))
        (z (Fin.last n)) (Fin.init z i)} := by
  have hU : D.IsDefinable U := hf.definable_domain
  let G : Set (Fin (n + 1) → ℝ) := {w | Fin.init w ∈ U ∧ w (Fin.last n) = f (Fin.init w)}
  have hG : D.IsDefinable G := hf
  let N := (((n + 1) + 1) + 1) + 1
  let zIdx : Fin (n + 1) → Fin (N + 2) := fun k ↦ Fin.castAdd 2 k.castSucc.castSucc.castSucc
  let xIdx : Fin n → Fin (N + 2) := fun j ↦ zIdx j.castSucc
  let dIdx : Fin (N + 2) := zIdx (Fin.last n)
  let epsIdx : Fin (N + 2) := Fin.castAdd 2 (Fin.last (n + 1)).castSucc.castSucc
  let tIdx : Fin (N + 2) := Fin.castAdd 2 (Fin.last (((n + 1) + 1) + 1))
  let v0Idx : Fin (N + 2) := Fin.natAdd N 0
  let v1Idx : Fin (N + 2) := Fin.natAdd N 1
  let σft : Fin (n + 1) → Fin (N + 2) :=
    Fin.lastCases v0Idx (fun j ↦ if j = i then tIdx else xIdx j)
  let σfx : Fin (n + 1) → Fin (N + 2) := Fin.lastCases v1Idx xIdx
  have hsq_le : D.IsDefinable {q : Fin (N + 2) → ℝ |
      (q v0Idx - q v1Idx - q dIdx * (q tIdx - q (xIdx i))) ^ 2 ≤
        (q epsIdx * (q tIdx - q (xIdx i))) ^ 2} :=
    (poly_le D ((X v0Idx - X v1Idx - X dIdx * (X tIdx - X (xIdx i))) ^ 2)
      ((X epsIdx * (X tIdx - X (xIdx i))) ^ 2)).of_eq (by ext q; simp)
  let Pset : Set (Fin N → ℝ) := {u |
    ∃ v : Fin 2 → ℝ, Fin.append u v ∘ σft ∈ G ∧ Fin.append u v ∘ σfx ∈ G ∧
      (Fin.append u v v0Idx - Fin.append u v v1Idx -
        Fin.append u v dIdx * (Fin.append u v tIdx - Fin.append u v (xIdx i))) ^ 2 ≤
        (Fin.append u v epsIdx * (Fin.append u v tIdx - Fin.append u v (xIdx i))) ^ 2}
  have hP : D.IsDefinable Pset :=
    ((hG.preimage_coord σft).inter ((hG.preimage_coord σfx).inter hsq_le)).exists_append
  let xN : Fin n → Fin N := fun j ↦ j.castSucc.castSucc.castSucc.castSucc
  let delN : Fin N := (Fin.last ((n + 1) + 1)).castSucc
  let tN : Fin N := Fin.last (((n + 1) + 1) + 1)
  let Hset : Set (Fin N → ℝ) :=
    {u | u tN ≠ u (xN i) ∧ u (xN i) - u delN < u tN ∧ u tN < u (xN i) + u delN}
  have hH : D.IsDefinable Hset := by
    have hne : D.IsDefinable {u : Fin N → ℝ | u tN ≠ u (xN i)} := (eq_coord D tN (xN i)).compl
    have hlo : D.IsDefinable {u : Fin N → ℝ | u (xN i) - u delN < u tN} :=
      (poly_le D (X tN) (X (xN i) - X delN)).compl.of_eq (by ext u; simp)
    have hhi : D.IsDefinable {u : Fin N → ℝ | u tN < u (xN i) + u delN} :=
      (poly_le D (X (xN i) + X delN) (X tN)).compl.of_eq (by ext u; simp)
    exact (hne.inter (hlo.inter hhi)).of_eq (by ext u; simp [Hset])
  have hall_t := (hH.compl.union hP).forall_snoc
  have hex_del := ((const_lt_coord D 0 (Fin.last ((n + 1) + 1))).inter hall_t).exists_snoc
  have hall_eps := (((const_lt_coord D 0 (Fin.last (n + 1))).compl).union hex_del).forall_snoc
  refine ((hU.preimage_coord Fin.castSucc).inter hall_eps).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.snoc_last,
    or_iff_not_imp_left, not_not]
  change (Fin.init z ∈ U ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t ∈ Hset →
      Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t ∈ Pset) ↔ _
  refine and_congr_right fun hxU ↦ ?_
  let x : Fin n → ℝ := Fin.init z
  let g : ℝ → ℝ := fun t ↦ f (Function.update x i t)
  have hP_iff : ∀ ε δ t,
      Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t ∈ Pset ↔
      (Function.update x i t ∈ U ∧
        (g t - g (x i) - z (Fin.last n) * (t - x i)) ^ 2 ≤ (ε * (t - x i)) ^ 2) := by
    intro ε δ t
    let u : Fin N → ℝ := Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t
    have hft : ∀ v : Fin 2 → ℝ,
        Fin.init (Fin.append u v ∘ σft) = Function.update x i t := fun v ↦ by
      ext j
      change Fin.append u v (σft j.castSucc) = _
      dsimp only [σft]
      rw [Fin.lastCases_castSucc]
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, tIdx, u, Function.update_self]
        rw [Fin.append_left, Fin.snoc_last]
      · simp only [hji, ite_false, xIdx, zIdx, u, x, Function.update_of_ne hji]
        rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have hfx : ∀ v : Fin 2 → ℝ, Fin.init (Fin.append u v ∘ σfx) = x := fun v ↦ by
      ext j
      change Fin.append u v (σfx j.castSucc) = x j
      dsimp only [σfx, xIdx, zIdx, u, x]
      rw [Fin.lastCases_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc]; rfl
    have hlt0 : ∀ v : Fin 2 → ℝ, (Fin.append u v ∘ σft) (Fin.last n) = v 0 := fun v ↦ by
      change Fin.append u v (σft (Fin.last n)) = v 0
      dsimp only [σft, v0Idx]; rw [Fin.lastCases_last, Fin.append_right]
    have hlt1 : ∀ v : Fin 2 → ℝ, (Fin.append u v ∘ σfx) (Fin.last n) = v 1 := fun v ↦ by
      change Fin.append u v (σfx (Fin.last n)) = v 1
      dsimp only [σfx, v1Idx]; rw [Fin.lastCases_last, Fin.append_right]
    have hv0 : ∀ v : Fin 2 → ℝ, Fin.append u v v0Idx = v 0 := fun v ↦ Fin.append_right u v 0
    have hv1 : ∀ v : Fin 2 → ℝ, Fin.append u v v1Idx = v 1 := fun v ↦ Fin.append_right u v 1
    have hd : ∀ v : Fin 2 → ℝ, Fin.append u v dIdx = z (Fin.last n) := fun v ↦ by
      dsimp only [dIdx, zIdx, u]
      rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have ht : ∀ v : Fin 2 → ℝ, Fin.append u v tIdx = t := fun v ↦ by
      dsimp only [tIdx, u]; rw [Fin.append_left, Fin.snoc_last]
    have hxi : ∀ v : Fin 2 → ℝ, Fin.append u v (xIdx i) = x i := fun v ↦ by
      dsimp only [xIdx, zIdx, x, u]
      rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have heps : ∀ v : Fin 2 → ℝ, Fin.append u v epsIdx = ε := fun v ↦ by
      dsimp only [epsIdx, u]
      rw [Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    change (∃ v : Fin 2 → ℝ, (Fin.init (Fin.append u v ∘ σft) ∈ U ∧
      (Fin.append u v ∘ σft) (Fin.last n) = f (Fin.init (Fin.append u v ∘ σft))) ∧
      (Fin.init (Fin.append u v ∘ σfx) ∈ U ∧
      (Fin.append u v ∘ σfx) (Fin.last n) = f (Fin.init (Fin.append u v ∘ σfx))) ∧
      (Fin.append u v v0Idx - Fin.append u v v1Idx -
        Fin.append u v dIdx * (Fin.append u v tIdx - Fin.append u v (xIdx i))) ^ 2 ≤
        (Fin.append u v epsIdx * (Fin.append u v tIdx - Fin.append u v (xIdx i))) ^ 2) ↔ _
    simp only [hft, hfx, hlt0, hlt1, hv0, hv1, hd, ht, hxi, heps]
    have hgxi : g (x i) = f x := by simp [g]
    rw [hgxi]
    refine ⟨fun ⟨v, ⟨htu, h0⟩, ⟨_, h1⟩, hsq⟩ ↦ ⟨htu, ?_⟩,
      fun ⟨htu, hsq⟩ ↦ ⟨![g t, f x], ⟨htu, rfl⟩, ⟨hxU, rfl⟩, hsq⟩⟩
    dsimp only [g]
    rw [← h0, ← h1]
    exact hsq
  have hH_iff : ∀ ε δ t,
      Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t ∈ Hset ↔
      (t ≠ x i ∧ x i - δ < t ∧ t < x i + δ) := fun ε δ t ↦ by
    let u : Fin N → ℝ := Fin.snoc (Fin.snoc (Fin.snoc z ε) δ) t
    change (u tN ≠ u (xN i) ∧ u (xN i) - u delN < u tN ∧ u tN < u (xN i) + u delN) ↔ _
    have hu_t : u tN = t := by dsimp only [u, tN]; rw [Fin.snoc_last]
    have hu_x : u (xN i) = x i := by
      dsimp only [u, xN, x]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have hu_d : u delN = δ := by dsimp only [u, delN]; rw [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hu_t, hu_x, hu_d]
  have hslope : ∀ t ≠ x i, (g t - g (x i)) / (t - x i) - z (Fin.last n) =
      (g t - g (x i) - z (Fin.last n) * (t - x i)) / (t - x i) := fun t hne ↦ by
    have : t - x i ≠ 0 := sub_ne_zero.mpr hne; field_simp
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun hall ε hε ↦ ?_, fun hderiv ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδt⟩ := hall (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t hne htd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at htd
    obtain ⟨_, hsq⟩ := (hP_iff _ _ _).mp
      (hδt t ((hH_iff _ _ _).mpr ⟨hne, by linarith, by linarith⟩))
    have habs : |g t - g (x i) - z (Fin.last n) * (t - x i)| ≤ ε / 2 * |t - x i| := by
      simpa only [abs_mul, abs_of_pos (half_pos hε)] using sq_le_sq.mp hsq
    rw [Real.dist_eq, slope_def_field, hslope t hne, abs_div]
    linarith [(div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr habs]
  · obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    obtain ⟨δ₁, hδ₁, hδ₁t⟩ := hderiv ε hε
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t htH ↦ ?_⟩
    obtain ⟨hne, hlo, hhi⟩ := (hH_iff _ _ _).mp htH
    have htdist : dist t (x i) < min δ₀ δ₁ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hlt := hδ₁t hne (lt_of_lt_of_le htdist (min_le_right _ _))
    rw [Real.dist_eq, slope_def_field, hslope t hne, abs_div,
      div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))] at hlt
    have hupdU : Function.update x i t ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hδ₀]
      intro j
      by_cases hji : j = i
      · subst hji; simpa using lt_of_lt_of_le htdist (min_le_left _ _)
      · simpa [hji] using hδ₀
    exact (hP_iff _ _ _).mpr ⟨hupdU,
      sq_le_sq.mpr (by rw [abs_mul, abs_of_pos hε]; exact hlt.le)⟩

/-- For a definable function `f` on an open definable set `U ⊆ Fin n → ℝ`, the domain of
existence of the `i`-th partial derivative is definable. -/
theorem differentiableAt_partial {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hUo : IsOpen U) (hf : D.IsDefinableFun U f) (i : Fin n) :
    D.IsDefinable {x : Fin n → ℝ |
      x ∈ U ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)} := by
  refine (hasPartialDerivAt_graph hUo hf i).exists_snoc.of_eq (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun ⟨_, hxU, hd⟩ ↦ ⟨hxU, hd.differentiableAt⟩,
    fun ⟨hxU, hd⟩ ↦ ⟨partialDeriv i f x, hxU, hd.hasDerivAt⟩⟩

end IsDefinable

/-- For a definable function `f` on an open definable set `U ⊆ Fin n → ℝ`, its `i`-th partial
derivative is definable on the locus where it exists. -/
theorem IsDefinableFun.partialDeriv {D : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hUo : IsOpen U) (hf : D.IsDefinableFun U f) (i : Fin n) :
    D.IsDefinableFun {x : Fin n → ℝ |
      x ∈ U ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)}
      (OMinimalStructure.partialDeriv i f) := by
  refine (IsDefinable.hasPartialDerivAt_graph hUo hf i).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨hxU, hd⟩ ↦ ⟨⟨hxU, hd.differentiableAt⟩, hd.deriv.symm⟩,
    fun ⟨⟨hxU, hd⟩, heq⟩ ↦ ⟨hxU, heq.symm ▸ hd.hasDerivAt⟩⟩

/-! ### 1D Piecewise Regularity and Multivariable `C¹`/`C²` Criteria -/

private lemma definableFun_lang_of_fin_one {D : OMinimalStructure} {U : Set (Fin 1 → ℝ)}
    {f : ℝ → ℝ} (hf : D.IsDefinableFun U (fun x ↦ f (x 0))) :
    (Set.univ : Set ℝ).DefinableFun D.lang
      (fun x : Fin 1 → ℝ ↦ by classical exact if x ∈ U then f (x 0) else 0) := by
  classical
  have hdef : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ if x ∈ U then f (x 0) else 0) := by
    have hUc : D.IsDefinable Uᶜ := hf.definable_domain.compl
    have hUeq : U ∪ Uᶜ = Set.univ := union_compl_self U
    rw [← hUeq]
    exact IsDefinableFun.glue hf (IsDefinableFun.const hUc 0)
      (fun x hx ↦ by simp [hx]) (fun x hx ↦ by simp [hx.2])
  rw [Set.DefinableFun]
  have hlang : (Set.univ : Set ℝ).Definable D.lang
      {z : Fin 2 → ℝ | z (Fin.last 1) = if Fin.init z ∈ U then f (Fin.init z 0) else 0} :=
    definable_lang_iff.mpr (hdef.of_eq (by ext z; simp))
  let σ : Fin 2 → Option (Fin 1) := ![some 0, none]
  convert hlang.preimage_comp σ using 1
  ext w
  have h0 : (fun i : Fin 1 ↦ w (σ i.castSucc)) = (fun i ↦ w (some i)) := by
    ext i; fin_cases i; rfl
  change ((if (fun i ↦ w (some i)) ∈ U then f (w (some 0)) else 0) = w none) ↔
    (w (σ (Fin.last 1)) = if Fin.init (w ∘ σ) ∈ U then f (Fin.init (w ∘ σ) 0) else 0)
  have hinit : Fin.init (w ∘ σ) = fun i ↦ w (some i) := h0
  rw [hinit]
  change ((if (fun i ↦ w (some i)) ∈ U then f (w (some 0)) else 0) = w none) ↔
    (w none = if (fun i ↦ w (some i)) ∈ U then f (w (some 0)) else 0)
  exact eq_comm

/-- A definable unary function `f : ℝ → ℝ` on an open definable set `U ⊆ Fin 1 → ℝ` fails to be
differentiable at only finitely many points of `U`. -/
theorem finite_not_differentiableAt_of_isDefinableFun {D : OMinimalStructure}
    {U : Set (Fin 1 → ℝ)} {f : ℝ → ℝ} (hUo : IsOpen U)
    (hf : D.IsDefinableFun U (fun x ↦ f (x 0))) :
    {t : ℝ | ![t] ∈ U ∧ ¬ DifferentiableAt ℝ f t}.Finite := by
  classical
  let S : Set (Fin 1 → ℝ) := {x | x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0)}
  have hS_def : D.IsDefinable S := by
    have hdiff := IsDefinable.differentiableAt_partial hUo hf 0
    refine (hf.definable_domain.sdiff hdiff).of_eq (Set.ext fun x ↦ ?_)
    have hupd : (fun t : ℝ ↦ f (Function.update x 0 t 0)) = f := by ext t; simp
    change (x ∈ U ∧ ¬ (x ∈ U ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x 0 t 0)) (x 0))) ↔
      (x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0))
    rw [hupd]; tauto
  have hS_fupi :
      ({t : ℝ | ![t] ∈ U ∧ ¬ DifferentiableAt ℝ f t}).IsFiniteUnionOfPointsAndIntervals := by
    convert hS_def.isFiniteUnionOfPointsAndIntervals_fin_one using 1
    ext t; simp [S]
  by_contra hinf
  obtain ⟨a, b, hab, hsub⟩ := hS_fupi.infinite_iff_exists_Ioo_subset.mp hinf
  let g : ℝ → ℝ := fun t ↦ if ![t] ∈ U then f t else 0
  have hg_def : (Set.univ : Set ℝ).DefinableFun D.lang (fun x : Fin 1 → ℝ ↦ g (x 0)) := by
    convert definableFun_lang_of_fin_one hf using 1
    ext x; simp [g, show ![x 0] = x from by ext i; fin_cases i; rfl]
  obtain ⟨P, 𝒥, hpart⟩ :=
    FirstOrder.Language.exists_isContinuousMonotonicityPartition_of_definableFun
      hg_def (Set.IsOpenIntervalOrRay.Ioo a b)
  have hIoo_sub : Set.Ioo a b ⊆ P ∪ ⋃₀ 𝒥 := by rw [← hpart.isMonotonicityPartition.eq_union]
  have hJ_nonempty : ∃ J ∈ 𝒥, J.Nonempty := by
    by_contra hnone
    push Not at hnone
    have hsubP : Set.Ioo a b ⊆ P := fun t ht ↦
      (hIoo_sub ht).elim id fun ⟨J, hJ, htJ⟩ ↦ False.elim (by rw [hnone J hJ] at htJ; exact htJ)
    exact (Set.Ioo_infinite hab) (hpart.isMonotonicityPartition.finite_points.subset hsubP)
  obtain ⟨J, hJ, ⟨t₀, ht₀⟩⟩ := hJ_nonempty
  have hJopen : IsOpen J := by
    rcases hpart.isMonotonicityPartition.isOpenIntervalOrRay_of_mem hJ with
      rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl⟩ <;>
      simp [isOpen_Iio, isOpen_Ioi, isOpen_Ioo]
  have hJsub : J ⊆ Set.Ioo a b := hpart.isMonotonicityPartition.subset_of_mem hJ
  have hJ_pos : MeasureTheory.volume J ≠ 0 :=
    (hJopen.measure_pos MeasureTheory.volume ⟨t₀, ht₀⟩).ne'
  have hge_eq : Set.EqOn g f J := fun t ht ↦ by simp [g, (hsub (hJsub ht)).1]
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ J → DifferentiableAt ℝ g t := by
    rcases hpart.isMonotonicityPartition.isConstOrStrictMonoOn_of_mem hJ with
      ⟨c, hc⟩ | hmono | hanti
    · exact Filter.Eventually.of_forall fun t ht ↦
        ((hasDerivAt_const t c).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hJopen.mem_nhds ht) fun s hs ↦ hc s hs)).differentiableAt
    · exact hmono.monotoneOn.ae_differentiableWithinAt_of_mem.mono fun t h ht ↦
        (h ht).differentiableAt (hJopen.mem_nhds ht)
    · have hmono_neg : MonotoneOn (fun s ↦ -g s) J :=
        fun _ hx _ hy hxy ↦ neg_le_neg (hanti.antitoneOn hx hy hxy)
      exact hmono_neg.ae_differentiableWithinAt_of_mem.mono fun t h ht ↦ by
        simpa using ((h ht).differentiableAt (hJopen.mem_nhds ht)).neg
  have hnull : MeasureTheory.volume J = 0 := by
    rw [MeasureTheory.ae_iff] at hae
    refine MeasureTheory.measure_mono_null (fun t ht ↦ ?_) hae
    simp only [mem_ofPred_eq, not_imp]
    refine ⟨ht, fun hd ↦ (hsub (hJsub ht)).2 ?_⟩
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJopen.mem_nhds ht) fun s hs ↦ (hge_eq hs).symm)
  exact hJ_pos hnull

/-- A definable unary function `f : ℝ → ℝ` on an open definable set `U ⊆ Fin 1 → ℝ` fails to be
continuous at only finitely many points of `U`. -/
theorem finite_not_continuousAt_of_isDefinableFun {D : OMinimalStructure}
    {U : Set (Fin 1 → ℝ)} {f : ℝ → ℝ} (hUo : IsOpen U)
    (hf : D.IsDefinableFun U (fun x ↦ f (x 0))) :
    {t : ℝ | ![t] ∈ U ∧ ¬ ContinuousAt f t}.Finite :=
  (finite_not_differentiableAt_of_isDefinableFun hUo hf).subset fun _ ⟨h1, h2⟩ ↦
    ⟨h1, fun hd ↦ h2 hd.continuousAt⟩

/-- A definable unary function `f : ℝ → ℝ` on an open definable set `U ⊆ Fin 1 → ℝ` fails to be
`C¹` at only finitely many points of `U`. -/
theorem finite_not_contDiffAt_one_of_isDefinableFun {D : OMinimalStructure}
    {U : Set (Fin 1 → ℝ)} {f : ℝ → ℝ} (hUo : IsOpen U)
    (hf : D.IsDefinableFun U (fun x ↦ f (x 0))) :
    {t : ℝ | ![t] ∈ U ∧ ¬ ContDiffAt ℝ 1 f t}.Finite := by
  have hfin1 := finite_not_differentiableAt_of_isDefinableFun hUo hf
  let E₁ : Set (Fin 1 → ℝ) := {x | x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0)}
  have hE₁_fin : E₁.Finite := by
    refine (hfin1.image (fun t : ℝ ↦ ![t])).subset fun x hx ↦ ?_
    refine ⟨x 0, ?_, by ext i; fin_cases i; rfl⟩
    have hx' : x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0) := hx
    simpa [show ![x 0] = x from by ext i; fin_cases i; rfl] using hx'
  let U₁ : Set (Fin 1 → ℝ) := U \ E₁
  have hU₁_open : IsOpen U₁ := hUo.sdiff hE₁_fin.isClosed
  have hf'_def : D.IsDefinableFun U₁ (fun x ↦ deriv f (x 0)) := by
    have hpd := IsDefinableFun.partialDeriv hUo hf 0
    have hupd : ∀ x : Fin 1 → ℝ, (fun t : ℝ ↦ f (Function.update x 0 t 0)) = f := fun _ ↦ by
      ext t; simp
    have hdom : {x : Fin 1 → ℝ | x ∈ U ∧ DifferentiableAt ℝ
        (fun t : ℝ ↦ f (Function.update x 0 t 0)) (x 0)} = U₁ := by
      ext x
      change (x ∈ U ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x 0 t 0)) (x 0)) ↔
        (x ∈ U ∧ ¬ (x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0)))
      rw [hupd]; tauto
    rw [hdom] at hpd
    exact hpd.congr fun x _ ↦ by simp [partialDeriv]
  have hfin2 := finite_not_continuousAt_of_isDefinableFun hU₁_open hf'_def
  refine (hfin1.union hfin2).subset fun t ⟨htU, hnc⟩ ↦ ?_
  by_cases hd : DifferentiableAt ℝ f t
  · right
    refine ⟨⟨htU, fun h ↦ h.2 hd⟩, fun hc ↦ hnc ?_⟩
    have hE2_closed : IsClosed {s : ℝ | ![s] ∈ U₁ ∧ ¬ ContinuousAt (deriv f) s} := hfin2.isClosed
    have hVopen :
        IsOpen ({s : ℝ | ![s] ∈ U₁} \ {s : ℝ | ![s] ∈ U₁ ∧ ¬ ContinuousAt (deriv f) s}) :=
      (hU₁_open.preimage (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)).sdiff
        hE2_closed
    have htV : t ∈ {s : ℝ | ![s] ∈ U₁} \ {s : ℝ | ![s] ∈ U₁ ∧ ¬ ContinuousAt (deriv f) s} :=
      ⟨⟨htU, fun h ↦ h.2 hd⟩, fun h ↦ h.2 hc⟩
    have hcdOn : ContDiffOn ℝ 1 f
        ({s : ℝ | ![s] ∈ U₁} \ {s : ℝ | ![s] ∈ U₁ ∧ ¬ ContinuousAt (deriv f) s}) := by
      rw [contDiffOn_one_iff_derivWithin hVopen.uniqueDiffOn]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hs1 : DifferentiableAt ℝ f s := by
          by_contra hnd; exact hs.1.2 ⟨hs.1.1, hnd⟩
        exact hs1.differentiableWithinAt
      · have hs2 : ContinuousAt (deriv f) s := by
          by_contra hnc'; exact hs.2 ⟨hs.1, hnc'⟩
        exact (hs2.continuousWithinAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds (hVopen.mem_nhds hs))
            fun r hr ↦ derivWithin_of_isOpen hVopen hr)
          (derivWithin_of_isOpen hVopen hs)
    exact hcdOn.contDiffAt (hVopen.mem_nhds htV)
  · exact Or.inl ⟨htU, hd⟩

/-- **Multivariable `HasFDerivAt` from continuous partial derivatives**: if `f : (Fin n → ℝ) → ℝ`
has all `n` partial derivatives on an open neighborhood `W` of `x`, and each partial derivative is
continuous at `x`, then `f` is Fréchet differentiable at `x` with derivative
`∑ i, g i x • ContinuousLinearMap.proj i`. -/
theorem hasFDerivAt_of_continuousAt_partialDeriv {n : ℕ} {W : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : Fin n → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hWo : IsOpen W) (hxW : x ∈ W)
    (hpd : ∀ y ∈ W, ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ f (Function.update y i t)) (g i y) (y i))
    (hgc : ∀ i : Fin n, ContinuousAt (g i) x) :
    HasFDerivAt f
      (∑ i : Fin n, g i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hWo x hxW
  have hc_pos : 0 < c / (n + 1 : ℝ) := div_pos hc (by positivity)
  have hδi : ∀ i : Fin n, ∃ δ > (0 : ℝ),
      ∀ y : Fin n → ℝ, dist y x < δ → |g i y - g i x| < c / (n + 1 : ℝ) := fun i ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hgc i) (c / (n + 1 : ℝ)) hc_pos
    exact ⟨δ, hδ, fun y hy ↦ by simpa only [Real.dist_eq] using h hy⟩
  choose δf hδf_pos hδf using hδi
  let gδ : Fin (n + 1) → ℝ := Fin.lastCases δ₀ δf
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty gδ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    rw [Finset.lt_inf'_iff]
    intro k _
    dsimp only [gδ]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa using hδ₀
    · simpa using hδf_pos i
  have hδ_le0 : δ ≤ δ₀ :=
    (Finset.inf'_le gδ (Finset.mem_univ (Fin.last n))).trans_eq Fin.lastCases_last
  have hδ_lei : ∀ i : Fin n, δ ≤ δf i := fun i ↦
    (Finset.inf'_le gδ (Finset.mem_univ i.castSucc)).trans_eq (Fin.lastCases_castSucc i)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  let p : Fin (n + 1) → (Fin n → ℝ) := fun k j ↦ if j.1 < k.1 then x j + h j else x j
  have hp0 : p 0 = x := by ext j; simp [p]
  have hpn : p (Fin.last n) = x + h := by
    ext j; simp [p, j.isLt]
  have hp_step : ∀ k : Fin n,
      p k.succ = Function.update (p k.castSucc) k (x k + h k) ∧
      p k.castSucc k = x k := fun k ↦ by
    refine ⟨funext fun j ↦ ?_, by simp [p]⟩
    by_cases hjk : j = k
    · subst hjk; simp [p]
    · simp only [p, Fin.val_succ, Fin.val_castSucc, Function.update_of_ne hjk]
      have hiff : j.1 < k.1 + 1 ↔ j.1 < k.1 := by
        have hne : j.1 ≠ k.1 := fun heq ↦ hjk (Fin.ext heq)
        omega
      simp [hiff]
  have hstep_mvt : ∀ k : Fin n, ∃ q : Fin n → ℝ,
      dist q x ≤ ‖h‖ ∧ f (p k.succ) - f (p k.castSucc) = g k q * h k := fun k ↦ by
    rcases lt_trichotomy (h k) 0 with hneg | hzero | hpos
    · have hlt : x k + h k < x k := by linarith
      have hseg_in : ∀ t ∈ Set.Icc (x k + h k) (x k), Function.update (p k.castSucc) k t ∈ W := by
        intro t ht
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₀]
        intro j
        by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self, Real.dist_eq]
          have hle : |t - x j| ≤ |h j| := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2, abs_of_neg hneg]
          exact lt_of_le_of_lt (hle.trans (norm_le_pi_norm h j)) (hh.trans_le hδ_le0)
        · rw [Function.update_of_ne hjk]
          simp only [p, Fin.val_castSucc]
          split_ifs
          · rw [Real.dist_eq, add_sub_cancel_left]
            exact lt_of_le_of_lt (norm_le_pi_norm h j) (hh.trans_le hδ_le0)
          · simpa using hδ₀
      have hderiv_all : ∀ t ∈ Set.Icc (x k + h k) (x k),
          HasDerivAt (fun s ↦ f (Function.update (p k.castSucc) k s))
            (g k (Function.update (p k.castSucc) k t)) t := fun t ht ↦ by
        have h1 := hpd (Function.update (p k.castSucc) k t) (hseg_in t ht) k
        simpa only [Function.update_idem, Function.update_self] using h1
      have hcont : ContinuousOn (fun t ↦ f (Function.update (p k.castSucc) k t))
          (Set.Icc (x k + h k) (x k)) := fun t ht ↦
        (hderiv_all t ht).continuousAt.continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (x k + h k) (x k),
          HasDerivAt (fun s ↦ f (Function.update (p k.castSucc) k s))
            (g k (Function.update (p k.castSucc) k t)) t :=
        fun t ht ↦ hderiv_all t (Set.Ioo_subset_Icc_self ht)
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ f (Function.update (p k.castSucc) k s))
        (fun s ↦ g k (Function.update (p k.castSucc) k s)) hlt hcont hderiv
      refine ⟨Function.update (p k.castSucc) k t, ?_, ?_⟩
      · rw [dist_pi_le_iff (norm_nonneg h)]
        intro j
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self, Real.dist_eq]
          have : |t - x j| ≤ |h j| := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2, abs_of_neg hneg]
          exact this.trans (norm_le_pi_norm h j)
        · rw [Function.update_of_ne hjk]; simp only [p, Fin.val_castSucc]; split_ifs
          · rw [Real.dist_eq, add_sub_cancel_left]; exact norm_le_pi_norm h j
          · simp [norm_nonneg]
      · have hne : x k - (x k + h k) ≠ 0 := by linarith
        have hmul : g k (Function.update (p k.castSucc) k t) * (x k - (x k + h k)) =
            f (Function.update (p k.castSucc) k (x k)) -
            f (Function.update (p k.castSucc) k (x k + h k)) := by
          rw [hslope, div_mul_cancel₀ _ hne]
        have hfxk : Function.update (p k.castSucc) k (x k) = p k.castSucc := by
          rw [← (hp_step k).2, Function.update_eq_self]
        rw [(hp_step k).1]
        rw [hfxk] at hmul
        linarith
    · refine ⟨x, by simp [norm_nonneg], ?_⟩
      have hEq : p k.succ = p k.castSucc := by
        rw [(hp_step k).1, hzero, add_zero, ← (hp_step k).2, Function.update_eq_self]
      rw [hEq, hzero, sub_self, mul_zero]
    · have hlt : x k < x k + h k := by linarith
      have hseg_in : ∀ t ∈ Set.Icc (x k) (x k + h k), Function.update (p k.castSucc) k t ∈ W := by
        intro t ht
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₀]
        intro j
        by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self, Real.dist_eq]
          have hle : |t - x j| ≤ |h j| := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2, abs_of_pos hpos]
          exact lt_of_le_of_lt (hle.trans (norm_le_pi_norm h j)) (hh.trans_le hδ_le0)
        · rw [Function.update_of_ne hjk]
          simp only [p, Fin.val_castSucc]
          split_ifs
          · rw [Real.dist_eq, add_sub_cancel_left]
            exact lt_of_le_of_lt (norm_le_pi_norm h j) (hh.trans_le hδ_le0)
          · simpa using hδ₀
      have hderiv_all : ∀ t ∈ Set.Icc (x k) (x k + h k),
          HasDerivAt (fun s ↦ f (Function.update (p k.castSucc) k s))
            (g k (Function.update (p k.castSucc) k t)) t := fun t ht ↦ by
        have h1 := hpd (Function.update (p k.castSucc) k t) (hseg_in t ht) k
        simpa only [Function.update_idem, Function.update_self] using h1
      have hcont : ContinuousOn (fun t ↦ f (Function.update (p k.castSucc) k t))
          (Set.Icc (x k) (x k + h k)) := fun t ht ↦
        (hderiv_all t ht).continuousAt.continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (x k) (x k + h k),
          HasDerivAt (fun s ↦ f (Function.update (p k.castSucc) k s))
            (g k (Function.update (p k.castSucc) k t)) t :=
        fun t ht ↦ hderiv_all t (Set.Ioo_subset_Icc_self ht)
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ f (Function.update (p k.castSucc) k s))
        (fun s ↦ g k (Function.update (p k.castSucc) k s)) hlt hcont hderiv
      refine ⟨Function.update (p k.castSucc) k t, ?_, ?_⟩
      · rw [dist_pi_le_iff (norm_nonneg h)]
        intro j
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self, Real.dist_eq]
          have : |t - x j| ≤ |h j| := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2, abs_of_pos hpos]
          exact this.trans (norm_le_pi_norm h j)
        · rw [Function.update_of_ne hjk]; simp only [p, Fin.val_castSucc]; split_ifs
          · rw [Real.dist_eq, add_sub_cancel_left]; exact norm_le_pi_norm h j
          · simp [norm_nonneg]
      · have hne : x k + h k - x k ≠ 0 := by linarith
        have hmul : g k (Function.update (p k.castSucc) k t) * (x k + h k - x k) =
            f (Function.update (p k.castSucc) k (x k + h k)) -
            f (Function.update (p k.castSucc) k (x k)) := by
          rw [hslope, div_mul_cancel₀ _ hne]
        have hfxk : Function.update (p k.castSucc) k (x k) = p k.castSucc := by
          rw [← (hp_step k).2, Function.update_eq_self]
        rw [(hp_step k).1]
        rw [hfxk] at hmul
        linarith
  choose q hq_dist hq_eq using hstep_mvt
  have htele_aux : ∀ m (r : Fin (m + 1) → ℝ),
      ∑ k : Fin m, (r k.succ - r k.castSucc) = r (Fin.last m) - r 0 := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      rw [Fin.sum_univ_castSucc]
      have hsum : ∑ k : Fin m, (r k.castSucc.succ - r k.castSucc.castSucc) =
          r (Fin.last m).castSucc - r 0 := by
        simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using ih (fun j ↦ r j.castSucc)
      rw [hsum, Fin.succ_last]
      ring
  have htele : f (x + h) - f x = ∑ k : Fin n, (f (p k.succ) - f (p k.castSucc)) := by
    rw [htele_aux n (fun k ↦ f (p k)), hpn, hp0]
  have hsum_lin :
      (∑ k : Fin n, g k x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) h =
      ∑ k : Fin n, g k x * h k := by
    simp [smul_eq_mul]
  rw [Real.norm_eq_abs, hsum_lin, htele, ← Finset.sum_sub_distrib]
  have hbound : |∑ k : Fin n, (f (p k.succ) - f (p k.castSucc) - g k x * h k)| ≤
      ∑ k : Fin n, (c / (n + 1 : ℝ)) * ‖h‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [hq_eq k, ← sub_mul, abs_mul]
    have hgk : |g k (q k) - g k x| ≤ c / (n + 1 : ℝ) :=
      (hδf k (q k) ((hq_dist k).trans_lt (hh.trans_le (hδ_lei k)))).le
    have hhk : |h k| ≤ ‖h‖ := norm_le_pi_norm h k
    exact mul_le_mul hgk hhk (abs_nonneg _) (le_of_lt hc_pos)
  refine hbound.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hle : (n : ℝ) * (c / (n + 1 : ℝ)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    nlinarith
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg h)

/-- If all `n` partial derivatives of `f` exist and are continuous on an open set `W ⊆ Fin n → ℝ`,
then `ContDiffOn ℝ 1 f W`. -/
theorem contDiffOn_one_of_continuousOn_partialDeriv {n : ℕ} {W : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : Fin n → (Fin n → ℝ) → ℝ} (hWo : IsOpen W)
    (hpd : ∀ y ∈ W, ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ f (Function.update y i t)) (g i y) (y i))
    (hgc : ∀ i : Fin n, ContinuousOn (g i) W) :
    ContDiffOn ℝ 1 f W := by
  have hfd : ∀ x ∈ W,
      HasFDerivAt f
        (∑ i : Fin n, g i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    fun x hx ↦ hasFDerivAt_of_continuousAt_partialDeriv hWo hx hpd
      (fun i ↦ (hgc i x hx).continuousAt (hWo.mem_nhds hx))
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_fderivWithin hWo.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  have hcont : ContinuousOn (fun x : Fin n → ℝ ↦
      ∑ i : Fin n, g i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) W :=
    continuousOn_finsetSum _ fun i _ ↦ (hgc i).smul continuousOn_const
  exact hcont.congr fun x hx ↦ by
    rw [fderivWithin_of_isOpen hWo hx, (hfd x hx).fderiv]

/-- If all `n` partial derivatives of `f` exist and are `C¹` on an open set `W ⊆ Fin n → ℝ`, then
`ContDiffOn ℝ 2 f W`. -/
theorem contDiffOn_two_of_contDiffOn_one_partialDeriv {n : ℕ} {W : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : Fin n → (Fin n → ℝ) → ℝ} (hWo : IsOpen W)
    (hpd : ∀ y ∈ W, ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ f (Function.update y i t)) (g i y) (y i))
    (hgc1 : ∀ i : Fin n, ContDiffOn ℝ 1 (g i) W) :
    ContDiffOn ℝ 2 f W := by
  have hfd : ∀ x ∈ W,
      HasFDerivAt f
        (∑ i : Fin n, g i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    fun x hx ↦ hasFDerivAt_of_continuousAt_partialDeriv hWo hx hpd
      (fun i ↦ ((hgc1 i).continuousOn x hx).continuousAt (hWo.mem_nhds hx))
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_fderivWithin hWo.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [Nat.cast_one]
  have hcd1 : ContDiffOn ℝ 1 (fun x : Fin n → ℝ ↦
      ∑ i : Fin n, g i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) W :=
    ContDiffOn.sum fun i _ ↦ (hgc1 i).smul
      (contDiffOn_const (c := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))
  exact hcd1.congr fun x hx ↦ by
    rw [fderivWithin_of_isOpen hWo hx, (hfd x hx).fderiv]

end OMinimalStructure

end Real
