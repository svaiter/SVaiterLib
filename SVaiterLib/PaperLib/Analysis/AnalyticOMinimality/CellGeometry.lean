/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Analysis/AnalyticOMinimality/CellGeometry.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Analysis/AnalyticOMinimality/CellGeometry.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometry of `C^k` Definable Cells in O-Minimal Expansions of `ℝ`

This module develops the structural geometry of `C^k` cells (`k = 0, 1, 2, ...`) in an arbitrary
o-minimal expansion `D : Real.OMinimalStructure` of the real field:

1. **Bounded semialgebraic `C^∞` diffeomorphism** `squash` / `unsquash` (`y ↦ y / √(1 + y²)`)
   and its coordinatewise extension `squashPi : (Fin n → ℝ) → (Fin n → ℝ)` onto `(-1, 1)^n`.
2. **Cell types** `CellType n` (inductive `nil`, `graph`, `band`), with dimension `τ.dim`,
   coordinate projection `τ.openProj : (Fin n → ℝ) → (Fin τ.dim → ℝ)`, and prefix/suffix
   decomposition for parameterized fibers `Fin (p + n) → ℝ`.
3. **`C^k` cell functions and `C^k` cells** (`IsCellFunOn D k τ B f`, `IsSmoothCell D k τ C`,
   `IsSmoothCellPartition D k 𝒟`) together with:
   - nonemptiness, definability, openness of `τ.openProj '' C`, `C^k` definable parametrization
     `Ψ : (τ.openProj '' C) ≃ C`, path-connectedness, and connectedness;
   - monotonicity in `k`, restriction of `C^k` cell functions to `C^k` subcells, and openness of
     full-dimensional cells.
-/

@[expose] public section

open Set Filter Topology

namespace Real

namespace OMinimalStructure

/-! ### Bounded Semialgebraic `C^∞` Diffeomorphism `ℝ ≃ (-1, 1)` -/

/-- The semialgebraic `C^∞` diffeomorphism `y ↦ y / √(1 + y²)` from `ℝ` onto `(-1, 1)`. -/
noncomputable def squash (y : ℝ) : ℝ := y / Real.sqrt (1 + y ^ 2)

/-- The inverse semialgebraic `C^∞` diffeomorphism `t ↦ t / √(1 - t²)` from `(-1, 1)` onto `ℝ`. -/
noncomputable def unsquash (t : ℝ) : ℝ := t / Real.sqrt (1 - t ^ 2)

theorem squash_mem_Ioo (y : ℝ) : squash y ∈ Set.Ioo (-1) 1 := by
  have hpos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : y ^ 2 < (Real.sqrt (1 + y ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith
  have habs : |y| < Real.sqrt (1 + y ^ 2) := by
    rw [← abs_of_pos hpos]; exact sq_lt_sq.mp hsq
  have hlt : |squash y| < 1 := by
    rw [squash, abs_div, abs_of_pos hpos, div_lt_one hpos]
    exact habs
  exact abs_lt.mp hlt

theorem unsquash_squash (y : ℝ) : unsquash (squash y) = y := by
  have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hsq : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsub : 1 - (squash y) ^ 2 = 1 / (1 + y ^ 2) := by
    rw [squash, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [unsquash, hsub, Real.sqrt_div zero_le_one, Real.sqrt_one, squash]
  field_simp

theorem squash_unsquash {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) : squash (unsquash t) = t := by
  have h1 : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hadd : 1 + (unsquash t) ^ 2 = 1 / (1 - t ^ 2) := by
    rw [unsquash, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [squash, hadd, Real.sqrt_div zero_le_one, Real.sqrt_one, unsquash]
  field_simp

theorem strictMono_squash : StrictMono squash := by
  intro a b hab
  have ha : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [squash, squash, div_lt_div_iff₀ ha hb]
  by_cases ha0 : a < 0
  · by_cases hb0 : 0 ≤ b
    · have h1 : a * Real.sqrt (1 + b ^ 2) < 0 := mul_neg_of_neg_of_pos ha0 hb
      have h2 : 0 ≤ b * Real.sqrt (1 + a ^ 2) := mul_nonneg hb0 ha.le
      linarith
    · push Not at hb0
      have hneg1 : 0 < (-a) * Real.sqrt (1 + b ^ 2) := mul_pos (by linarith) hb
      have hneg2 : 0 < (-b) * Real.sqrt (1 + a ^ 2) := mul_pos (by linarith) ha
      have hsq : ((-b) * Real.sqrt (1 + a ^ 2)) ^ 2 < ((-a) * Real.sqrt (1 + b ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      have hlt : (-b) * Real.sqrt (1 + a ^ 2) < (-a) * Real.sqrt (1 + b ^ 2) := by
        nlinarith [sq_lt_sq.mp hsq, abs_of_pos hneg1, abs_of_pos hneg2]
      linarith
  · push Not at ha0
    have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
    have h1 : 0 ≤ a * Real.sqrt (1 + b ^ 2) := mul_nonneg ha0 hb.le
    have h2 : 0 < b * Real.sqrt (1 + a ^ 2) := mul_pos hb0 ha
    have hsq : (a * Real.sqrt (1 + b ^ 2)) ^ 2 < (b * Real.sqrt (1 + a ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [sq_lt_sq.mp hsq, abs_of_nonneg h1, abs_of_pos h2]

theorem strictMonoOn_unsquash : StrictMonoOn unsquash (Set.Ioo (-1) 1) := by
  intro a ha b hb hab
  by_contra hle
  push Not at hle
  have h := strictMono_squash.monotone hle
  rw [squash_unsquash ha, squash_unsquash hb] at h
  linarith

theorem contDiff_squash : ContDiff ℝ (⊤ : ℕ∞) squash := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ 1 + y ^ 2) :=
    ContDiff.add contDiff_const (contDiff_id.pow 2)
  exact ContDiff.div contDiff_id (h1.sqrt fun y ↦ by positivity)
    fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

theorem contDiffOn_unsquash : ContDiffOn ℝ (⊤ : ℕ∞) unsquash (Set.Ioo (-1) 1) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 1 - t ^ 2) (Set.Ioo (-1) 1) :=
    ContDiffOn.sub contDiffOn_const (contDiffOn_id.pow 2)
  refine ContDiffOn.div contDiffOn_id
    (h1.sqrt fun t ht ↦ ne_of_gt (by nlinarith [ht.1, ht.2]))
    fun t ht ↦ (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])).ne'

theorem continuous_squash : Continuous squash := contDiff_squash.continuous

theorem continuousOn_unsquash : ContinuousOn unsquash (Set.Ioo (-1) 1) :=
  contDiffOn_unsquash.continuousOn

theorem squash_eq_iff (y t : ℝ) :
    t = squash y ↔ -1 < t ∧ t < 1 ∧ t ^ 2 * (1 + y ^ 2) = y ^ 2 ∧ 0 ≤ t * y := by
  constructor
  · rintro rfl
    have hmem := squash_mem_Ioo y
    have hpos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨hmem.1, hmem.2, ?_, ?_⟩
    · rw [squash, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    · rw [squash, div_mul_eq_mul_div, ← sq]
      exact div_nonneg (sq_nonneg y) hpos.le
  · rintro ⟨_, _, hsq, hsign⟩
    have hpos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hprod : (t * Real.sqrt (1 + y ^ 2)) ^ 2 = y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod with h | h
    · rw [squash, eq_div_iff hpos.ne']; exact h
    · have h0 : y = 0 := by
        have hmul : y * (t * Real.sqrt (1 + y ^ 2)) = -y ^ 2 := by rw [h]; ring
        have hnn : 0 ≤ y * (t * Real.sqrt (1 + y ^ 2)) := by
          have : y * (t * Real.sqrt (1 + y ^ 2)) = (t * y) * Real.sqrt (1 + y ^ 2) := by ring
          rw [this]; exact mul_nonneg hsign hpos.le
        nlinarith
      subst h0
      rw [squash, zero_div]
      nlinarith

theorem unsquash_eq_iff {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) (y : ℝ) :
    y = unsquash t ↔ t = squash y := by
  constructor
  · rintro rfl; exact (squash_unsquash ht).symm
  · rintro rfl; exact (unsquash_squash y).symm

/-- `squash` is `D`-definable as a function on `Fin 1 → ℝ`. -/
theorem IsDefinableFun.squash_unary (D : OMinimalStructure) :
    D.IsDefinableFun Set.univ (fun v : Fin 1 → ℝ ↦ squash (v 0)) := by
  have hp1 : D.IsDefinable {z : Fin 2 → ℝ | z 1 ^ 2 * (1 + z 0 ^ 2) = z 0 ^ 2} :=
    (IsDefinable.poly_zero D
      (MvPolynomial.X 1 ^ 2 * (1 + MvPolynomial.X 0 ^ 2) - MvPolynomial.X 0 ^ 2)).of_eq (by
      ext z; simp only [mem_ofPred_eq, map_sub, map_mul, map_pow, map_add, map_one,
        MvPolynomial.eval_X]; constructor <;> intro h <;> linarith)
  have hp2 : D.IsDefinable {z : Fin 2 → ℝ | 0 ≤ z 1 * z 0} :=
    (IsDefinable.poly_le D 0 (MvPolynomial.X 1 * MvPolynomial.X 0)).of_eq (by
      ext z; simp [mem_ofPred_eq])
  refine ((IsDefinable.const_lt_coord D (-1) (1 : Fin 2)).inter
    ((IsDefinable.coord_lt_const D (1 : Fin 2) 1).inter (hp1.inter hp2))).of_eq (Set.ext fun z ↦ ?_)
  change (-1 < z 1 ∧ z 1 < 1 ∧ z 1 ^ 2 * (1 + z 0 ^ 2) = z 0 ^ 2 ∧ 0 ≤ z 1 * z 0) ↔
    (True ∧ z (Fin.last 1) = squash (Fin.init z 0))
  have h0 : Fin.init z 0 = z 0 := rfl
  have h1 : z (Fin.last 1) = z 1 := rfl
  rw [h0, h1, true_and, squash_eq_iff]

/-- Coordinate projection `x ↦ x i` on `Fin n → ℝ` is real-analytic (`C^⊤`). -/
theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i

/-- Pulling back a `D`-definable set `B ⊆ Fin n → ℝ` along `Fin.init` is `D`-definable. -/
theorem IsDefinable.preimage_init {D : OMinimalStructure} {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : D.IsDefinable B) : D.IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} :=
  hB.preimage_coord Fin.castSucc

/-- Restricting a `D`-definable function `f` on `B` to a `D`-definable subset `B' ⊆ B`. -/
theorem IsDefinableFun.restrict {D : OMinimalStructure} {n : ℕ} {B B' : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun B f) (hB' : D.IsDefinable B')
    (hsub : B' ⊆ B) : D.IsDefinableFun B' f :=
  ((IsDefinable.preimage_init hB').inter hf).of_eq (Set.ext fun _ ↦
    ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsub h1, h2⟩⟩)

/-- `unsquash` is `D`-definable on `(-1, 1) ⊆ Fin 1 → ℝ`. -/
theorem IsDefinableFun.unsquash_unary (D : OMinimalStructure) :
    D.IsDefinableFun {v : Fin 1 → ℝ | -1 < v 0 ∧ v 0 < 1} (fun v ↦ unsquash (v 0)) := by
  let U : Set (Fin 1 → ℝ) := {v | -1 < v 0 ∧ v 0 < 1}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D (-1) (0 : Fin 1)).inter
      (IsDefinable.coord_lt_const D (0 : Fin 1) 1)
  have hsq : D.IsDefinable {z : Fin 2 → ℝ | z 0 = squash (z 1)} := by
    let σ : Fin 2 → Fin 2 := ![1, 0]
    have h := (IsDefinableFun.squash_unary D).preimage_coord σ
    refine h.of_eq (Set.ext fun z ↦ ?_)
    change (Fin.init (z ∘ σ) ∈ Set.univ ∧
      (z ∘ σ) (Fin.last 1) = squash (Fin.init (z ∘ σ) 0)) ↔ z 0 = squash (z 1)
    simp [σ, Fin.init]
  refine ((IsDefinable.preimage_init hU).inter hsq).of_eq (Set.ext fun z ↦ ?_)
  change (Fin.init z ∈ U ∧ z 0 = squash (z 1)) ↔
    (Fin.init z ∈ U ∧ z (Fin.last 1) = unsquash (Fin.init z 0))
  refine and_congr_right fun hz ↦ ?_
  have h0 : Fin.init z 0 = z 0 := rfl
  have h1 : z (Fin.last 1) = z 1 := rfl
  have hz' : -1 < z 0 ∧ z 0 < 1 := hz
  rw [h0, h1, unsquash_eq_iff hz']

/-- Coordinatewise `squash` mapping `Fin n → ℝ` diffeomorphically onto `(-1, 1)^n`. -/
noncomputable def squashPi {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ squash (x i)

/-- Coordinatewise `unsquash` mapping `(-1, 1)^n` diffeomorphically onto `Fin n → ℝ`. -/
noncomputable def unsquashPi {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ := fun i ↦ unsquash (u i)

/-- The open unit cube `(-1, 1)^n ⊆ Fin n → ℝ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-1) 1

theorem isOpen_unitCube (n : ℕ) : IsOpen (unitCube n) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

theorem squashPi_mem_unitCube {n : ℕ} (x : Fin n → ℝ) : squashPi x ∈ unitCube n :=
  fun i _ ↦ squash_mem_Ioo (x i)

theorem unsquashPi_squashPi {n : ℕ} (x : Fin n → ℝ) : unsquashPi (squashPi x) = x :=
  funext fun i ↦ unsquash_squash (x i)

theorem squashPi_unsquashPi {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ unitCube n) :
    squashPi (unsquashPi u) = u :=
  funext fun i ↦ squash_unsquash (hu i (Set.mem_univ i))

theorem contDiff_squashPi (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (squashPi (n := n)) :=
  contDiff_pi.mpr fun i ↦ contDiff_squash.comp ((contDiff_coord i).of_le le_top)

theorem contDiffOn_unsquashPi (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (unsquashPi (n := n)) (unitCube n) :=
  contDiffOn_pi.mpr fun i ↦
    contDiffOn_unsquash.comp ((contDiff_coord i).of_le le_top).contDiffOn
      fun _ hu ↦ hu i (Set.mem_univ i)

theorem IsDefinable.unitCube (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinable (OMinimalStructure.unitCube n) := by
  have h : OMinimalStructure.unitCube n = ⋂ i : Fin n, {u : Fin n → ℝ | -1 < u i ∧ u i < 1} := by
    ext u; simp [OMinimalStructure.unitCube]
  rw [h]
  exact IsDefinable.iInter_fin (fun i ↦
    (IsDefinable.const_lt_coord D (-1) i).inter (IsDefinable.coord_lt_const D i 1))

theorem IsDefinableMap.squashPi (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableMap Set.univ (squashPi (n := n)) := by
  refine ⟨IsDefinable.univ D n, fun j ↦ ?_⟩
  have hmap : D.IsDefinableMap Set.univ (fun x : Fin n → ℝ ↦ ![x j]) :=
    ⟨IsDefinable.univ D n, fun k ↦ by
      fin_cases k
      exact (IsDefinableFun.proj (IsDefinable.univ D n) j).congr fun x _ ↦ rfl⟩
  exact ((IsDefinableFun.squash_unary D).comp_map hmap (fun _ _ ↦ trivial)).congr fun x _ ↦ rfl

theorem IsDefinableMap.unsquashPi (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableMap (unitCube n) (unsquashPi (n := n)) := by
  refine ⟨IsDefinable.unitCube D n, fun j ↦ ?_⟩
  have hmap : D.IsDefinableMap (unitCube n) (fun u : Fin n → ℝ ↦ ![u j]) :=
    ⟨IsDefinable.unitCube D n, fun k ↦ by
      fin_cases k
      exact (IsDefinableFun.proj (IsDefinable.unitCube D n) j).congr fun u _ ↦ rfl⟩
  exact ((IsDefinableFun.unsquash_unary D).comp_map hmap (fun u hu ↦ hu j (Set.mem_univ j))).congr
    fun u _ ↦ rfl

/-! ### `Fin.append` and `Fin.snoc` Helpers -/

theorem append_snoc {p n : ℕ} (w : Fin p → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    Fin.append w (Fin.snoc y t) = Fin.snoc (Fin.append w y) t := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have h : Fin.castAdd (n + 1) i = (Fin.castAdd n i).castSucc := rfl
    rw [Fin.append_left, h, Fin.snoc_castSucc, Fin.append_left]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · have h : Fin.natAdd p (Fin.last n) = Fin.last (p + n) := Fin.ext rfl
      rw [Fin.append_right, Fin.snoc_last, h]
      exact (Fin.snoc_last (α := fun _ ↦ ℝ) t (Fin.append w y)).symm
    · have h : Fin.natAdd p j.castSucc = (Fin.natAdd p j).castSucc := Fin.ext rfl
      rw [Fin.append_right, Fin.snoc_castSucc, h, Fin.snoc_castSucc, Fin.append_right]

theorem init_append {p n : ℕ} (w : Fin p → ℝ) (z : Fin (n + 1) → ℝ) :
    Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w z) = Fin.append w (Fin.init z) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · change Fin.append (m := p) (n := n + 1) w z (Fin.castAdd (n + 1) i) =
      Fin.append w (Fin.init z) (Fin.castAdd n i)
    rw [Fin.append_left, Fin.append_left]
  · change Fin.append (m := p) (n := n + 1) w z (Fin.natAdd p j.castSucc) =
      Fin.append w (Fin.init z) (Fin.natAdd p j)
    rw [Fin.append_right, Fin.append_right]; rfl

theorem append_last {p n : ℕ} (w : Fin p → ℝ) (z : Fin (n + 1) → ℝ) :
    Fin.append (m := p) (n := n + 1) w z (Fin.last (p + n)) = z (Fin.last n) := by
  have h : Fin.last (p + n) = Fin.natAdd p (Fin.last n) := Fin.ext rfl
  rw [h, Fin.append_right]

/-! ### Definable Band Sets Over a Definable Function -/

namespace IsDefinableFun

/-- For a `D`-definable function `f` on `B ⊆ Fin n → ℝ`, the open epigraph
`{z | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)}` is `D`-definable. -/
theorem band_lower {D : OMinimalStructure} {n : ℕ} {B : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun B f) :
    D.IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} := by
  let σ : Fin (n + 1) → Fin ((n + 1) + 1) :=
    Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc)
  have h1 : D.IsDefinable {u : Fin ((n + 1) + 1) → ℝ |
      Fin.init (u ∘ σ) ∈ B ∧ (u ∘ σ) (Fin.last n) = f (Fin.init (u ∘ σ))} :=
    hf.preimage_coord σ
  have h2 : D.IsDefinable {u : Fin ((n + 1) + 1) → ℝ |
      u (Fin.last (n + 1)) < u (Fin.last n).castSucc} :=
    IsDefinable.lt_coord D (Fin.last (n + 1)) (Fin.last n).castSucc
  refine (h1.inter h2).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
  have hinit : ∀ t : ℝ, Fin.init ((Fin.snoc (α := fun _ ↦ ℝ) z t) ∘ σ) = Fin.init z := fun t ↦ by
    ext i; change Fin.snoc (α := fun _ ↦ ℝ) z t (σ i.castSucc) = z i.castSucc
    dsimp only [σ]; rw [Fin.lastCases_castSucc, Fin.snoc_castSucc]
  have hlast : ∀ t : ℝ, ((Fin.snoc (α := fun _ ↦ ℝ) z t) ∘ σ) (Fin.last n) = t := fun t ↦ by
    change Fin.snoc (α := fun _ ↦ ℝ) z t (σ (Fin.last n)) = t
    dsimp only [σ]; rw [Fin.lastCases_last, Fin.snoc_last]
  constructor
  · rintro ⟨t, ⟨hzB, ht⟩, hlt⟩
    rw [hinit t] at hzB ht
    rw [hlast t] at ht
    simp only [mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc] at hlt
    exact ⟨hzB, ht ▸ hlt⟩
  · rintro ⟨hzB, hlt⟩
    refine ⟨f (Fin.init z), ⟨?_, ?_⟩, ?_⟩
    · rwa [hinit]
    · rw [hinit, hlast]
    · simp only [mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
      exact hlt

/-- For a `D`-definable function `f` on `B ⊆ Fin n → ℝ`, the open hypograph
`{z | Fin.init z ∈ B ∧ z (Fin.last n) < f (Fin.init z)}` is `D`-definable. -/
theorem band_upper {D : OMinimalStructure} {n : ℕ} {B : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun B f) :
    D.IsDefinable {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) < f (Fin.init z)} := by
  let σ : Fin (n + 1) → Fin ((n + 1) + 1) :=
    Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc)
  have h1 : D.IsDefinable {u : Fin ((n + 1) + 1) → ℝ |
      Fin.init (u ∘ σ) ∈ B ∧ (u ∘ σ) (Fin.last n) = f (Fin.init (u ∘ σ))} :=
    hf.preimage_coord σ
  have h2 : D.IsDefinable {u : Fin ((n + 1) + 1) → ℝ |
      u (Fin.last n).castSucc < u (Fin.last (n + 1))} :=
    IsDefinable.lt_coord D (Fin.last n).castSucc (Fin.last (n + 1))
  refine (h1.inter h2).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
  have hinit : ∀ t : ℝ, Fin.init ((Fin.snoc (α := fun _ ↦ ℝ) z t) ∘ σ) = Fin.init z := fun t ↦ by
    ext i; change Fin.snoc (α := fun _ ↦ ℝ) z t (σ i.castSucc) = z i.castSucc
    dsimp only [σ]; rw [Fin.lastCases_castSucc, Fin.snoc_castSucc]
  have hlast : ∀ t : ℝ, ((Fin.snoc (α := fun _ ↦ ℝ) z t) ∘ σ) (Fin.last n) = t := fun t ↦ by
    change Fin.snoc (α := fun _ ↦ ℝ) z t (σ (Fin.last n)) = t
    dsimp only [σ]; rw [Fin.lastCases_last, Fin.snoc_last]
  constructor
  · rintro ⟨t, ⟨hzB, ht⟩, hlt⟩
    rw [hinit t] at hzB ht
    rw [hlast t] at ht
    simp only [mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc] at hlt
    exact ⟨hzB, ht ▸ hlt⟩
  · rintro ⟨hzB, hlt⟩
    refine ⟨f (Fin.init z), ⟨?_, ?_⟩, ?_⟩
    · rwa [hinit]
    · rw [hinit, hlast]
    · simp only [mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
      exact hlt

end IsDefinableFun

/-! ### Cell Types and Open Coordinate Projections -/

/-- Binary signature (`graph` vs `band` at each coordinate) of a cell in `Fin n → ℝ`. -/
inductive CellType : ℕ → Type where
  | nil : CellType 0
  | graph {n : ℕ} (τ : CellType n) : CellType (n + 1)
  | band {n : ℕ} (τ : CellType n) : CellType (n + 1)
deriving DecidableEq

namespace CellType

/-- Dimension (number of `band` coordinates) of a cell type. -/
def dim : {n : ℕ} → CellType n → ℕ
  | _, .nil => 0
  | _, .graph τ => τ.dim
  | _, .band τ => τ.dim + 1

@[simp] theorem dim_nil : (CellType.nil).dim = 0 := rfl

@[simp] theorem dim_graph {n : ℕ} (τ : CellType n) : (CellType.graph τ).dim = τ.dim := rfl

@[simp] theorem dim_band {n : ℕ} (τ : CellType n) : (CellType.band τ).dim = τ.dim + 1 := rfl

/-- Strictly increasing index map selecting the `τ.dim` open (`band`) coordinates of `τ`. -/
def coordIdx : {n : ℕ} → (τ : CellType n) → Fin τ.dim → Fin n
  | _, .nil => Fin.elim0
  | _, .graph τ => Fin.castSucc ∘ τ.coordIdx
  | _, .band τ => Fin.lastCases (Fin.last _) (Fin.castSucc ∘ τ.coordIdx)

/-- Coordinate projection from `Fin n → ℝ` onto the `τ.dim` open (`band`) coordinates of `τ`. -/
def openProj {n : ℕ} (τ : CellType n) (z : Fin n → ℝ) : Fin τ.dim → ℝ :=
  z ∘ τ.coordIdx

/-- The full-dimensional (`n`-band) open cell type in `Fin n → ℝ`. -/
def allBand : (n : ℕ) → CellType n
  | 0 => .nil
  | n + 1 => .band (allBand n)

/-- Left prefix of a cell type in `Fin (p + n) → ℝ`. -/
def leftPrefix {p : ℕ} : {n : ℕ} → CellType (p + n) → CellType p
  | 0, τ => τ
  | n + 1, .graph τ => leftPrefix (p := p) (n := n) τ
  | n + 1, .band τ => leftPrefix (p := p) (n := n) τ

/-- Right suffix of a cell type in `Fin (p + n) → ℝ`. -/
def rightSuffix {p : ℕ} : {n : ℕ} → CellType (p + n) → CellType n
  | 0, _ => .nil
  | n + 1, .graph τ => .graph (rightSuffix (p := p) (n := n) τ)
  | n + 1, .band τ => .band (rightSuffix (p := p) (n := n) τ)

theorem dim_le : {n : ℕ} → (τ : CellType n) → τ.dim ≤ n
  | _, .nil => le_rfl
  | _, .graph τ => (dim_le τ).trans (Nat.le_succ _)
  | _, .band τ => Nat.succ_le_succ (dim_le τ)

theorem dim_allBand : (n : ℕ) → (allBand n).dim = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (dim_allBand n)

theorem eq_allBand_of_dim_eq : {n : ℕ} → (τ : CellType n) → τ.dim = n → τ = allBand n
  | _, .nil, _ => rfl
  | n + 1, .graph τ, h => by
    have := dim_le τ
    simp only [dim] at h
    omega
  | n + 1, .band τ, h => by
    simp only [dim] at h
    exact congrArg CellType.band (eq_allBand_of_dim_eq τ (by omega))

@[simp]
theorem openProj_snoc_graph {n : ℕ} (τ : CellType n) (x : Fin n → ℝ) (y : ℝ) :
    (CellType.graph τ).openProj (Fin.snoc x y) = τ.openProj x :=
  funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) y x (τ.coordIdx i)

@[simp]
theorem openProj_snoc_band {n : ℕ} (τ : CellType n) (x : Fin n → ℝ) (y : ℝ) :
    (CellType.band τ).openProj (Fin.snoc x y) = Fin.snoc (τ.openProj x) y := by
  refine funext fun (i : Fin (τ.dim + 1)) ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.snoc (α := fun _ ↦ ℝ) x y
      (Fin.lastCases (Fin.last n) (Fin.castSucc ∘ τ.coordIdx) (Fin.last τ.dim)) =
      Fin.snoc (α := fun _ ↦ ℝ) (τ.openProj x) y (Fin.last τ.dim)
    rw [Fin.lastCases_last, Fin.snoc_last, Fin.snoc_last]
  · change Fin.snoc (α := fun _ ↦ ℝ) x y
      (Fin.lastCases (Fin.last n) (Fin.castSucc ∘ τ.coordIdx) j.castSucc) =
      Fin.snoc (α := fun _ ↦ ℝ) (τ.openProj x) y j.castSucc
    rw [Fin.lastCases_castSucc, Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

theorem openProj_graph_eq_init {n : ℕ} (τ : CellType n) (z : Fin (n + 1) → ℝ) :
    (CellType.graph τ).openProj z = τ.openProj (Fin.init z) := by
  conv_lhs => rw [← Fin.snoc_init_self z]
  exact openProj_snoc_graph τ (Fin.init z) (z (Fin.last n))

theorem openProj_band_eq_snoc {n : ℕ} (τ : CellType n) (z : Fin (n + 1) → ℝ) :
    (CellType.band τ).openProj z = Fin.snoc (τ.openProj (Fin.init z)) (z (Fin.last n)) := by
  conv_lhs => rw [← Fin.snoc_init_self z]
  exact openProj_snoc_band τ (Fin.init z) (z (Fin.last n))

theorem contDiff_openProj {n : ℕ} (τ : CellType n) : ContDiff ℝ (⊤ : WithTop ℕ∞) τ.openProj :=
  contDiff_pi.mpr fun i ↦ contDiff_coord (τ.coordIdx i)

theorem continuous_openProj {n : ℕ} (τ : CellType n) : Continuous τ.openProj :=
  (contDiff_openProj τ).continuous

theorem isDefinableMap_openProj (D : OMinimalStructure) {n : ℕ} (τ : CellType n)
    {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) : D.IsDefinableMap A τ.openProj :=
  ⟨hA, fun i ↦ IsDefinableFun.proj hA (τ.coordIdx i)⟩

theorem coordIdx_allBand : (n : ℕ) → ∀ i : Fin (allBand n).dim,
    (allBand n).coordIdx i = Fin.cast (dim_allBand n) i
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [allBand, coordIdx, Fin.lastCases_last]
      exact Fin.ext (dim_allBand n).symm
    · simp only [allBand, coordIdx, Fin.lastCases_castSucc, Function.comp_apply,
        coordIdx_allBand n j]
      exact Fin.ext rfl

theorem dim_leftPrefix_add_rightSuffix {p : ℕ} : {n : ℕ} → (τ : CellType (p + n)) →
    τ.dim = (leftPrefix (p := p) (n := n) τ).dim + (rightSuffix (p := p) (n := n) τ).dim
  | 0, _ => rfl
  | n + 1, .graph τ => dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ
  | n + 1, .band τ => congrArg (· + 1) (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ)

theorem openProj_append {p : ℕ} : {n : ℕ} → (τ : CellType (p + n)) →
    ∀ (w : Fin p → ℝ) (y : Fin n → ℝ),
      τ.openProj (Fin.append (m := p) (n := n) w y) ∘
          Fin.cast (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ).symm =
        Fin.append ((leftPrefix (p := p) (n := n) τ).openProj w)
          ((rightSuffix (p := p) (n := n) τ).openProj y)
  | 0, τ, w, y => by
    dsimp only [leftPrefix, rightSuffix]
    have hy : Fin.append (m := p) (n := 0) w y = w := by ext j; exact Fin.append_left w y j
    have hr : Fin.append (τ.openProj w) (CellType.nil.openProj y) = τ.openProj w := by
      ext j; exact Fin.append_left _ _ j
    rw [hy, hr]
    rfl
  | n + 1, .graph τ, w, y => by
    ext k
    have h1 := congrFun (openProj_append (p := p) (n := n) τ w (Fin.init y)) k
    have h2 := congrFun (openProj_graph_eq_init τ (Fin.append (m := p) (n := n + 1) w y))
      (Fin.cast (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ).symm k)
    have h3 : (CellType.graph (rightSuffix (p := p) (n := n) τ)).openProj y =
        (rightSuffix (p := p) (n := n) τ).openProj (Fin.init y) :=
      openProj_graph_eq_init (rightSuffix (p := p) (n := n) τ) y
    change (CellType.graph τ).openProj (Fin.append (m := p) (n := n + 1) w y)
        (Fin.cast (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ).symm k) =
      Fin.append ((leftPrefix (p := p) (n := n) τ).openProj w)
        ((CellType.graph (rightSuffix (p := p) (n := n) τ)).openProj y) k
    rw [h2, init_append, h3]
    exact h1
  | n + 1, .band τ, w, y => by
    have h1 := openProj_append (p := p) (n := n) τ w (Fin.init y)
    have h2 : ∀ j : Fin (τ.dim + 1),
        (CellType.band τ).openProj (Fin.append (m := p) (n := n + 1) w y) j =
          Fin.snoc (α := fun _ ↦ ℝ) (τ.openProj (Fin.append (m := p) (n := n) w (Fin.init y)))
            (y (Fin.last n)) j := by
      intro j
      have h2' := congrFun (openProj_band_eq_snoc τ (Fin.append (m := p) (n := n + 1) w y)) j
      have hinit : Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w y) =
          Fin.append (m := p) (n := n) w (Fin.init y) := init_append w y
      have hlast : Fin.append (m := p) (n := n + 1) w y (Fin.last (p + n)) = y (Fin.last n) :=
        append_last w y
      refine h2'.trans ?_
      change Fin.snoc (α := fun _ ↦ ℝ)
          (τ.openProj (Fin.init (n := p + n) (Fin.append (m := p) (n := n + 1) w y)))
          (Fin.append (m := p) (n := n + 1) w y (Fin.last (p + n))) j = _
      rw [hinit, hlast]
    have h3 := openProj_band_eq_snoc (rightSuffix (p := p) (n := n) τ) y
    funext (k : Fin ((leftPrefix (p := p) (n := n) τ).dim +
      ((rightSuffix (p := p) (n := n) τ).dim + 1)))
    refine (h2 (Fin.cast (congrArg (· + 1)
      (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ)).symm k)).trans ?_
    change Fin.snoc (α := fun _ ↦ ℝ)
        (τ.openProj (Fin.append (m := p) (n := n) w (Fin.init y))) (y (Fin.last n))
        (Fin.cast (congrArg (· + 1) (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ)).symm k) =
      Fin.append (m := (leftPrefix (p := p) (n := n) τ).dim)
        (n := (rightSuffix (p := p) (n := n) τ).dim + 1)
        ((leftPrefix (p := p) (n := n) τ).openProj w)
        ((CellType.band (rightSuffix (p := p) (n := n) τ)).openProj y) k
    rw [h3, append_snoc]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · exact (congrArg (Fin.snoc (α := fun _ ↦ ℝ)
          (τ.openProj (Fin.append (m := p) (n := n) w (Fin.init y))) (y (Fin.last n)))
        (Fin.ext (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ).symm :
          Fin.cast (congrArg (· + 1) (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ)).symm
            (Fin.last _) = Fin.last τ.dim)).trans
        ((Fin.snoc_last (α := fun _ ↦ ℝ) _ _).trans (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm)
    · have hcast :
          Fin.cast (congrArg (· + 1) (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ)).symm
              j.castSucc =
            (Fin.cast (dim_leftPrefix_add_rightSuffix (p := p) (n := n) τ).symm j).castSucc :=
          Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact congrFun h1 j

end CellType

/-! ### `C^k` Cell Functions, `C^k` Cells, and Cell Partitions -/

/-- A `D`-definable function `f` on `B ⊆ Fin n → ℝ` is a `C^k` cell function of type `τ` if it
factors through a `C^k` function on the open projection `τ.openProj '' B ⊆ Fin τ.dim → ℝ`. -/
def IsCellFunOn (D : OMinimalStructure) (k : ℕ) {n : ℕ} (τ : CellType n)
    (B : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  D.IsDefinableFun B f ∧
    ∃ g : (Fin τ.dim → ℝ) → ℝ,
      ContDiffOn ℝ (k : WithTop ℕ∞) g (τ.openProj '' B) ∧
      ∀ x ∈ B, f x = g (τ.openProj x)

/-- Inductive definition of a `D`-definable `C^k` cell `C ⊆ Fin n → ℝ` of type `τ`. -/
inductive IsSmoothCell (D : OMinimalStructure) (k : ℕ) :
    {n : ℕ} → CellType n → Set (Fin n → ℝ) → Prop where
  | nil : IsSmoothCell D k .nil Set.univ
  | graph {n : ℕ} {τ : CellType n} {B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
      (hB : IsSmoothCell D k τ B) (hf : D.IsCellFunOn k τ B f) :
      IsSmoothCell D k (.graph τ)
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}
  | bandOpen {n : ℕ} {τ : CellType n} {B : Set (Fin n → ℝ)}
      (hB : IsSmoothCell D k τ B) :
      IsSmoothCell D k (.band τ) {z : Fin (n + 1) → ℝ | Fin.init z ∈ B}
  | bandLower {n : ℕ} {τ : CellType n} {B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
      (hB : IsSmoothCell D k τ B) (hf : D.IsCellFunOn k τ B f) :
      IsSmoothCell D k (.band τ)
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)}
  | bandUpper {n : ℕ} {τ : CellType n} {B : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
      (hB : IsSmoothCell D k τ B) (hg : D.IsCellFunOn k τ B g) :
      IsSmoothCell D k (.band τ)
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) < g (Fin.init z)}
  | bandBounded {n : ℕ} {τ : CellType n} {B : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
      (hB : IsSmoothCell D k τ B) (hf : D.IsCellFunOn k τ B f) (hg : D.IsCellFunOn k τ B g)
      (hfg : ∀ x ∈ B, f x < g x) :
      IsSmoothCell D k (.band τ)
        {z : Fin (n + 1) → ℝ |
          Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)}

/-- A finite pairwise-disjoint partition of `Fin n → ℝ` into `D`-definable `C^k` cells. -/
def IsSmoothCellPartition (D : OMinimalStructure) (k : ℕ) {n : ℕ}
    (𝒟 : Finset (Set (Fin n → ℝ))) : Prop :=
  (∀ C ∈ 𝒟, ∃ τ : CellType n, D.IsSmoothCell k τ C) ∧
  (𝒟 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
  ⋃ C ∈ 𝒟, C = Set.univ

/-! ### Basic Properties of `IsCellFunOn` and `IsSmoothCell` -/

namespace IsCellFunOn

variable {D : OMinimalStructure} {k k₁ k₂ n : ℕ} {τ : CellType n}
  {B B' : Set (Fin n → ℝ)} {f f' : (Fin n → ℝ) → ℝ}

theorem of_le (hf : D.IsCellFunOn k₂ τ B f) (hle : k₁ ≤ k₂) : D.IsCellFunOn k₁ τ B f := by
  rcases hf with ⟨hdef, g, hg, hfg⟩
  exact ⟨hdef, g, hg.of_le (by exact_mod_cast hle), hfg⟩

theorem continuousOn (hf : D.IsCellFunOn k τ B f) : ContinuousOn f B := by
  rcases hf with ⟨_, g, hg, hfg⟩
  exact (hg.continuousOn.comp τ.continuous_openProj.continuousOn (mapsTo_image _ _)).congr
    fun x hx ↦ hfg x hx

theorem congr (hf : D.IsCellFunOn k τ B f) (h : ∀ x ∈ B, f x = f' x) :
    D.IsCellFunOn k τ B f' := by
  rcases hf with ⟨hdef, g, hg, hfg⟩
  exact ⟨hdef.congr h, g, hg, fun x hx ↦ (h x hx).symm.trans (hfg x hx)⟩

theorem of_eq (hf : D.IsCellFunOn k τ B f) (h : B = B') : D.IsCellFunOn k τ B' f :=
  h ▸ hf

theorem const (hB : D.IsDefinable B) (c : ℝ) : D.IsCellFunOn k τ B (fun _ ↦ c) :=
  ⟨IsDefinableFun.const hB c, fun _ ↦ c, contDiffOn_const, fun _ _ ↦ rfl⟩

end IsCellFunOn

namespace IsSmoothCell

variable {D : OMinimalStructure}

theorem of_le {k₁ k₂ n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k₂ τ C) (hle : k₁ ≤ k₂) : D.IsSmoothCell k₁ τ C := by
  induction hC with
  | nil => exact .nil
  | graph _ hf ih => exact .graph ih (hf.of_le hle)
  | bandOpen _ ih => exact .bandOpen ih
  | bandLower _ hf ih => exact .bandLower ih (hf.of_le hle)
  | bandUpper _ hg ih => exact .bandUpper ih (hg.of_le hle)
  | bandBounded _ hf hg hfg ih => exact .bandBounded ih (hf.of_le hle) (hg.of_le hle) hfg

theorem of_eq {k n : ℕ} {τ : CellType n} {C C' : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) (h : C = C') : D.IsSmoothCell k τ C' :=
  h ▸ hC

theorem nonempty {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : C.Nonempty := by
  induction hC with
  | nil => exact ⟨Fin.elim0, trivial⟩
  | @graph _ _ _ f _ _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨Fin.snoc x (f x), by simp [hx]⟩
  | bandOpen _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨Fin.snoc x 0, by simp [hx]⟩
  | @bandLower _ _ _ f _ _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨Fin.snoc x (f x + 1), by simp [hx]⟩
  | @bandUpper _ _ _ g _ _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨Fin.snoc x (g x - 1), by simp [hx]⟩
  | @bandBounded _ _ _ f g _ _ _ hfg ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨Fin.snoc x ((f x + g x) / 2), ?_⟩
    simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hx, by linarith [hfg x hx], by linarith [hfg x hx]⟩

theorem isDefinable {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : D.IsDefinable C := by
  induction hC with
  | nil => exact IsDefinable.univ D 0
  | graph _ hf _ => exact hf.1
  | bandOpen _ ih => exact IsDefinable.preimage_init ih
  | bandLower _ hf _ => exact hf.1.band_lower
  | bandUpper _ hg _ => exact hg.1.band_upper
  | bandBounded _ hf hg _ _ =>
    refine (hf.1.band_lower.inter hg.1.band_upper).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto

/-- Every `C^k` cell `C` of type `τ` has an open coordinate projection `τ.openProj '' C` and a
`D`-definable `C^k` parametrization `Ψ : (Fin τ.dim → ℝ) → (Fin n → ℝ)` inverting `τ.openProj`
on `C`. -/
theorem exists_param {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) :
    IsOpen (τ.openProj '' C) ∧
    ∃ Ψ : (Fin τ.dim → ℝ) → (Fin n → ℝ),
      D.IsDefinableMap (τ.openProj '' C) Ψ ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) Ψ (τ.openProj '' C) ∧
      (∀ u ∈ τ.openProj '' C, Ψ u ∈ C ∧ τ.openProj (Ψ u) = u) ∧
      (∀ z ∈ C, Ψ (τ.openProj z) = z) := by
  induction hC with
  | nil =>
    have himg : CellType.nil.openProj '' (Set.univ : Set (Fin 0 → ℝ)) = Set.univ := by
      ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Fin.elim0, trivial, funext fun i ↦ Fin.elim0 i⟩⟩
    rw [himg]
    exact ⟨isOpen_univ, id, ⟨IsDefinable.univ D 0, fun i ↦ Fin.elim0 i⟩, contDiffOn_id,
      fun u _ ↦ ⟨trivial, funext fun i ↦ Fin.elim0 i⟩, fun z _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | @graph n τ B f hB hf ih =>
    obtain ⟨hBo, ΨB, hΨB_def, hΨB_cd, hΨB_in, hΨB_inv⟩ := ih
    obtain ⟨hf_def, gf, hgf_cd, hgf_eq⟩ := hf
    have himg : (CellType.graph τ).openProj ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} =
        τ.openProj '' B := by
      ext u
      constructor
      · rintro ⟨z, ⟨hzB, _⟩, rfl⟩
        exact ⟨Fin.init z, hzB, (CellType.openProj_graph_eq_init τ z).symm⟩
      · rintro ⟨x, hxB, rfl⟩
        exact ⟨Fin.snoc x (f x), ⟨by simp [hxB], by simp⟩, CellType.openProj_snoc_graph τ x (f x)⟩
    rw [himg]
    let Ψ : (Fin τ.dim → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ Fin.snoc (ΨB u) (f (ΨB u))
    have hΨ_def : D.IsDefinableMap (τ.openProj '' B) Ψ := by
      refine ⟨hΨB_def.1, fun j ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact (hf_def.comp_map hΨB_def fun u hu ↦ (hΨB_in u hu).1).congr fun u _ ↦ by
          simp [Ψ]
      · exact (hΨB_def.2 i).congr fun u _ ↦ by simp [Ψ]
    have hΨ_cd : ContDiffOn ℝ (k : WithTop ℕ∞) Ψ (τ.openProj '' B) := by
      refine contDiffOn_pi.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact hgf_cd.congr fun u hu ↦ by
          have ⟨hB', hp'⟩ := hΨB_in u hu
          simp only [Ψ, Fin.snoc_last, hgf_eq _ hB', hp']
      · exact (((contDiff_coord i).of_le le_top).contDiffOn.comp hΨB_cd (mapsTo_univ _ _)).congr
          fun u _ ↦ by simp [Ψ]
    refine ⟨hBo, Ψ, hΨ_def, hΨ_cd, fun u hu ↦ ?_, fun z ⟨hzB, hzf⟩ ↦ ?_⟩
    · have ⟨hB', hp'⟩ := hΨB_in u hu
      exact ⟨⟨by simp [Ψ, hB'], by simp [Ψ]⟩, by simp only [Ψ, CellType.openProj_snoc_graph, hp']⟩
    · have hp : (CellType.graph τ).openProj z = τ.openProj (Fin.init z) :=
        CellType.openProj_graph_eq_init τ z
      rw [hp]
      dsimp only [Ψ]
      rw [hΨB_inv (Fin.init z) hzB, ← hzf, Fin.snoc_init_self]
  | @bandOpen n τ B hB ih =>
    obtain ⟨hBo, ΨB, hΨB_def, hΨB_cd, hΨB_in, hΨB_inv⟩ := ih
    have himg : (CellType.band τ).openProj '' {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} =
        {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} := by
      refine Set.ext fun (u : Fin (τ.dim + 1) → ℝ) ↦ ?_
      constructor
      · rintro ⟨z, hzB, hzu⟩
        rw [CellType.openProj_band_eq_snoc] at hzu
        rw [← hzu]
        exact ⟨Fin.init z, hzB, by simp⟩
      · rintro ⟨x, hxB, hxu⟩
        refine ⟨Fin.snoc x (u (Fin.last τ.dim)), by simp [hxB], ?_⟩
        rw [CellType.openProj_snoc_band, hxu]
        exact Fin.snoc_init_self u
    rw [himg]
    have hVo : IsOpen {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} :=
      hBo.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc)
    have hVdef : D.IsDefinable {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} :=
      IsDefinable.preimage_init hΨB_def.1
    let Ψ : (Fin (τ.dim + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun u ↦ Fin.snoc (ΨB (Fin.init u)) (u (Fin.last τ.dim))
    have hinit_map : D.IsDefinableMap {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B}
        Fin.init := ⟨hVdef, fun i ↦ IsDefinableFun.proj hVdef i.castSucc⟩
    have hΨ_def : D.IsDefinableMap {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} Ψ := by
      refine ⟨hVdef, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
      · exact (IsDefinableFun.proj hVdef (Fin.last τ.dim)).congr fun u _ ↦ by simp [Ψ]
      · exact ((hΨB_def.2 i).comp_map hinit_map fun _ hu ↦ hu).congr fun u _ ↦ by simp [Ψ]
    have hinit_cd :
        ContDiff ℝ (⊤ : WithTop ℕ∞) (Fin.init : (Fin (τ.dim + 1) → ℝ) → Fin τ.dim → ℝ) :=
      contDiff_pi.mpr fun i ↦ contDiff_coord i.castSucc
    have hΨ_cd : ContDiffOn ℝ (k : WithTop ℕ∞) Ψ
        {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} := by
      refine contDiffOn_pi.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact ((contDiff_coord (Fin.last τ.dim)).of_le le_top).contDiffOn.congr fun u _ ↦ by
          simp [Ψ]
      · have hcomp : ContDiffOn ℝ (k : WithTop ℕ∞) (fun u ↦ ΨB (Fin.init u) i)
            {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} :=
          (((contDiff_coord i).of_le le_top).contDiffOn.comp hΨB_cd (mapsTo_univ _ _)).comp
            (hinit_cd.of_le le_top).contDiffOn fun _ hu ↦ hu
        exact hcomp.congr fun u _ ↦ by simp [Ψ]
    refine ⟨hVo, Ψ, hΨ_def, hΨ_cd, fun u hu ↦ ?_, fun z hzB ↦ ?_⟩
    · have ⟨hB', hp'⟩ := hΨB_in (Fin.init u) hu
      refine ⟨by simp [Ψ, hB'], ?_⟩
      dsimp only [Ψ]
      rw [CellType.openProj_snoc_band, hp']
      exact Fin.snoc_init_self u
    · rw [CellType.openProj_band_eq_snoc]
      dsimp only [Ψ]
      rw [Fin.init_snoc, Fin.snoc_last, hΨB_inv (Fin.init z) hzB, Fin.snoc_init_self]
  | @bandLower n τ B f hB hf ih =>
    obtain ⟨hBo, ΨB, hΨB_def, hΨB_cd, hΨB_in, hΨB_inv⟩ := ih
    obtain ⟨hf_def, gf, hgf_cd, hgf_eq⟩ := hf
    let V : Set (Fin (τ.dim + 1) → ℝ) :=
      {u | Fin.init u ∈ τ.openProj '' B ∧ gf (Fin.init u) < u (Fin.last τ.dim)}
    have himg : (CellType.band τ).openProj ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} = V := by
      refine Set.ext fun (u : Fin (τ.dim + 1) → ℝ) ↦ ?_
      constructor
      · rintro ⟨z, ⟨hzB, hlt⟩, hzu⟩
        rw [CellType.openProj_band_eq_snoc] at hzu
        rw [← hzu]
        refine ⟨⟨Fin.init z, hzB, by simp⟩, ?_⟩
        simp only [Fin.init_snoc, Fin.snoc_last]
        rwa [← hgf_eq (Fin.init z) hzB]
      · rintro ⟨⟨x, hxB, hxu⟩, hlt⟩
        refine ⟨Fin.snoc x (u (Fin.last τ.dim)), ⟨by simp [hxB], ?_⟩, ?_⟩
        · simp only [Fin.init_snoc, Fin.snoc_last, hgf_eq x hxB, hxu]; exact hlt
        · rw [CellType.openProj_snoc_band, hxu]
          exact Fin.snoc_init_self u
    rw [himg]
    have hinit_cont : Continuous (Fin.init : (Fin (τ.dim + 1) → ℝ) → Fin τ.dim → ℝ) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hVo : IsOpen V := by
      have hV1 : IsOpen {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} :=
        hBo.preimage hinit_cont
      have hgf_cont : ContinuousOn (fun u : Fin (τ.dim + 1) → ℝ ↦ gf (Fin.init u))
          {u | Fin.init u ∈ τ.openProj '' B} :=
        hgf_cd.continuousOn.comp hinit_cont.continuousOn fun _ hu ↦ hu
      have hsub : ContinuousOn (fun u : Fin (τ.dim + 1) → ℝ ↦ u (Fin.last τ.dim) - gf (Fin.init u))
          {u | Fin.init u ∈ τ.openProj '' B} :=
        (continuous_apply (Fin.last τ.dim)).continuousOn.sub hgf_cont
      have hEq : V = {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} ∩
          (fun u ↦ u (Fin.last τ.dim) - gf (Fin.init u)) ⁻¹' Set.Ioi (0 : ℝ) := by
        ext u; simp [V, sub_pos]
      rw [hEq]
      exact hsub.isOpen_inter_preimage hV1 isOpen_Ioi
    have hgf_def : D.IsDefinableFun (τ.openProj '' B) gf :=
      (hf_def.comp_map hΨB_def fun u hu ↦ (hΨB_in u hu).1).congr fun u hu ↦ by
        have ⟨hB', hp'⟩ := hΨB_in u hu
        simp only [Function.comp_apply, hgf_eq _ hB', hp']
    have hVdef : D.IsDefinable V := hgf_def.band_lower
    let Ψ : (Fin (τ.dim + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun u ↦ Fin.snoc (ΨB (Fin.init u)) (u (Fin.last τ.dim))
    have hinit_map : D.IsDefinableMap V Fin.init :=
      ⟨hVdef, fun i ↦ IsDefinableFun.proj hVdef i.castSucc⟩
    have hΨ_def : D.IsDefinableMap V Ψ := by
      refine ⟨hVdef, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
      · exact (IsDefinableFun.proj hVdef (Fin.last τ.dim)).congr fun u _ ↦ by simp [Ψ]
      · exact ((hΨB_def.2 i).comp_map hinit_map fun _ hu ↦ hu.1).congr fun u _ ↦ by simp [Ψ]
    have hinit_cd :
        ContDiff ℝ (⊤ : WithTop ℕ∞) (Fin.init : (Fin (τ.dim + 1) → ℝ) → Fin τ.dim → ℝ) :=
      contDiff_pi.mpr fun i ↦ contDiff_coord i.castSucc
    have hΨ_cd : ContDiffOn ℝ (k : WithTop ℕ∞) Ψ V := by
      refine contDiffOn_pi.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact ((contDiff_coord (Fin.last τ.dim)).of_le le_top).contDiffOn.congr fun u _ ↦ by
          simp [Ψ]
      · have hcomp : ContDiffOn ℝ (k : WithTop ℕ∞) (fun u ↦ ΨB (Fin.init u) i) V :=
          (((contDiff_coord i).of_le le_top).contDiffOn.comp hΨB_cd (mapsTo_univ _ _)).comp
            (hinit_cd.of_le le_top).contDiffOn fun _ hu ↦ hu.1
        exact hcomp.congr fun u _ ↦ by simp [Ψ]
    refine ⟨hVo, Ψ, hΨ_def, hΨ_cd, fun u hu ↦ ?_, fun z ⟨hzB, _⟩ ↦ ?_⟩
    · have ⟨hB', hp'⟩ := hΨB_in (Fin.init u) hu.1
      refine ⟨⟨by simp [Ψ, hB'], ?_⟩, ?_⟩
      · simp only [Ψ, Fin.init_snoc, Fin.snoc_last, hgf_eq _ hB', hp']; exact hu.2
      · dsimp only [Ψ]
        rw [CellType.openProj_snoc_band, hp']
        exact Fin.snoc_init_self u
    · rw [CellType.openProj_band_eq_snoc]
      dsimp only [Ψ]
      rw [Fin.init_snoc, Fin.snoc_last, hΨB_inv (Fin.init z) hzB, Fin.snoc_init_self]
  | @bandUpper n τ B g hB hg ih =>
    obtain ⟨hBo, ΨB, hΨB_def, hΨB_cd, hΨB_in, hΨB_inv⟩ := ih
    obtain ⟨hg_def, gg, hgg_cd, hgg_eq⟩ := hg
    let V : Set (Fin (τ.dim + 1) → ℝ) :=
      {u | Fin.init u ∈ τ.openProj '' B ∧ u (Fin.last τ.dim) < gg (Fin.init u)}
    have himg : (CellType.band τ).openProj ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) < g (Fin.init z)} = V := by
      refine Set.ext fun (u : Fin (τ.dim + 1) → ℝ) ↦ ?_
      constructor
      · rintro ⟨z, ⟨hzB, hlt⟩, hzu⟩
        rw [CellType.openProj_band_eq_snoc] at hzu
        rw [← hzu]
        refine ⟨⟨Fin.init z, hzB, by simp⟩, ?_⟩
        simp only [Fin.init_snoc, Fin.snoc_last]
        rwa [← hgg_eq (Fin.init z) hzB]
      · rintro ⟨⟨x, hxB, hxu⟩, hlt⟩
        refine ⟨Fin.snoc x (u (Fin.last τ.dim)), ⟨by simp [hxB], ?_⟩, ?_⟩
        · simp only [Fin.init_snoc, Fin.snoc_last, hgg_eq x hxB, hxu]; exact hlt
        · rw [CellType.openProj_snoc_band, hxu]
          exact Fin.snoc_init_self u
    rw [himg]
    have hinit_cont : Continuous (Fin.init : (Fin (τ.dim + 1) → ℝ) → Fin τ.dim → ℝ) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hVo : IsOpen V := by
      have hV1 : IsOpen {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} :=
        hBo.preimage hinit_cont
      have hgg_cont : ContinuousOn (fun u : Fin (τ.dim + 1) → ℝ ↦ gg (Fin.init u))
          {u | Fin.init u ∈ τ.openProj '' B} :=
        hgg_cd.continuousOn.comp hinit_cont.continuousOn fun _ hu ↦ hu
      have hsub : ContinuousOn (fun u : Fin (τ.dim + 1) → ℝ ↦ gg (Fin.init u) - u (Fin.last τ.dim))
          {u | Fin.init u ∈ τ.openProj '' B} :=
        hgg_cont.sub (continuous_apply (Fin.last τ.dim)).continuousOn
      have hEq : V = {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} ∩
          (fun u ↦ gg (Fin.init u) - u (Fin.last τ.dim)) ⁻¹' Set.Ioi (0 : ℝ) := by
        ext u; simp [V, sub_pos]
      rw [hEq]
      exact hsub.isOpen_inter_preimage hV1 isOpen_Ioi
    have hgg_def : D.IsDefinableFun (τ.openProj '' B) gg :=
      (hg_def.comp_map hΨB_def fun u hu ↦ (hΨB_in u hu).1).congr fun u hu ↦ by
        have ⟨hB', hp'⟩ := hΨB_in u hu
        simp only [Function.comp_apply, hgg_eq _ hB', hp']
    have hVdef : D.IsDefinable V := hgg_def.band_upper
    let Ψ : (Fin (τ.dim + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun u ↦ Fin.snoc (ΨB (Fin.init u)) (u (Fin.last τ.dim))
    have hinit_map : D.IsDefinableMap V Fin.init :=
      ⟨hVdef, fun i ↦ IsDefinableFun.proj hVdef i.castSucc⟩
    have hΨ_def : D.IsDefinableMap V Ψ := by
      refine ⟨hVdef, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
      · exact (IsDefinableFun.proj hVdef (Fin.last τ.dim)).congr fun u _ ↦ by simp [Ψ]
      · exact ((hΨB_def.2 i).comp_map hinit_map fun _ hu ↦ hu.1).congr fun u _ ↦ by simp [Ψ]
    have hinit_cd :
        ContDiff ℝ (⊤ : WithTop ℕ∞) (Fin.init : (Fin (τ.dim + 1) → ℝ) → Fin τ.dim → ℝ) :=
      contDiff_pi.mpr fun i ↦ contDiff_coord i.castSucc
    have hΨ_cd : ContDiffOn ℝ (k : WithTop ℕ∞) Ψ V := by
      refine contDiffOn_pi.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact ((contDiff_coord (Fin.last τ.dim)).of_le le_top).contDiffOn.congr fun u _ ↦ by
          simp [Ψ]
      · have hcomp : ContDiffOn ℝ (k : WithTop ℕ∞) (fun u ↦ ΨB (Fin.init u) i) V :=
          (((contDiff_coord i).of_le le_top).contDiffOn.comp hΨB_cd (mapsTo_univ _ _)).comp
            (hinit_cd.of_le le_top).contDiffOn fun _ hu ↦ hu.1
        exact hcomp.congr fun u _ ↦ by simp [Ψ]
    refine ⟨hVo, Ψ, hΨ_def, hΨ_cd, fun u hu ↦ ?_, fun z ⟨hzB, _⟩ ↦ ?_⟩
    · have ⟨hB', hp'⟩ := hΨB_in (Fin.init u) hu.1
      refine ⟨⟨by simp [Ψ, hB'], ?_⟩, ?_⟩
      · simp only [Ψ, Fin.init_snoc, Fin.snoc_last, hgg_eq _ hB', hp']; exact hu.2
      · dsimp only [Ψ]
        rw [CellType.openProj_snoc_band, hp']
        exact Fin.snoc_init_self u
    · rw [CellType.openProj_band_eq_snoc]
      dsimp only [Ψ]
      rw [Fin.init_snoc, Fin.snoc_last, hΨB_inv (Fin.init z) hzB, Fin.snoc_init_self]
  | @bandBounded n τ B f g hB hf hg hfg ih =>
    obtain ⟨hBo, ΨB, hΨB_def, hΨB_cd, hΨB_in, hΨB_inv⟩ := ih
    obtain ⟨hf_def, gf, hgf_cd, hgf_eq⟩ := hf
    obtain ⟨hg_def, gg, hgg_cd, hgg_eq⟩ := hg
    let V : Set (Fin (τ.dim + 1) → ℝ) :=
      {u | Fin.init u ∈ τ.openProj '' B ∧
        gf (Fin.init u) < u (Fin.last τ.dim) ∧ u (Fin.last τ.dim) < gg (Fin.init u)}
    have himg : (CellType.band τ).openProj ''
        {z : Fin (n + 1) → ℝ |
          Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)} =
        V := by
      refine Set.ext fun (u : Fin (τ.dim + 1) → ℝ) ↦ ?_
      constructor
      · rintro ⟨z, ⟨hzB, h1, h2⟩, hzu⟩
        rw [CellType.openProj_band_eq_snoc] at hzu
        rw [← hzu]
        refine ⟨⟨Fin.init z, hzB, by simp⟩, ?_, ?_⟩
        · simp only [Fin.init_snoc, Fin.snoc_last]; rwa [← hgf_eq (Fin.init z) hzB]
        · simp only [Fin.init_snoc, Fin.snoc_last]; rwa [← hgg_eq (Fin.init z) hzB]
      · rintro ⟨⟨x, hxB, hxu⟩, h1, h2⟩
        refine ⟨Fin.snoc x (u (Fin.last τ.dim)), ⟨by simp [hxB], ?_, ?_⟩, ?_⟩
        · simp only [Fin.init_snoc, Fin.snoc_last, hgf_eq x hxB, hxu]; exact h1
        · simp only [Fin.init_snoc, Fin.snoc_last, hgg_eq x hxB, hxu]; exact h2
        · rw [CellType.openProj_snoc_band, hxu]
          exact Fin.snoc_init_self u
    rw [himg]
    have hinit_cont : Continuous (Fin.init : (Fin (τ.dim + 1) → ℝ) → Fin τ.dim → ℝ) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hVo : IsOpen V := by
      have hV1 : IsOpen {u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} :=
        hBo.preimage hinit_cont
      have hgf_cont : ContinuousOn (fun u : Fin (τ.dim + 1) → ℝ ↦ gf (Fin.init u))
          {u | Fin.init u ∈ τ.openProj '' B} :=
        hgf_cd.continuousOn.comp hinit_cont.continuousOn fun _ hu ↦ hu
      have hgg_cont : ContinuousOn (fun u : Fin (τ.dim + 1) → ℝ ↦ gg (Fin.init u))
          {u | Fin.init u ∈ τ.openProj '' B} :=
        hgg_cd.continuousOn.comp hinit_cont.continuousOn fun _ hu ↦ hu
      have hopen1 : IsOpen ({u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} ∩
          (fun u ↦ u (Fin.last τ.dim) - gf (Fin.init u)) ⁻¹' Set.Ioi (0 : ℝ)) :=
        ((continuous_apply (Fin.last τ.dim)).continuousOn.sub hgf_cont).isOpen_inter_preimage
          hV1 isOpen_Ioi
      have hopen2 : IsOpen ({u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} ∩
          (fun u ↦ gg (Fin.init u) - u (Fin.last τ.dim)) ⁻¹' Set.Ioi (0 : ℝ)) :=
        (hgg_cont.sub (continuous_apply (Fin.last τ.dim)).continuousOn).isOpen_inter_preimage
          hV1 isOpen_Ioi
      have hEq : V = ({u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} ∩
          (fun u ↦ u (Fin.last τ.dim) - gf (Fin.init u)) ⁻¹' Set.Ioi (0 : ℝ)) ∩
          ({u : Fin (τ.dim + 1) → ℝ | Fin.init u ∈ τ.openProj '' B} ∩
          (fun u ↦ gg (Fin.init u) - u (Fin.last τ.dim)) ⁻¹' Set.Ioi (0 : ℝ)) := by
        ext u; simp only [V, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, sub_pos]; tauto
      rw [hEq]
      exact hopen1.inter hopen2
    have hgf_def : D.IsDefinableFun (τ.openProj '' B) gf :=
      (hf_def.comp_map hΨB_def fun u hu ↦ (hΨB_in u hu).1).congr fun u hu ↦ by
        have ⟨hB', hp'⟩ := hΨB_in u hu
        simp only [Function.comp_apply, hgf_eq _ hB', hp']
    have hgg_def : D.IsDefinableFun (τ.openProj '' B) gg :=
      (hg_def.comp_map hΨB_def fun u hu ↦ (hΨB_in u hu).1).congr fun u hu ↦ by
        have ⟨hB', hp'⟩ := hΨB_in u hu
        simp only [Function.comp_apply, hgg_eq _ hB', hp']
    have hVdef : D.IsDefinable V :=
      (hgf_def.band_lower.inter hgg_def.band_upper).of_eq (by
        ext u; simp only [V, mem_inter_iff, mem_ofPred_eq]; tauto)
    let Ψ : (Fin (τ.dim + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun u ↦ Fin.snoc (ΨB (Fin.init u)) (u (Fin.last τ.dim))
    have hinit_map : D.IsDefinableMap V Fin.init :=
      ⟨hVdef, fun i ↦ IsDefinableFun.proj hVdef i.castSucc⟩
    have hΨ_def : D.IsDefinableMap V Ψ := by
      refine ⟨hVdef, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
      · exact (IsDefinableFun.proj hVdef (Fin.last τ.dim)).congr fun u _ ↦ by simp [Ψ]
      · exact ((hΨB_def.2 i).comp_map hinit_map fun _ hu ↦ hu.1).congr fun u _ ↦ by simp [Ψ]
    have hinit_cd :
        ContDiff ℝ (⊤ : WithTop ℕ∞) (Fin.init : (Fin (τ.dim + 1) → ℝ) → Fin τ.dim → ℝ) :=
      contDiff_pi.mpr fun i ↦ contDiff_coord i.castSucc
    have hΨ_cd : ContDiffOn ℝ (k : WithTop ℕ∞) Ψ V := by
      refine contDiffOn_pi.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact ((contDiff_coord (Fin.last τ.dim)).of_le le_top).contDiffOn.congr fun u _ ↦ by
          simp [Ψ]
      · have hcomp : ContDiffOn ℝ (k : WithTop ℕ∞) (fun u ↦ ΨB (Fin.init u) i) V :=
          (((contDiff_coord i).of_le le_top).contDiffOn.comp hΨB_cd (mapsTo_univ _ _)).comp
            (hinit_cd.of_le le_top).contDiffOn fun _ hu ↦ hu.1
        exact hcomp.congr fun u _ ↦ by simp [Ψ]
    refine ⟨hVo, Ψ, hΨ_def, hΨ_cd, fun u hu ↦ ?_, fun z ⟨hzB, _⟩ ↦ ?_⟩
    · have ⟨hB', hp'⟩ := hΨB_in (Fin.init u) hu.1
      refine ⟨⟨by simp [Ψ, hB'], ?_, ?_⟩, ?_⟩
      · simp only [Ψ, Fin.init_snoc, Fin.snoc_last, hgf_eq _ hB', hp']; exact hu.2.1
      · simp only [Ψ, Fin.init_snoc, Fin.snoc_last, hgg_eq _ hB', hp']; exact hu.2.2
      · dsimp only [Ψ]
        rw [CellType.openProj_snoc_band, hp']
        exact Fin.snoc_init_self u
    · rw [CellType.openProj_band_eq_snoc]
      dsimp only [Ψ]
      rw [Fin.init_snoc, Fin.snoc_last, hΨB_inv (Fin.init z) hzB, Fin.snoc_init_self]

theorem isOpen_openProj_image {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : IsOpen (τ.openProj '' C) :=
  hC.exists_param.1

theorem injOn_openProj {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : Set.InjOn τ.openProj C := by
  obtain ⟨_, Ψ, _, _, _, hinv⟩ := hC.exists_param
  intro z₁ hz₁ z₂ hz₂ hEq
  rw [← hinv z₁ hz₁, ← hinv z₂ hz₂, hEq]

/-- Every `C^k` cell `C` has `IsPathConnected (τ.openProj '' C)`. -/
theorem isPathConnected_openProj_image {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : IsPathConnected (τ.openProj '' C) := by
  have hband : ∀ {d : ℕ} {VB : Set (Fin d → ℝ)} {VC : Set (Fin (d + 1) → ℝ)}
      (hVB : IsPathConnected VB)
      (s : (Fin d → ℝ) → ℝ) (hs_cont : ContinuousOn s VB)
      (hfib : ∀ v ∈ VB, s v ∈ {y | Fin.snoc v y ∈ VC} ∧
        ∀ y₁ y₂, Fin.snoc v y₁ ∈ VC → Fin.snoc v y₂ ∈ VC →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, Fin.snoc v ((1 - t) * y₁ + t * y₂) ∈ VC)
      (hproj : ∀ u ∈ VC, Fin.init u ∈ VB),
      IsPathConnected VC := by
    intro d VB VC hVB s hs_cont hfib hproj
    obtain ⟨v₀, hv₀, hjoin⟩ := hVB
    refine ⟨Fin.snoc v₀ (s v₀), (hfib v₀ hv₀).1, fun u hu ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hjoin (hproj u hu)
    let γ₁ : Path (Fin.snoc v₀ (s v₀)) (Fin.snoc (Fin.init u) (s (Fin.init u))) :=
      { toFun := fun t ↦ Fin.snoc (γ t) (s (γ t))
        continuous_toFun := continuous_pi fun j ↦ Fin.lastCases
          (by simp only [Fin.snoc_last]; exact hs_cont.comp_continuous γ.continuous hγ)
          (fun i ↦ by
            simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp γ.continuous) j
        source' := by simp
        target' := by simp }
    have hγ₁_in : ∀ t, γ₁ t ∈ VC := fun t ↦ (hfib (γ t) (hγ t)).1
    have hcont₂ : Continuous (fun t : unitInterval ↦
        (1 - (t : ℝ)) * s (Fin.init u) + (t : ℝ) * u (Fin.last d)) :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    let γ₂ : Path (Fin.snoc (Fin.init u) (s (Fin.init u))) u :=
      { toFun := fun t ↦ Fin.snoc (Fin.init u)
          ((1 - (t : ℝ)) * s (Fin.init u) + (t : ℝ) * u (Fin.last d))
        continuous_toFun := continuous_pi fun j ↦ Fin.lastCases
          (by simpa using hcont₂) (fun i ↦ by simpa using continuous_const) j
        source' := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
        target' := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp
          · simp [Fin.init] }
    have hγ₂_in : ∀ t, γ₂ t ∈ VC := fun t ↦ by
      have hu_snoc : Fin.snoc (Fin.init u) (u (Fin.last d)) ∈ VC := by
        simpa [Fin.snoc_init_self] using hu
      exact (hfib (Fin.init u) (hproj u hu)).2 _ _ (hfib (Fin.init u) (hproj u hu)).1 hu_snoc t t.2
    exact (JoinedIn.trans ⟨γ₁, hγ₁_in⟩ ⟨γ₂, hγ₂_in⟩)
  have hconv_lt : ∀ {a b c t : ℝ}, a < b → a < c → t ∈ Set.Icc (0 : ℝ) 1 →
      a < (1 - t) * b + t * c := fun {a b c t} hab hac ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hab).le,
        mul_pos ht0 (sub_pos.mpr hac)]
  have hconv_gt : ∀ {a b c t : ℝ}, b < a → c < a → t ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) * b + t * c < a := fun {a b c t} hba hca ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hba).le,
        mul_pos ht0 (sub_pos.mpr hca)]
  induction hC with
  | nil =>
    have himg : CellType.nil.openProj '' (Set.univ : Set (Fin 0 → ℝ)) = Set.univ := by
      ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Fin.elim0, trivial, funext fun i ↦ Fin.elim0 i⟩⟩
    rw [himg]
    exact isPathConnected_univ
  | @graph n τ B f _ _ ih =>
    have himg : (CellType.graph τ).openProj ''
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} =
        τ.openProj '' B := by
      ext u
      constructor
      · rintro ⟨z, ⟨hzB, _⟩, rfl⟩
        exact ⟨Fin.init z, hzB, (CellType.openProj_graph_eq_init τ z).symm⟩
      · rintro ⟨x, hxB, rfl⟩
        exact ⟨Fin.snoc x (f x), ⟨by simp [hxB], by simp⟩, CellType.openProj_snoc_graph τ x (f x)⟩
    rwa [himg]
  | @bandOpen n τ B _ ih =>
    refine hband ih (fun _ ↦ 0) continuousOn_const (fun v ⟨x, hxB, hxv⟩ ↦ ?_) ?_
    · refine ⟨⟨Fin.snoc x 0, by simp [hxB], by rw [CellType.openProj_snoc_band, hxv]⟩,
        fun y₁ y₂ _ _ t _ ↦ ⟨Fin.snoc x ((1 - t) * y₁ + t * y₂), by simp [hxB],
          by rw [CellType.openProj_snoc_band, hxv]⟩⟩
    · rintro u ⟨z, hzB, rfl⟩
      rw [CellType.openProj_band_eq_snoc, Fin.init_snoc]
      exact ⟨Fin.init z, hzB, rfl⟩
  | @bandLower n τ B f _ hf ih =>
    obtain ⟨_, gf, hgf_cd, hgf_eq⟩ := hf
    refine hband ih (fun v ↦ gf v + 1) (hgf_cd.continuousOn.add continuousOn_const)
      (fun v ⟨x, hxB, hxv⟩ ↦ ?_) ?_
    · refine ⟨⟨Fin.snoc x (gf v + 1), ⟨by simp [hxB], by simp [hgf_eq x hxB, hxv]⟩,
          by rw [CellType.openProj_snoc_band, hxv]⟩, fun y₁ y₂ hy₁ hy₂ t ht ↦ ?_⟩
      obtain ⟨z₁, ⟨hz₁B, hlt₁⟩, hz₁eq⟩ := hy₁
      obtain ⟨z₂, ⟨hz₂B, hlt₂⟩, hz₂eq⟩ := hy₂
      rw [CellType.openProj_band_eq_snoc] at hz₁eq hz₂eq
      have hv₁ : τ.openProj (Fin.init z₁) = v := by
        simpa using congrArg Fin.init hz₁eq
      have hy₁eq : z₁ (Fin.last n) = y₁ := by
        simpa using congrFun hz₁eq (Fin.last τ.dim)
      have hv₂ : τ.openProj (Fin.init z₂) = v := by
        simpa using congrArg Fin.init hz₂eq
      have hy₂eq : z₂ (Fin.last n) = y₂ := by
        simpa using congrFun hz₂eq (Fin.last τ.dim)
      have h1 : gf v < y₁ := by rw [← hv₁, ← hgf_eq _ hz₁B, ← hy₁eq]; exact hlt₁
      have h2 : gf v < y₂ := by rw [← hv₂, ← hgf_eq _ hz₂B, ← hy₂eq]; exact hlt₂
      refine ⟨Fin.snoc x ((1 - t) * y₁ + t * y₂), ⟨by simp [hxB], ?_⟩,
        by rw [CellType.openProj_snoc_band, hxv]⟩
      simp only [Fin.init_snoc, Fin.snoc_last, hgf_eq x hxB, hxv]
      exact hconv_lt h1 h2 ht
    · rintro u ⟨z, ⟨hzB, _⟩, rfl⟩
      rw [CellType.openProj_band_eq_snoc, Fin.init_snoc]
      exact ⟨Fin.init z, hzB, rfl⟩
  | @bandUpper n τ B g _ hg ih =>
    obtain ⟨_, gg, hgg_cd, hgg_eq⟩ := hg
    refine hband ih (fun v ↦ gg v - 1) (hgg_cd.continuousOn.sub continuousOn_const)
      (fun v ⟨x, hxB, hxv⟩ ↦ ?_) ?_
    · refine ⟨⟨Fin.snoc x (gg v - 1), ⟨by simp [hxB], by simp [hgg_eq x hxB, hxv]⟩,
          by rw [CellType.openProj_snoc_band, hxv]⟩, fun y₁ y₂ hy₁ hy₂ t ht ↦ ?_⟩
      obtain ⟨z₁, ⟨hz₁B, hlt₁⟩, hz₁eq⟩ := hy₁
      obtain ⟨z₂, ⟨hz₂B, hlt₂⟩, hz₂eq⟩ := hy₂
      rw [CellType.openProj_band_eq_snoc] at hz₁eq hz₂eq
      have hv₁ : τ.openProj (Fin.init z₁) = v := by simpa using congrArg Fin.init hz₁eq
      have hy₁eq : z₁ (Fin.last n) = y₁ := by simpa using congrFun hz₁eq (Fin.last τ.dim)
      have hv₂ : τ.openProj (Fin.init z₂) = v := by simpa using congrArg Fin.init hz₂eq
      have hy₂eq : z₂ (Fin.last n) = y₂ := by simpa using congrFun hz₂eq (Fin.last τ.dim)
      have h1 : y₁ < gg v := by rw [← hv₁, ← hgg_eq _ hz₁B, ← hy₁eq]; exact hlt₁
      have h2 : y₂ < gg v := by rw [← hv₂, ← hgg_eq _ hz₂B, ← hy₂eq]; exact hlt₂
      refine ⟨Fin.snoc x ((1 - t) * y₁ + t * y₂), ⟨by simp [hxB], ?_⟩,
        by rw [CellType.openProj_snoc_band, hxv]⟩
      simp only [Fin.init_snoc, Fin.snoc_last, hgg_eq x hxB, hxv]
      exact hconv_gt h1 h2 ht
    · rintro u ⟨z, ⟨hzB, _⟩, rfl⟩
      rw [CellType.openProj_band_eq_snoc, Fin.init_snoc]
      exact ⟨Fin.init z, hzB, rfl⟩
  | @bandBounded n τ B f g _ hf hg hfg ih =>
    obtain ⟨_, gf, hgf_cd, hgf_eq⟩ := hf
    obtain ⟨_, gg, hgg_cd, hgg_eq⟩ := hg
    refine hband ih (fun v ↦ (gf v + gg v) / 2)
      ((hgf_cd.continuousOn.add hgg_cd.continuousOn).div_const 2)
      (fun v ⟨x, hxB, hxv⟩ ↦ ?_) ?_
    · have hlt_v : gf v < gg v := by
        rw [← hxv, ← hgf_eq x hxB, ← hgg_eq x hxB]; exact hfg x hxB
      refine ⟨⟨Fin.snoc x ((gf v + gg v) / 2),
          ⟨by simp [hxB], by simp only [Fin.init_snoc, Fin.snoc_last, hgf_eq x hxB, hxv]; linarith,
            by simp only [Fin.init_snoc, Fin.snoc_last, hgg_eq x hxB, hxv]; linarith⟩,
          by rw [CellType.openProj_snoc_band, hxv]⟩, fun y₁ y₂ hy₁ hy₂ t ht ↦ ?_⟩
      obtain ⟨z₁, ⟨hz₁B, h1a, h1b⟩, hz₁eq⟩ := hy₁
      obtain ⟨z₂, ⟨hz₂B, h2a, h2b⟩, hz₂eq⟩ := hy₂
      rw [CellType.openProj_band_eq_snoc] at hz₁eq hz₂eq
      have hv₁ : τ.openProj (Fin.init z₁) = v := by simpa using congrArg Fin.init hz₁eq
      have hy₁eq : z₁ (Fin.last n) = y₁ := by simpa using congrFun hz₁eq (Fin.last τ.dim)
      have hv₂ : τ.openProj (Fin.init z₂) = v := by simpa using congrArg Fin.init hz₂eq
      have hy₂eq : z₂ (Fin.last n) = y₂ := by simpa using congrFun hz₂eq (Fin.last τ.dim)
      have ha1 : gf v < y₁ := by rw [← hv₁, ← hgf_eq _ hz₁B, ← hy₁eq]; exact h1a
      have hb1 : y₁ < gg v := by rw [← hv₁, ← hgg_eq _ hz₁B, ← hy₁eq]; exact h1b
      have ha2 : gf v < y₂ := by rw [← hv₂, ← hgf_eq _ hz₂B, ← hy₂eq]; exact h2a
      have hb2 : y₂ < gg v := by rw [← hv₂, ← hgg_eq _ hz₂B, ← hy₂eq]; exact h2b
      refine ⟨Fin.snoc x ((1 - t) * y₁ + t * y₂), ⟨by simp [hxB], ?_, ?_⟩,
        by rw [CellType.openProj_snoc_band, hxv]⟩
      · simp only [Fin.init_snoc, Fin.snoc_last, hgf_eq x hxB, hxv]; exact hconv_lt ha1 ha2 ht
      · simp only [Fin.init_snoc, Fin.snoc_last, hgg_eq x hxB, hxv]; exact hconv_gt hb1 hb2 ht
    · rintro u ⟨z, ⟨hzB, _⟩, rfl⟩
      rw [CellType.openProj_band_eq_snoc, Fin.init_snoc]
      exact ⟨Fin.init z, hzB, rfl⟩

/-- Every `C^k` cell is path-connected. -/
theorem isPathConnected {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : IsPathConnected C := by
  obtain ⟨_, Ψ, _, hΨ_cd, hΨ_in, hΨ_inv⟩ := hC.exists_param
  have hEq : Ψ '' (τ.openProj '' C) = C := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (hΨ_in u hu).1
    · intro hz; exact ⟨τ.openProj z, ⟨z, hz, rfl⟩, hΨ_inv z hz⟩
  rw [← hEq]
  exact hC.isPathConnected_openProj_image.image' hΨ_cd.continuousOn

/-- Every `C^k` cell is connected. -/
theorem isConnected {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : IsConnected C :=
  hC.isPathConnected.isConnected

/-- For `k = 0`, `IsCellFunOn 0 τ C f` is equivalent to definability and continuity on `C`. -/
theorem isCellFunOn_zero_iff {n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hC : D.IsSmoothCell 0 τ C) :
    D.IsCellFunOn 0 τ C f ↔ D.IsDefinableFun C f ∧ ContinuousOn f C := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.continuousOn⟩, fun ⟨hdef, hcont⟩ ↦ ⟨hdef, ?_⟩⟩
  obtain ⟨_, Ψ, _, hΨ_cd, hΨ_in, hΨ_inv⟩ := hC.exists_param
  refine ⟨f ∘ Ψ, ?_, fun x hx ↦ by simp [hΨ_inv x hx]⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  exact hcont.comp hΨ_cd.continuousOn fun u hu ↦ (hΨ_in u hu).1

/-- Restricting a `C^k` cell function from a `C^k` cell `C` to any `C^k` subcell `C' ⊆ C` yields a
`C^k` cell function on `C'`. -/
theorem isCellFunOn_subset {k n : ℕ} {τ τ' : CellType n} {C C' : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hC' : D.IsSmoothCell k τ' C') (hsub : C' ⊆ C)
    (hf : D.IsCellFunOn k τ C f) : D.IsCellFunOn k τ' C' f := by
  obtain ⟨hdef, g, hg_cd, hgf⟩ := hf
  obtain ⟨_, Ψ', _, hΨ'_cd, hΨ'_in, hΨ'_inv⟩ := hC'.exists_param
  refine ⟨IsDefinableFun.restrict hdef hC'.isDefinable hsub, g ∘ τ.openProj ∘ Ψ', ?_,
    fun x hx ↦ ?_⟩
  · have hcomp : ContDiffOn ℝ (k : WithTop ℕ∞) (τ.openProj ∘ Ψ') (τ'.openProj '' C') :=
      (τ.contDiff_openProj.of_le le_top).contDiffOn.comp hΨ'_cd (mapsTo_univ _ _)
    exact hg_cd.comp hcomp fun u hu ↦ ⟨Ψ' u, hsub (hΨ'_in u hu).1, rfl⟩
  · simp only [Function.comp_apply, hΨ'_inv x hx]
    exact hgf x (hsub hx)

/-- An `n`-dimensional cell in `Fin n → ℝ` is open. -/
theorem isOpen_of_dim_eq {k n : ℕ} {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) (hdim : τ.dim = n) : IsOpen C := by
  have hτ : τ = CellType.allBand n := CellType.eq_allBand_of_dim_eq τ hdim
  subst hτ
  have hopen := hC.isOpen_openProj_image
  have hpre : C = (CellType.allBand n).openProj ⁻¹' ((CellType.allBand n).openProj '' C) := by
    ext x
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hEq⟩
      have hxy : y = x := funext fun j ↦ by
        have h := congrFun hEq (Fin.cast (CellType.dim_allBand n).symm j)
        change y ((CellType.allBand n).coordIdx _) = x ((CellType.allBand n).coordIdx _) at h
        simpa [CellType.coordIdx_allBand] using h
      exact hxy ▸ hy
  rw [hpre]
  exact hopen.preimage (CellType.continuous_openProj _)


end IsSmoothCell

end OMinimalStructure

end Real
