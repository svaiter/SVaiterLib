import SVaiterLib.Probability.UniformAvg

/-!
# Stochastic iterations driven by uniformly drawn indices

A generic model of a stochastic iterative method whose only randomness is an index `i ∈ I` (a finite type)
drawn uniformly and independently at each iteration (e.g. the sample of a stochastic gradient method):

* `IndexedScheme S I`: a time-dependent update `next t s i` of the state `s : S` with the index `i` drawn at
  iteration `t` (step sizes and any other schedule are absorbed in the time dependence);
* `IndexedScheme.traj A s0 t ω`: the state after `t` iterations from `s0`, as a function of the drawn indices
  `ω : Fin t → I`;
* `IndexedScheme.expect t f`: the total expectation at time `t` of a quantity depending on the first `t` indices
  (the uniform average over `Fin t → I`), with the tower property `expect_succ`;
* `IndexedScheme.mean A s0 t φ = 𝔼[φ(s^t)]`, with `mean_succ`: `𝔼[φ(s^{t+1})] = 𝔼[𝔼_t φ(s^{t+1})]`, the
  conditional expectation given the past being the average over the next index.

A concrete method with extra structure (named components, step sizes, …) is modelled by building an
`IndexedScheme` from it; its trajectory is then definitionally `IndexedScheme.traj`.

Originally developed for the formalization of M. Dagréou et al., arXiv:2201.13409v4
(https://github.com/svaiter/dagreou2022bilevel).
-/

namespace SVaiterLib.Probability

noncomputable section

/-- A stochastic iteration on the state space `S`, driven at each iteration by an index in `I`: at iteration `t`,
the state `s` becomes `next t s i`, where `i` is the index drawn at that iteration. -/
structure IndexedScheme (S I : Type*) where
  /-- The update at iteration `t`, with drawn index `i`. -/
  next : ℕ → S → I → S

namespace IndexedScheme

variable {S I : Type*}

/-- The state after `t` iterations from `s0`, as a function of the drawn indices `ω 0, …, ω (t - 1)`. -/
def traj (A : IndexedScheme S I) (s0 : S) : (t : ℕ) → (Fin t → I) → S
  | 0, _ => s0
  | t + 1, ω => A.next t (A.traj s0 t (Fin.init ω)) (ω (Fin.last t))

/-- The trajectory starts at `s0`. -/
@[simp] theorem traj_zero (A : IndexedScheme S I) (s0 : S) (ω : Fin 0 → I) : A.traj s0 0 ω = s0 := rfl

/-- Defining equation of the trajectory at `t + 1`. -/
theorem traj_succ (A : IndexedScheme S I) (s0 : S) (t : ℕ) (ω : Fin (t + 1) → I) :
    A.traj s0 (t + 1) ω = A.next t (A.traj s0 t (Fin.init ω)) (ω (Fin.last t)) := rfl

/-- One more iteration with index `i` after the indices `ω`. -/
theorem traj_snoc (A : IndexedScheme S I) (s0 : S) (t : ℕ) (ω : Fin t → I) (i : I) :
    A.traj s0 (t + 1) (Fin.snoc ω i) = A.next t (A.traj s0 t ω) i := by
  simp [traj, Fin.init_snoc, Fin.snoc_last]

variable [Fintype I]

/-- Total expectation at time `t` of a quantity depending on the first `t` drawn indices (uniform and
independent). -/
def expect (t : ℕ) (f : (Fin t → I) → ℝ) : ℝ :=
  avg f

/-- Unfolding `expect`. -/
theorem expect_def (t : ℕ) (f : (Fin t → I) → ℝ) : expect t f = avg f := rfl

/-- Tower property: `𝔼[f(ω₀, …, ω_t)] = 𝔼[𝔼_t f]`, the inner average being over the last index. -/
theorem expect_succ (t : ℕ) (f : (Fin (t + 1) → I) → ℝ) :
    expect (t + 1) f = expect t (fun ω => avg fun i => f (Fin.snoc ω i)) :=
  avg_fin_succ t f

/-- At time `0` the expectation is the value (there is one index sequence). -/
theorem expect_zero (f : (Fin 0 → I) → ℝ) (ω : Fin 0 → I) : expect 0 f = f ω :=
  avg_fin_zero f ω

/-- Additivity of `expect`. -/
@[simp] theorem expect_add (t : ℕ) (f g : (Fin t → I) → ℝ) :
    expect t (fun ω => f ω + g ω) = expect t f + expect t g := avg_add f g

/-- `expect` of a difference. -/
@[simp] theorem expect_sub (t : ℕ) (f g : (Fin t → I) → ℝ) :
    expect t (fun ω => f ω - g ω) = expect t f - expect t g := avg_sub f g

/-- Homogeneity of `expect`. -/
@[simp] theorem expect_mul_left (t : ℕ) (c : ℝ) (f : (Fin t → I) → ℝ) :
    expect t (fun ω => c * f ω) = c * expect t f := avg_mul_left c f

/-- `expect` of a constant. -/
@[simp] theorem expect_const [Nonempty I] (t : ℕ) (c : ℝ) : expect (I := I) t (fun _ => c) = c :=
  avg_const (α := Fin t → I) c

/-- Monotonicity of `expect`. -/
theorem expect_mono {t : ℕ} {f g : (Fin t → I) → ℝ} (h : ∀ ω, f ω ≤ g ω) : expect t f ≤ expect t g :=
  avg_mono h

/-- `expect` of a nonnegative quantity is nonnegative. -/
theorem expect_nonneg {t : ℕ} {f : (Fin t → I) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ expect t f := avg_nonneg h

/-! ## Expectation of a functional of the state along the trajectory -/

variable (A : IndexedScheme S I) (s0 : S)

/-- `𝔼[φ(s^t)]`: the expectation at time `t` of a functional `φ` of the state. -/
def mean (t : ℕ) (φ : S → ℝ) : ℝ :=
  expect t (fun ω => φ (A.traj s0 t ω))

/-- Tower property along the trajectory: `𝔼[φ(s^{t+1})] = 𝔼[𝔼_t φ(s^{t+1})]`, where `𝔼_t` averages over the
index drawn at iteration `t`. -/
theorem mean_succ (t : ℕ) (φ : S → ℝ) :
    A.mean s0 (t + 1) φ = A.mean s0 t (fun s => avg fun i => φ (A.next t s i)) := by
  simp only [mean, expect_succ, traj_snoc]

/-- At time `0`, `𝔼[φ(s⁰)] = φ(s0)`. -/
@[simp] theorem mean_zero (φ : S → ℝ) : A.mean s0 0 φ = φ s0 := by
  rw [mean, expect_zero _ Fin.elim0]; rfl

variable {A s0}

/-- Additivity of `mean`. -/
@[simp] theorem mean_add (t : ℕ) (φ ψ : S → ℝ) :
    A.mean s0 t (fun s => φ s + ψ s) = A.mean s0 t φ + A.mean s0 t ψ :=
  expect_add t _ _

/-- `mean` of a difference. -/
@[simp] theorem mean_sub (t : ℕ) (φ ψ : S → ℝ) :
    A.mean s0 t (fun s => φ s - ψ s) = A.mean s0 t φ - A.mean s0 t ψ :=
  expect_sub t _ _

/-- Homogeneity of `mean`. -/
@[simp] theorem mean_mul_left (t : ℕ) (c : ℝ) (φ : S → ℝ) :
    A.mean s0 t (fun s => c * φ s) = c * A.mean s0 t φ :=
  expect_mul_left t c _

/-- `mean` of a constant. -/
@[simp] theorem mean_const [Nonempty I] (t : ℕ) (c : ℝ) : A.mean s0 t (fun _ => c) = c :=
  expect_const t c

/-- Monotonicity, only along the reachable states. -/
theorem mean_mono {t : ℕ} {φ ψ : S → ℝ} (h : ∀ ω, φ (A.traj s0 t ω) ≤ ψ (A.traj s0 t ω)) :
    A.mean s0 t φ ≤ A.mean s0 t ψ :=
  expect_mono h

/-- `mean` of a functional nonnegative along the reachable states is nonnegative. -/
theorem mean_nonneg {t : ℕ} {φ : S → ℝ} (h : ∀ ω, 0 ≤ φ (A.traj s0 t ω)) : 0 ≤ A.mean s0 t φ :=
  expect_nonneg h

/-- A bound along the reachable states bounds `mean`. -/
theorem mean_le_of_le [Nonempty I] {t : ℕ} {φ : S → ℝ} {c : ℝ} (h : ∀ ω, φ (A.traj s0 t ω) ≤ c) :
    A.mean s0 t φ ≤ c := by
  simpa using mean_mono (A := A) (s0 := s0) (ψ := fun _ => c) h

/-- A lower bound along the reachable states bounds `mean` from below. -/
theorem le_mean_of_le [Nonempty I] {t : ℕ} {φ : S → ℝ} {c : ℝ} (h : ∀ ω, c ≤ φ (A.traj s0 t ω)) :
    c ≤ A.mean s0 t φ := by
  simpa using mean_mono (A := A) (s0 := s0) (φ := fun _ => c) h

end IndexedScheme

end

end SVaiterLib.Probability
