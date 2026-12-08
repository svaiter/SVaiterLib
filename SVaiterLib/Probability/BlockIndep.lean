import Mathlib

/-!
# Independence of functions of disjoint blocks of coordinates of a product measure

Under the product measure `infinitePi μ` on `Π i, X i`, random variables depending on pairwise disjoint blocks
of coordinates are independent. The blocks are the fibres of a labelling `β : ι → κ`.

* `blockGlue β`: the measurable regrouping `(Π k, Π i : β⁻¹{k}, X i) → Π i, X i`, with
  `map_blockGlue_infinitePi`: it pushes the product of the block products to `infinitePi μ`.
* `iIndepFun_of_dependsOn_blocks`: if `f t` only depends on the coordinates in the block `b t` and `b` is
  injective, then `(f t)_t` is independent under `infinitePi μ`.
* `map_optionSplit_infinitePi`: `infinitePi` over `Option ι` is the product of the `none` factor and the
  `infinitePi` over `ι`.

Originally developed for the formalization of S. Jaffard et al., arXiv:2405.18828v2
(https://github.com/svaiter/jaffard2026chani); "the paper" and TeX line numbers below refer to that source.
-/

open MeasureTheory ProbabilityTheory

namespace SVaiterLib.Probability

section Blocks

variable {ι κ : Type*} {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- Regrouping of coordinates by the fibres of `β`. -/
def blockGlue (β : ι → κ) (y : (k : κ) → (i : {i // β i = k}) → X i) : (i : ι) → X i :=
  fun i => y (β i) ⟨i, rfl⟩

theorem measurable_blockGlue (β : ι → κ) : Measurable (blockGlue (X := X) β) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_pi_apply (β i))

variable (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Regrouping the coordinates by blocks preserves the product measure. -/
theorem map_blockGlue_infinitePi (β : ι → κ) :
    (Measure.infinitePi fun k => Measure.infinitePi fun i : {i // β i = k} => μ i).map (blockGlue β) =
      Measure.infinitePi μ := by
  set Q := Measure.infinitePi fun k => Measure.infinitePi fun i : {i // β i = k} => μ i
  have hm : ∀ i, Measurable fun y : (k : κ) → (i : {i // β i = k}) → X i => y (β i) ⟨i, rfl⟩ :=
    fun i => (measurable_pi_apply _).comp (measurable_pi_apply (β i))
  have hind : iIndepFun (fun i (y : (k : κ) → (i : {i // β i = k}) → X i) => y (β i) ⟨i, rfl⟩) Q := by
    have h := iIndepFun_uncurry_infinitePi (X := fun k (i : {i // β i = k}) (x : X i) => x)
      (fun k (i : {i // β i = k}) => μ i) (fun _ _ => measurable_id)
    exact h.precomp (g := fun i => (⟨β i, ⟨i, rfl⟩⟩ : Σ k, {i // β i = k}))
      (fun i j h => congrArg (fun p : Σ k, {i // β i = k} => p.2.val) h)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm] at hind
  rw [show blockGlue β = fun (y : (k : κ) → (i : {i // β i = k}) → X i) i => y (β i) ⟨i, rfl⟩ from rfl, hind]
  congr 1; funext i
  have : (fun y : (k : κ) → (i : {i // β i = k}) → X i => y (β i) ⟨i, rfl⟩) =
      (fun z : (j : {j // β j = β i}) → X j => z ⟨i, rfl⟩) ∘ (fun y => y (β i)) := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _), Measure.infinitePi_map_eval,
    Measure.infinitePi_map_eval]

/-- **Block independence.** Under `infinitePi μ`, functions `f t` that only depend on the coordinates of the
block `β⁻¹{b t}`, for an injective `b`, are independent. -/
theorem iIndepFun_of_dependsOn_blocks [∀ i, Nonempty (X i)] {T : Type*} {γ : T → Type*}
    [∀ t, MeasurableSpace (γ t)] (β : ι → κ) (b : T → κ) (hb : Function.Injective b)
    (f : (t : T) → ((i : ι) → X i) → γ t) (hf : ∀ t, Measurable (f t))
    (hdep : ∀ t ω ω', (∀ i, β i = b t → ω i = ω' i) → f t ω = f t ω') :
    iIndepFun f (Measure.infinitePi μ) := by
  classical
  set Q := Measure.infinitePi fun k => Measure.infinitePi fun i : {i // β i = k} => μ i
  let y₀ : (k : κ) → (i : {i // β i = k}) → X i := fun _ _ => Classical.arbitrary _
  -- `f t ∘ blockGlue` only depends on the coordinate `b t`
  let g : (t : T) → ((i : {i // β i = b t}) → X i) → γ t :=
    fun t z => f t (blockGlue β (Function.update y₀ (b t) z))
  have hg : ∀ t, Measurable (g t) := fun t =>
    (hf t).comp ((measurable_blockGlue β).comp (measurable_update y₀))
  have hfg : ∀ t, f t ∘ blockGlue β = fun y => g t (y (b t)) := by
    intro t; funext y
    refine hdep t _ _ fun i hi => ?_
    have key : ∀ k (h : k = b t), (Function.update y₀ (b t) (y (b t))) k = y k := by
      rintro k rfl; simp
    exact (congrFun (key (β i) hi) ⟨i, rfl⟩).symm
  have hind : iIndepFun (fun t (y : (k : κ) → (i : {i // β i = k}) → X i) => g t (y (b t))) Q := by
    have h0 : iIndepFun (fun k (y : (k : κ) → (i : {i // β i = k}) → X i) => y k) Q :=
      iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
    exact (h0.precomp hb).comp g hg
  have hmeas : ∀ t, Measurable (fun (y : (k : κ) → (i : {i // β i = k}) → X i) => g t (y (b t))) := fun t =>
    (hg t).comp (measurable_pi_apply (b t))
  rw [← map_blockGlue_infinitePi μ β]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun t => hf t)]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas] at hind
  rw [Measure.map_map (measurable_pi_iff.2 fun t => hf t) (measurable_blockGlue β)]
  have : (fun ω t => f t ω) ∘ blockGlue β =
      fun (y : (k : κ) → (i : {i // β i = k}) → X i) t => g t (y (b t)) := by
    funext y t; exact congrFun (hfg t) y
  rw [this, hind]
  congr 1; funext t
  rw [Measure.map_map (hf t) (measurable_blockGlue β), hfg t]

end Blocks

section OptionSplit

variable {ι : Type*} {X : Option ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)]
  (μ : (i : Option ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Splitting a family indexed by `Option ι` into its `none` coordinate and the rest. -/
def optionSplit (c : (i : Option ι) → X i) : X none × ((i : ι) → X (some i)) := (c none, fun i => c (some i))

omit [∀ i, Nonempty (X i)] in
theorem measurable_optionSplit : Measurable (optionSplit (X := X)) :=
  (measurable_pi_apply none).prodMk (measurable_pi_iff.2 fun i => measurable_pi_apply (some i))

/-- `infinitePi` over `Option ι` is the product of the `none` factor and `infinitePi` over `ι`. -/
theorem map_optionSplit_infinitePi :
    (Measure.infinitePi μ).map optionSplit = (μ none).prod (Measure.infinitePi fun i => μ (some i)) := by
  classical
  have hind : IndepFun (fun c : (i : Option ι) → X i => c none) (fun c i => c (some i))
      (Measure.infinitePi μ) := by
    -- two blocks, labelled by `Option.isSome`; each block function restricts to its block
    let c₀ : (i : Option ι) → X i := fun _ => Classical.arbitrary _
    let r : Bool → ((i : Option ι) → X i) → ((i : Option ι) → X i) :=
      fun b c o => if o.isSome = b then c o else c₀ o
    have hr : ∀ b, Measurable (r b) := fun b => measurable_pi_iff.2 fun o => by
      by_cases h : o.isSome = b
      · simp only [r, h, ite_true]; exact measurable_pi_apply o
      · simp only [r, h, ite_false]; exact measurable_const
    have h := iIndepFun_of_dependsOn_blocks μ (fun i : Option ι => i.isSome) id Function.injective_id r hr
      (fun b ω ω' h => funext fun o => by
        by_cases ho : o.isSome = b
        · simp only [r, ho, ite_true]; exact h o ho
        · simp only [r, ho, ite_false])
    have h2 := (h.indepFun (i := false) (j := true) (by simp)).comp (measurable_pi_apply none)
      (measurable_pi_iff.2 fun i => measurable_pi_apply (some i))
    convert h2 using 1
    · funext c; simp [r]
    · funext c i; simp [r]
  have hmap1 : (Measure.infinitePi μ).map (fun c => c none) = μ none := Measure.infinitePi_map_eval μ none
  have hmap2 : (Measure.infinitePi μ).map (fun c i => c (some i)) = Measure.infinitePi fun i => μ (some i) :=
    Measure.map_infinitePi_infinitePi_of_inj (Option.some_injective ι)
  rw [show (optionSplit : ((i : Option ι) → X i) → _) = fun c => (c none, fun i => c (some i)) from rfl,
    ← hmap1, ← hmap2]
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply none).aemeasurable
    (measurable_pi_iff.2 fun i => measurable_pi_apply (some i)).aemeasurable).1 hind

end OptionSplit

end SVaiterLib.Probability
