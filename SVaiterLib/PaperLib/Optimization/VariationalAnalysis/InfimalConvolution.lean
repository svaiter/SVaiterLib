/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/InfimalConvolution.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/InfimalConvolution.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Characteristic Indicators, Support Functions, and Infimal Convolution

Extended-real calculus of characteristic indicator functions, support functions, and infimal
convolution over real dual pairs `(E, F, B)`, built on `TauCeti.fenchelConjugate` and
`TauCeti.subdifferential`:

- **Characteristic indicators (`charIndicator`)**: order reversal, intersection/union algebra,
  epigraphical convexity (`convex_epigraph_charIndicator_iff`), and lower semicontinuity
  (`lowerSemicontinuous_charIndicator_iff`).
- **Support functions (`supportFun`) and duality**: positive homogeneity (`supportFun_smul_pos`),
  epigraphical convexity (`convex_epigraph_supportFun`), conjugation $\delta_S^\star =
  \sigma_{B, S}$ (`fenchelConjugate_charIndicator`), Fenchel–Moreau biconjugation
  (`fenchelConjugate_flip_supportFun_eq_charIndicator`,
  `fenchelConjugate_innerₗ_supportFun_eq_charIndicator`), normal subdifferentials
  (`mem_subdifferential_charIndicator_iff`), and constrained Fermat optimality
  (`isMinOn_iff_zero_mem_subdifferential_add_charIndicator`).
- **Infimal convolution (`infConv`) and Rockafellar–Moreau duality**: commutative monoid laws
  (`infConv_comm`, `infConv_charIndicator_zero`, `charIndicator_zero_infConv`, `infConv_assoc`),
  Minkowski indicator convolution (`infConv_charIndicator_eq`), convexity preservation
  (`convex_epigraph_infConv`), conjugate additivity (`fenchelConjugate_infConv_apply`,
  `fenchelConjugate_infConv`), and exact subdifferential intersection (`IsInfConvExactAt`,
  `subdifferential_infConv_eq_inter`).
- **Huber regularization and non-exactness witnesses**: Huber convolution (`huberLoss`,
  `huberMinimizer`, `infConv_abs_sq_div_eq_huberLoss`, `existsUnique_isInfConvExactAt_abs_sq_div`),
  finite non-exact exponential convolution (`infConv_exp_zero`, `not_isInfConvExactAt_exp_zero`),
  and `[Nontrivial]` separation witnesses (`exists_nontrivial_isInfConvExactAt`,
  `exists_nontrivial_not_isInfConvExactAt`).

## Main declarations

- `VariationalAnalysis.charIndicator`, `VariationalAnalysis.supportFun`,
  `VariationalAnalysis.infConv`, `VariationalAnalysis.IsInfConvExactAt`,
  `VariationalAnalysis.huberLoss`, `VariationalAnalysis.huberMinimizer`.
- `VariationalAnalysis.fenchelConjugate_charIndicator`,
  `VariationalAnalysis.fenchelConjugate_flip_supportFun_eq_charIndicator`,
  `VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator`,
  `VariationalAnalysis.convex_epigraph_infConv`, `VariationalAnalysis.fenchelConjugate_infConv`,
  `VariationalAnalysis.subdifferential_infConv_eq_inter`,
  `VariationalAnalysis.infConv_abs_sq_div_eq_huberLoss`.
-/

public section

open scoped Pointwise

namespace VariationalAnalysis

private lemma exists_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) : ∃ r : ℝ, (r : EReal) = u :=
  ⟨u.toReal, EReal.coe_toReal ht hb⟩

/-! ### Characteristic indicator function -/

section CharIndicator

variable {E : Type*}

/-- The characteristic indicator function $\delta_S : E \to \overline{\mathbb{R}}$ of a subset
$S \subseteq E$, taking the value $0$ on $S$ and $+\infty$ outside $S$. -/
noncomputable def charIndicator (S : Set E) (x : E) : EReal := by
  classical exact if x ∈ S then 0 else ⊤

/-- Definitional unfolding of `VariationalAnalysis.charIndicator`. -/
theorem charIndicator_def (S : Set E) (x : E) :
    charIndicator S x = (by classical exact if x ∈ S then 0 else ⊤) := (rfl)

/-- On any element $x \in S$, the characteristic indicator $\delta_S(x)$ equals $0$. -/
@[simp, grind =] theorem charIndicator_of_mem {S : Set E} {x : E} (hx : x ∈ S) :
    charIndicator S x = 0 := by classical simp [charIndicator, hx]

/-- Outside $S$, the characteristic indicator $\delta_S(x)$ equals $+\infty$. -/
@[simp, grind =] theorem charIndicator_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    charIndicator S x = ⊤ := by classical simp [charIndicator, hx]

/-- Characterization of the zero locus of `charIndicator`: $\delta_S(x) = 0 \iff x \in S$. -/
@[grind =] theorem charIndicator_eq_zero_iff {S : Set E} {x : E} :
    charIndicator S x = 0 ↔ x ∈ S := by by_cases hx : x ∈ S <;> simp [hx]

/-- Characterization of the $+\infty$ locus of `charIndicator`:
$\delta_S(x) = +\infty \iff x \notin S$. -/
@[grind =] theorem charIndicator_eq_top_iff {S : Set E} {x : E} :
    charIndicator S x = ⊤ ↔ x ∉ S := by by_cases hx : x ∈ S <;> simp [hx]

/-- The characteristic indicator of any subset is everywhere nonnegative. -/
theorem charIndicator_nonneg (S : Set E) (x : E) : 0 ≤ charIndicator S x := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- The characteristic indicator of any subset never takes the value $-\infty$. -/
@[simp, grind .] theorem charIndicator_ne_bot (S : Set E) (x : E) : charIndicator S x ≠ ⊥ := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- The effective domain $\{x \in E \mid \delta_S(x) \ne +\infty\}$ of $\delta_S$ equals $S$. -/
@[simp] theorem setOf_charIndicator_ne_top (S : Set E) : {x : E | charIndicator S x ≠ ⊤} = S := by
  ext x; simp [charIndicator_eq_top_iff]

/-- The characteristic indicator of the empty set is constantly $+\infty$. -/
@[simp] theorem charIndicator_empty : charIndicator (∅ : Set E) = ⊤ := by ext x; simp

/-- The characteristic indicator of the universal set `Set.univ` is constantly $0$. -/
@[simp] theorem charIndicator_univ : charIndicator (Set.univ : Set E) = 0 := by ext x; simp

/-- Pointwise order on characteristic indicators reverses subset inclusion:
$\delta_T \le \delta_S$ if and only if $S \subseteq T$. -/
theorem charIndicator_le_charIndicator_iff {S T : Set E} :
    charIndicator T ≤ charIndicator S ↔ S ⊆ T := by
  refine ⟨fun h x hx ↦ ?_, fun hST x ↦ ?_⟩
  · by_contra hxT; have hx' := h x
    rw [charIndicator_of_mem hx, charIndicator_of_notMem hxT, top_le_iff] at hx'
    exact EReal.coe_ne_top 0 hx'
  · by_cases hx : x ∈ S; · simp [hx, hST hx]
    simp [hx]

/-- The characteristic indicator of an intersection equals the sum of the indicators:
$\delta_{S \cap T} = \delta_S + \delta_T$. -/
@[simp] theorem charIndicator_inter (S T : Set E) :
    charIndicator (S ∩ T) = charIndicator S + charIndicator T := by
  ext x; by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

/-- The characteristic indicator of a union is the pointwise minimum of the indicators. -/
theorem charIndicator_union (S T : Set E) (x : E) :
    charIndicator (S ∪ T) x = min (charIndicator S x) (charIndicator T x) := by
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

end CharIndicator

section CharIndicatorRegularity

/-- The real epigraph of $\delta_S$ is convex in $E \times \mathbb{R}$ if and only if $S$ is
convex in $E$. -/
theorem convex_epigraph_charIndicator_iff {E : Type*} [AddCommMonoid E] [SMul ℝ E] {S : Set E} :
    Convex ℝ {p : E × ℝ | charIndicator S p.1 ≤ (p.2 : EReal)} ↔ Convex ℝ S := by
  constructor
  · intro h x hx y hy a b ha hb hab
    by_contra hmem; have hcomb := h (x := (x, (0 : ℝ))) (y := (y, (0 : ℝ)))
      (by simp [hx]) (by simp [hy]) ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Set.mem_ofPred_eq,
      charIndicator_of_notMem hmem, top_le_iff] at hcomb
    exact EReal.coe_ne_top 0 hcomb
  · intro hS p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hpS : p.1 ∈ S := by
      by_contra hnot; rw [charIndicator_of_notMem hnot, top_le_iff] at hp
      exact EReal.coe_ne_top p.2 hp
    have hqS : q.1 ∈ S := by
      by_contra hnot; rw [charIndicator_of_notMem hnot, top_le_iff] at hq
      exact EReal.coe_ne_top q.2 hq
    have hp0 : 0 ≤ p.2 := by simpa [hpS] using hp
    have hq0 : 0 ≤ q.2 := by simpa [hqS] using hq
    simp only [Prod.fst_add, Prod.smul_fst, charIndicator_of_mem (hS hpS hqS ha hb hab),
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0))

/-- Over any topological space $E$, $\delta_S : E \to \overline{\mathbb{R}}$ is lower
semicontinuous if and only if $S$ is closed in $E$. -/
theorem lowerSemicontinuous_charIndicator_iff {E : Type*} [TopologicalSpace E] {S : Set E} :
    LowerSemicontinuous (charIndicator S) ↔ IsClosed S := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  refine ⟨fun h ↦ ?_, fun hS y ↦ ?_⟩
  · convert h 0 using 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
  · rcases lt_or_ge y 0 with hy | hy
    · convert isClosed_empty using 1; ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hy.trans_le (charIndicator_nonneg S x)
    · rcases eq_or_ne y ⊤ with rfl | hy_top
      · convert isClosed_univ using 1; ext x; simp
      · convert hS using 1; ext x; by_cases hx : x ∈ S <;> simp [hx, hy, hy_top]

end CharIndicatorRegularity

/-! ### Support function and indicator–support duality -/

section SupportFun

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- The support function $\sigma_{B, S} : F \to \overline{\mathbb{R}}$ of a subset $S \subseteq E$
with respect to the pairing $B$, defined by $\sigma_{B, S}(y) := \sup_{x \in S} B(x, y)$. -/
noncomputable def supportFun (S : Set E) (y : F) : EReal := ⨆ x ∈ S, (B x y : EReal)

/-- Definitional unfolding of `VariationalAnalysis.supportFun`. -/
theorem supportFun_def (S : Set E) : supportFun B S = fun y ↦ ⨆ x ∈ S, (B x y : EReal) := (rfl)

/-- Pointwise evaluation formula for `VariationalAnalysis.supportFun`. -/
theorem supportFun_apply (S : Set E) (y : F) : supportFun B S y = ⨆ x ∈ S, (B x y : EReal) := (rfl)

/-- The support function of the empty set is constantly $-\infty$. -/
@[simp] theorem supportFun_empty (y : F) : supportFun B ∅ y = ⊥ := by simp [supportFun_apply]

/-- Every element of $S$ bounds the support function $\sigma_{B, S}$ from below. -/
theorem le_supportFun {S : Set E} {x : E} (hx : x ∈ S) (y : F) :
    (B x y : EReal) ≤ supportFun B S y := le_biSup (fun z ↦ (B z y : EReal)) hx

/-- Upper-bound characterization of the support function: $\sigma_{B, S}(y) \le a$ if and only
if $B(x, y) \le a$ for all $x \in S$. -/
theorem supportFun_le_iff {S : Set E} {y : F} {a : EReal} :
    supportFun B S y ≤ a ↔ ∀ x ∈ S, (B x y : EReal) ≤ a := iSup₂_le_iff

/-- Monotonicity of the support function with respect to subset inclusion. -/
@[gcongr] theorem supportFun_mono {S T : Set E} (hST : S ⊆ T) :
    supportFun B S ≤ supportFun B T := fun y ↦
  (supportFun_le_iff B).2 fun _ hx ↦ le_supportFun B (hST hx) y

/-- For any nonempty subset $S \subseteq E$, the support function vanishes at $0 \in F$. -/
@[simp] theorem supportFun_zero_right {S : Set E} (hS : S.Nonempty) : supportFun B S 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine le_antisymm ((supportFun_le_iff B).2 fun z _ ↦ ?_) (by simpa using le_supportFun B hx₀ 0)
  rw [map_zero]; exact le_rfl

private lemma coe_inv_mul_coe_mul_ereal {c : ℝ} (hc : 0 < c) (z : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z := by
  induction z with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]

/-- Positive homogeneity of the support function: $\sigma_{B, S}(c y) = c \, \sigma_{B, S}(y)$ for
every $c > 0$. -/
theorem supportFun_smul_pos {c : ℝ} (hc : 0 < c) (S : Set E) (y : F) :
    supportFun B S (c • y) = (c : EReal) * supportFun B S y := by
  have hle : ∀ {d : ℝ}, 0 < d → ∀ w : F,
      supportFun B S (d • w) ≤ (d : EReal) * supportFun B S w := fun hd w ↦
    (supportFun_le_iff B).2 fun x hx ↦ by
      rw [map_smul, smul_eq_mul, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (le_supportFun B hx w) (EReal.coe_nonneg.2 hd.le)
  refine le_antisymm (hle hc y) ?_
  have hinv := hle (inv_pos.2 hc) (c • y)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  rwa [← EReal.coe_mul_le_coe_mul_iff (inv_pos.2 hc), coe_inv_mul_coe_mul_ereal hc]

/-- **Indicator–support conjugation identity**: the Legendre–Fenchel conjugate of the
characteristic indicator $\delta_S$ with respect to $B$ equals the support function
$\sigma_{B, S}$. -/
@[simp] theorem fenchelConjugate_charIndicator (S : Set E) :
    TauCeti.fenchelConjugate B (charIndicator S) = supportFun B S := by
  ext y
  rw [TauCeti.fenchelConjugate_apply, supportFun_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · by_cases hx : x ∈ S
    · rw [charIndicator_of_mem hx, sub_zero]; exact le_biSup (fun z ↦ (B z y : EReal)) hx
    · rw [charIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
  · simpa [charIndicator_of_mem hx] using
      le_iSup (fun z ↦ (B z y : EReal) - charIndicator S z) x

/-- The real epigraph of the support function $\sigma_{B, S}$ is convex in $F \times \mathbb{R}$. -/
theorem convex_epigraph_supportFun (S : Set E) :
    Convex ℝ {p : F × ℝ | supportFun B S p.1 ≤ (p.2 : EReal)} := by
  rw [← fenchelConjugate_charIndicator B S]
  exact TauCeti.convex_epigraph_fenchelConjugate B (charIndicator S)

end SupportFun

section SupportFunBiconjugate

/-- **Indicator–support Fenchel–Moreau duality.** On a locally convex space $E$ where $B$
represents $E^*$, $(\sigma_{B, S})^{\star^\top} = \delta_S$ for every closed convex $S$. -/
theorem fenchelConjugate_flip_supportFun_eq_charIndicator
    {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {S : Set E}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hSconv : Convex ℝ S) (hScl : IsClosed S) :
    TauCeti.fenchelConjugate B.flip (supportFun B S) = charIndicator S := by
  let : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℝ
  rw [← fenchelConjugate_charIndicator B S]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB
    (convex_epigraph_charIndicator_iff.mpr hSconv)
    (lowerSemicontinuous_charIndicator_iff.mpr hScl) (charIndicator_ne_bot S)

/-- **Hilbert-space indicator–support duality.** On a complete real inner product space $G$,
$\sigma_{\langle\cdot,\cdot\rangle, S}^\star = \delta_S$ for every closed convex $S \subseteq G$. -/
theorem fenchelConjugate_innerₗ_supportFun_eq_charIndicator
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {S : Set G}
    (hSconv : Convex ℝ S) (hScl : IsClosed S) :
    TauCeti.fenchelConjugate (innerₗ G) (supportFun (innerₗ G) S) = charIndicator S := by
  rw [← fenchelConjugate_charIndicator (innerₗ G) S]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_charIndicator_iff.mpr hSconv)
    (lowerSemicontinuous_charIndicator_iff.mpr hScl) (charIndicator_ne_bot S)

end SupportFunBiconjugate

section SubdifferentialCharIndicator

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- Normal subdifferential characterization: $y \in \partial_B \delta_S(x) \iff x \in S \land
\forall z \in S,\ B(z - x, y) \le 0$. -/
theorem mem_subdifferential_charIndicator_iff {S : Set E} {x : E} {y : F} :
    y ∈ TauCeti.subdifferential B (charIndicator S) x ↔
      x ∈ S ∧ ∀ z ∈ S, B (z - x) y ≤ 0 := by
  rw [TauCeti.mem_subdifferential_iff]
  by_cases hx : x ∈ S
  · rw [charIndicator_of_mem hx]; simp_rw [zero_add]
    refine ⟨fun h ↦ ⟨hx, fun z hz ↦ ?_⟩,
      fun h ↦ ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩⟩
    · have hz' := h.2.2 z; rwa [charIndicator_of_mem hz, EReal.coe_nonpos] at hz'
    · by_cases hz : z ∈ S
      · rw [charIndicator_of_mem hz, EReal.coe_nonpos]; exact h.2 z hz
      · simp [charIndicator_of_notMem hz]
  · simp [hx]

/-- Outside $S$, the subdifferential of $\delta_S$ is empty. -/
theorem subdifferential_charIndicator_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    TauCeti.subdifferential B (charIndicator S) x = ∅ :=
  TauCeti.subdifferential_eq_empty_of_eq_top B (charIndicator_of_notMem hx)

/-- Unconditional characterization of $0 \in \partial_B(f + \delta_S)(x)$ at $x \in S$ with
finite $f(x)$: $x$ minimizes $f$ on $S$ and $f$ avoids $\bot$ outside $S$. -/
theorem zero_mem_subdifferential_add_charIndicator_iff {S : Set E} {f : E → EReal} {x : E}
    (hx : x ∈ S) (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) :
    (0 : F) ∈ TauCeti.subdifferential B (fun z ↦ f z + charIndicator S z) x ↔
      IsMinOn f S x ∧ ∀ z ∉ S, f z ≠ ⊥ := by
  rw [TauCeti.mem_subdifferential_iff, isMinOn_iff, charIndicator_of_mem hx, add_zero]
  refine ⟨fun h ↦ ⟨fun z hz ↦ ?_, fun z hz hbot ↦ ?_⟩,
    fun ⟨hmin, hbot⟩ ↦ ⟨hx_bot, hx_top, fun z ↦ ?_⟩⟩
  · simpa [charIndicator_of_mem hz] using h.2.2 z
  · have hz' := h.2.2 z
    simp only [map_zero, EReal.coe_zero, add_zero, hbot, EReal.bot_add, le_bot_iff] at hz'
    exact hx_bot hz'
  · simp only [map_zero, EReal.coe_zero, add_zero]
    by_cases hz : z ∈ S
    · simpa [charIndicator_of_mem hz] using hmin z hz
    · rw [charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (hbot z hz)]; exact le_top

/-- **Constrained Fermat optimality rule** for $x \in S$ with finite $f(x)$ and $f > -\infty$
off $S$. -/
theorem isMinOn_iff_zero_mem_subdifferential_add_charIndicator {S : Set E} {f : E → EReal} {x : E}
    (hx : x ∈ S) (hf_bot : ∀ z ∉ S, f z ≠ ⊥) (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) :
    IsMinOn f S x ↔
      (0 : F) ∈ TauCeti.subdifferential B (fun z ↦ f z + charIndicator S z) x := by
  rw [zero_mem_subdifferential_add_charIndicator_iff B hx hx_bot hx_top]
  exact ⟨fun h ↦ ⟨h, hf_bot⟩, fun h ↦ h.1⟩

/-- **Constrained Fermat optimality rule for real-valued objectives.** For $f : E \to \mathbb{R}$
and $x \in S$, $x$ minimizes $f$ on $S$ if and only if $0 \in \partial_B(f + \delta_S)(x)$. -/
theorem isMinOn_coe_iff_zero_mem_subdifferential_add_charIndicator {S : Set E} {f : E → ℝ} {x : E}
    (hx : x ∈ S) :
    IsMinOn f S x ↔
      (0 : F) ∈ TauCeti.subdifferential B (fun z ↦ (f z : EReal) + charIndicator S z) x := by
  have hcast : IsMinOn f S x ↔ IsMinOn (fun z ↦ (f z : EReal)) S x := by simp [isMinOn_iff]
  rw [hcast]
  exact isMinOn_iff_zero_mem_subdifferential_add_charIndicator B hx
    (fun _ _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

end SubdifferentialCharIndicator

/-- Counterexample showing the necessity of `∀ z ∉ S, f z ≠ ⊥` in
`isMinOn_iff_zero_mem_subdifferential_add_charIndicator`. -/
theorem exists_isMinOn_not_zero_mem_subdifferential_add_charIndicator :
    ∃ (S : Set ℝ) (f : ℝ → EReal) (x : ℝ),
      x ∈ S ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsMinOn f S x ∧
        (0 : ℝ) ∉ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
          (fun z ↦ f z + charIndicator S z) x := by
  classical
  refine ⟨{0}, fun z ↦ if z = 0 then 0 else ⊥, 0, Set.mem_singleton 0, by simp, by simp, ?_, ?_⟩
  · rw [isMinOn_iff]; intro z hz; rw [Set.mem_singleton_iff.1 hz]
  · rw [zero_mem_subdifferential_add_charIndicator_iff (LinearMap.mul ℝ ℝ) (Set.mem_singleton 0)
      (by simp) (by simp)]
    rintro ⟨-, hbot⟩; exact hbot 1 (by simp) (by simp)

/-! ### Infimal convolution and exact attainment -/

section InfConvAlgebra

variable {E : Type*} [AddCommGroup E]

/-- The infimal convolution $(f \mathbin{\square} g)(x) := \inf_{z \in E} (f(z) + g(x - z))$ of two
extended-real functions $f, g : E \to \overline{\mathbb{R}}$ on an additive commutative group. -/
noncomputable def infConv (f g : E → EReal) (x : E) : EReal := ⨅ z : E, (f z + g (x - z))

/-- Definitional unfolding of `VariationalAnalysis.infConv`. -/
theorem infConv_def (f g : E → EReal) : infConv f g = fun x ↦ ⨅ z : E, (f z + g (x - z)) := (rfl)

/-- Pointwise evaluation formula for `VariationalAnalysis.infConv`. -/
theorem infConv_apply (f g : E → EReal) (x : E) :
    infConv f g x = ⨅ z : E, (f z + g (x - z)) := (rfl)

/-- Exactness of the infimal convolution $f \mathbin{\square} g$ at $x$ via $z$: both $f(z)$ and
$g(x - z)$ are finite real numbers and $(f \mathbin{\square} g)(x) = f(z) + g(x - z)$. -/
def IsInfConvExactAt (f g : E → EReal) (x z : E) : Prop :=
  f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ g (x - z) ≠ ⊥ ∧ g (x - z) ≠ ⊤ ∧ infConv f g x = f z + g (x - z)

/-- Definitional equality for `VariationalAnalysis.IsInfConvExactAt`. -/
theorem isInfConvExactAt_def (f g : E → EReal) (x z : E) :
    IsInfConvExactAt f g x z =
      (f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ g (x - z) ≠ ⊥ ∧ g (x - z) ≠ ⊤ ∧ infConv f g x = f z + g (x - z)) := (rfl)

/-- Logical characterization of `VariationalAnalysis.IsInfConvExactAt`. -/
@[simp, grind =] theorem isInfConvExactAt_iff {f g : E → EReal} {x z : E} :
    IsInfConvExactAt f g x z ↔
      f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ g (x - z) ≠ ⊥ ∧ g (x - z) ≠ ⊤ ∧ infConv f g x = f z + g (x - z) :=
  Iff.rfl

/-- Every decomposition $z + (x - z) = x$ bounds $(f \mathbin{\square} g)(x)$ from above. -/
theorem infConv_le_add (f g : E → EReal) (x z : E) : infConv f g x ≤ f z + g (x - z) :=
  iInf_le (fun w ↦ f w + g (x - w)) z

/-- Lower-bound characterization of the infimal convolution at a point. -/
theorem le_infConv_iff {f g : E → EReal} {x : E} {a : EReal} :
    a ≤ infConv f g x ↔ ∀ z, a ≤ f z + g (x - z) :=
  le_iInf_iff

/-- Infimal convolution is commutative: $f \mathbin{\square} g = g \mathbin{\square} f$. -/
theorem infConv_comm (f g : E → EReal) : infConv f g = infConv g f := by
  ext x
  rw [infConv_apply, infConv_apply, ← (Equiv.subLeft x).iInf_comp]
  exact iInf_congr fun z ↦ by simp [Equiv.subLeft_apply, add_comm]

/-- Pointwise monotonicity of infimal convolution in both arguments. -/
@[gcongr] theorem infConv_mono {f f₁ g g₁ : E → EReal} (hf : f ≤ f₁) (hg : g ≤ g₁) :
    infConv f g ≤ infConv f₁ g₁ := fun x ↦
  iInf_mono fun z ↦ add_le_add (hf z) (hg (x - z))

/-- Right identity law for infimal convolution: if $f$ never takes $-\infty$, then
$f \mathbin{\square} \delta_{\{0\}} = f$. -/
theorem infConv_charIndicator_zero {f : E → EReal} (hf : ∀ z, f z ≠ ⊥) :
    infConv f (charIndicator ({0} : Set E)) = f := by
  ext x
  refine le_antisymm (by simpa using infConv_le_add f (charIndicator ({0} : Set E)) x x)
    (le_infConv_iff.2 fun z ↦ ?_)
  by_cases hz : z = x
  · subst hz; simp
  · have hsub : x - z ∉ ({0} : Set E) := by simp [sub_eq_zero, Ne.symm hz]
    rw [charIndicator_of_notMem hsub, EReal.add_top_of_ne_bot (hf z)]; exact le_top

/-- Left identity law for infimal convolution: if $f$ never takes $-\infty$, then
$\delta_{\{0\}} \mathbin{\square} f = f$. -/
theorem charIndicator_zero_infConv {f : E → EReal} (hf : ∀ z, f z ≠ ⊥) :
    infConv (charIndicator ({0} : Set E)) f = f := by
  rw [infConv_comm, infConv_charIndicator_zero hf]

private lemma iInf_add_of_ne_bot {ι : Type*} {a : ι → EReal} {b : EReal}
    (ha : ∀ i, a i ≠ ⊥) (hb : b ≠ ⊥) (hno_collision : (⨅ i, a i) ≠ ⊥ ∨ b ≠ ⊤) :
    (⨅ i, a i) + b = ⨅ i, (a i + b) := by
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · rcases hno_collision with hinf | hb_top
    · rw [EReal.add_top_of_ne_bot hinf]
      have htop : ∀ i, a i + ⊤ = ⊤ := fun i ↦ EReal.add_top_of_ne_bot (ha i)
      simp [htop]
    · exact absurd rfl hb_top
  · obtain ⟨r, rfl⟩ := exists_coe_eq hb hb_top
    simpa [sub_eq_add_neg] using (EReal.iInf_sub_coe a (-r)).symm

private lemma add_iInf_of_ne_bot {ι : Type*} {a : EReal} {b : ι → EReal}
    (ha : a ≠ ⊥) (hb : ∀ i, b i ≠ ⊥) (hno_collision : (⨅ i, b i) ≠ ⊥ ∨ a ≠ ⊤) :
    a + (⨅ i, b i) = ⨅ i, (a + b i) := by
  rw [add_comm, iInf_add_of_ne_bot hb ha hno_collision]
  exact iInf_congr fun i ↦ add_comm (b i) a

private lemma infConv_assoc_aux {f g h : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (hh : ∀ z, h z ≠ ⊥)
    (hlhs : ∀ x u, infConv f g u ≠ ⊥ ∨ h (x - u) ≠ ⊤)
    (hrhs : ∀ x z, infConv g h (x - z) ≠ ⊥ ∨ f z ≠ ⊤) :
    infConv (infConv f g) h = infConv f (infConv g h) := by
  ext x; simp only [infConv_apply]
  have h1 : (⨅ u, ((⨅ z, (f z + g (u - z))) + h (x - u))) =
      ⨅ u, ⨅ z, (f z + g (u - z) + h (x - u)) :=
    iInf_congr fun u ↦ iInf_add_of_ne_bot
      (fun z ↦ EReal.add_ne_bot_iff.2 ⟨hf z, hg (u - z)⟩) (hh (x - u)) (hlhs x u)
  have h2 : (⨅ z, (f z + ⨅ w, (g w + h (x - z - w)))) =
      ⨅ z, ⨅ w, (f z + (g w + h (x - z - w))) :=
    iInf_congr fun z ↦ add_iInf_of_ne_bot (hf z)
      (fun w ↦ EReal.add_ne_bot_iff.2 ⟨hg w, hh (x - z - w)⟩) (hrhs x z)
  rw [h1, h2, iInf_comm]
  refine iInf_congr fun z ↦ ?_
  rw [← (Equiv.addRight z).iInf_comp]
  refine iInf_congr fun w ↦ ?_
  change (f z + g (w + z - z)) + h (x - (w + z)) = f z + (g w + h (x - z - w))
  have hsub : x - (w + z) = x - z - w := by abel
  rw [add_sub_cancel_right, hsub, add_assoc]

/-- **Associativity of infimal convolution.** When $f, g, h$ and the intermediate convolutions
$f \mathbin{\square} g$ and $g \mathbin{\square} h$ never take $-\infty$,
$(f \mathbin{\square} g) \mathbin{\square} h = f \mathbin{\square} (g \mathbin{\square} h)$. -/
theorem infConv_assoc {f g h : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (hh : ∀ z, h z ≠ ⊥)
    (hfg : ∀ u, infConv f g u ≠ ⊥) (hgh : ∀ v, infConv g h v ≠ ⊥) :
    infConv (infConv f g) h = infConv f (infConv g h) :=
  infConv_assoc_aux hf hg hh (fun _ u ↦ .inl (hfg u)) (fun x z ↦ .inl (hgh (x - z)))

private lemma infConv_ne_bot_of_coe_le {f g : E → EReal} {c₁ c₂ : ℝ}
    (hc₁ : ∀ z, (c₁ : EReal) ≤ f z) (hc₂ : ∀ z, (c₂ : EReal) ≤ g z) (u : E) :
    infConv f g u ≠ ⊥ := fun hbot ↦ by
  have hle : ((c₁ + c₂ : ℝ) : EReal) ≤ infConv f g u :=
    le_infConv_iff.2 fun z ↦ EReal.coe_add c₁ c₂ ▸ add_le_add (hc₁ z) (hc₂ (u - z))
  exact EReal.coe_ne_bot (c₁ + c₂) (le_bot_iff.1 (hle.trans_eq hbot))

/-- Associativity of infimal convolution for functions bounded below by real constants. -/
theorem infConv_assoc_of_bddBelow {f g h : E → EReal}
    (hf : ∃ c : ℝ, ∀ z, (c : EReal) ≤ f z) (hg : ∃ c : ℝ, ∀ z, (c : EReal) ≤ g z)
    (hh : ∃ c : ℝ, ∀ z, (c : EReal) ≤ h z) :
    infConv (infConv f g) h = infConv f (infConv g h) := by
  rcases hf with ⟨c₁, hc₁⟩; rcases hg with ⟨c₂, hc₂⟩; rcases hh with ⟨c₃, hc₃⟩
  exact infConv_assoc
    (fun z hb ↦ EReal.coe_ne_bot c₁ (le_bot_iff.1 ((hc₁ z).trans_eq hb)))
    (fun z hb ↦ EReal.coe_ne_bot c₂ (le_bot_iff.1 ((hc₂ z).trans_eq hb)))
    (fun z hb ↦ EReal.coe_ne_bot c₃ (le_bot_iff.1 ((hc₃ z).trans_eq hb)))
    (infConv_ne_bot_of_coe_le hc₁ hc₂) (infConv_ne_bot_of_coe_le hc₂ hc₃)

/-- Associativity of infimal convolution for nonnegative extended-real functions. -/
theorem infConv_assoc_of_nonneg {f g h : E → EReal}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hh : ∀ z, 0 ≤ h z) :
    infConv (infConv f g) h = infConv f (infConv g h) :=
  infConv_assoc_of_bddBelow ⟨0, hf⟩ ⟨0, hg⟩ ⟨0, hh⟩

/-- Associativity of infimal convolution when $f, g, h > -\infty$ and $f, h < +\infty$. -/
theorem infConv_assoc_of_ne_top {f g h : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (hh : ∀ z, h z ≠ ⊥)
    (hf_top : ∀ z, f z ≠ ⊤) (hh_top : ∀ z, h z ≠ ⊤) :
    infConv (infConv f g) h = infConv f (infConv g h) :=
  infConv_assoc_aux hf hg hh (fun x u ↦ .inr (hh_top (x - u))) (fun _ z ↦ .inr (hf_top z))

/-- Infimal convolution of characteristic indicators recovers the indicator of the Minkowski sum:
$\delta_S \mathbin{\square} \delta_T = \delta_{S + T}$. -/
theorem infConv_charIndicator_eq (S T : Set E) :
    infConv (charIndicator S) (charIndicator T) = charIndicator (S + T) := by
  ext x
  by_cases hx : x ∈ S + T
  · rw [charIndicator_of_mem hx]
    rcases Set.mem_add.1 hx with ⟨s, hs, t, ht, rfl⟩
    refine le_antisymm ?_ (le_infConv_iff.2 fun z ↦ add_nonneg (charIndicator_nonneg S z)
      (charIndicator_nonneg T (s + t - z)))
    simpa [charIndicator_of_mem hs, charIndicator_of_mem ht] using
      infConv_le_add (charIndicator S) (charIndicator T) (s + t) s
  · rw [charIndicator_of_notMem hx, infConv_apply]
    refine eq_top_iff.2 (le_iInf fun z ↦ ?_)
    by_cases hzS : z ∈ S
    · have hzT : x - z ∉ T := fun hzT ↦
        hx (Set.mem_add.2 ⟨z, hzS, x - z, hzT, add_sub_cancel z x⟩)
      simp [charIndicator_of_mem hzS, charIndicator_of_notMem hzT]
    · simp [charIndicator_of_notMem hzS]

end InfConvAlgebra

/-- Counterexample showing that avoiding $\bot$ pointwise does not imply associativity of `infConv`
under `EReal` addition ($\bot + \top = \bot$). -/
theorem exists_infConv_not_assoc :
    ∃ f g h : ℝ → EReal,
      (∀ z, f z ≠ ⊥) ∧ (∀ z, g z ≠ ⊥) ∧ (∀ z, h z ≠ ⊥) ∧
        infConv (infConv f g) h ≠ infConv f (infConv g h) := by
  refine ⟨fun z ↦ (z : EReal), fun _ ↦ 0, fun _ ↦ ⊤, fun z ↦ EReal.coe_ne_bot z,
    fun _ ↦ EReal.coe_ne_bot 0, fun _ ↦ top_ne_bot, fun heq ↦ ?_⟩
  have hfg : ∀ u : ℝ, infConv (fun z : ℝ ↦ (z : EReal)) (fun _ ↦ 0) u = ⊥ := fun u ↦ by
    by_contra hne_bot
    have hle0 : infConv (fun z : ℝ ↦ (z : EReal)) (fun _ ↦ 0) u ≤ 0 := by
      simpa using infConv_le_add (fun z : ℝ ↦ (z : EReal)) (fun _ ↦ 0) u 0
    obtain ⟨r, hr⟩ := exists_coe_eq hne_bot (ne_top_of_le_ne_top (EReal.coe_ne_top 0) hle0)
    have hlt := infConv_le_add (fun z : ℝ ↦ (z : EReal)) (fun _ ↦ 0) u (r - 1)
    rw [← hr, add_zero, EReal.coe_le_coe_iff] at hlt
    linarith
  have h0 := congrFun heq 0
  have hlhs : infConv (infConv (fun z : ℝ ↦ (z : EReal)) (fun _ ↦ 0)) (fun _ ↦ ⊤) 0 = ⊥ := by
    rw [infConv_apply]; simp_rw [hfg, EReal.bot_add]; exact iInf_const
  have hgh : ∀ v : ℝ, infConv (fun _ : ℝ ↦ (0 : EReal)) (fun _ ↦ ⊤) v = ⊤ := fun _ ↦ by
    simp [infConv_apply]
  have hrhs : infConv (fun z : ℝ ↦ (z : EReal))
      (infConv (fun _ : ℝ ↦ (0 : EReal)) (fun _ ↦ ⊤)) 0 = ⊤ := by
    rw [infConv_apply]; simp_rw [hgh]; simp
  exact bot_ne_top (hlhs ▸ hrhs ▸ h0)

/-! ### Convexity, Rockafellar–Moreau conjugation, and exact subdifferentials -/

section InfConvConvexAndDuality

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

private lemma ne_top_of_add_lt_coe {u v : EReal} {c : ℝ}
    (hu : u ≠ ⊥) (hv : v ≠ ⊥) (hlt : u + v < (c : EReal)) : u ≠ ⊤ ∧ v ≠ ⊤ := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [ht, EReal.top_add_of_ne_bot hv] at hlt; exact EReal.coe_ne_top c (top_le_iff.1 hlt.le)
  · rw [ht, EReal.add_top_of_ne_bot hu] at hlt; exact EReal.coe_ne_top c (top_le_iff.1 hlt.le)

/-- **Preservation of epigraphical convexity**: if $f, g > -\infty$ have convex real epigraphs, so
does $f \mathbin{\square} g$. -/
theorem convex_epigraph_infConv {f g : E → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | infConv f g p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hx₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simpa using hx₁
  have hstep : ∀ {ε : ℝ}, 0 < ε →
      infConv f g (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨z₁, hz₁⟩ := iInf_lt_iff.1
      (hx₁.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₁ hε)))
    obtain ⟨z₂, hz₂⟩ := iInf_lt_iff.1
      (hx₂.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₂ hε)))
    obtain ⟨hfz₁, hgz₁⟩ := ne_top_of_add_lt_coe (hf_bot z₁) (hg_bot (x₁ - z₁)) hz₁
    obtain ⟨hfz₂, hgz₂⟩ := ne_top_of_add_lt_coe (hf_bot z₂) (hg_bot (x₂ - z₂)) hz₂
    have hr₁ : (f z₁).toReal + (g (x₁ - z₁)).toReal < r₁ + ε := by
      rwa [← EReal.coe_toReal hfz₁ (hf_bot z₁), ← EReal.coe_toReal hgz₁ (hg_bot (x₁ - z₁)),
        ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz₁
    have hr₂ : (f z₂).toReal + (g (x₂ - z₂)).toReal < r₂ + ε := by
      rwa [← EReal.coe_toReal hfz₂ (hf_bot z₂), ← EReal.coe_toReal hgz₂ (hg_bot (x₂ - z₂)),
        ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz₂
    have hsub : a • x₁ + b • x₂ - (a • z₁ + b • z₂) = a • (x₁ - z₁) + b • (x₂ - z₂) := by
      simp only [smul_sub]; abel
    refine (infConv_le_add f g (a • x₁ + b • x₂) (a • z₁ + b • z₂)).trans ?_
    rw [hsub]
    refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hf_conv hfz₁ hfz₂ ha hb hab)
      (TauCeti.le_coe_of_convex_epigraph hg_conv hgz₁ hgz₂ ha hb hab)).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hcomb : a * (r₁ + ε) + b * (r₂ + ε) = a * r₁ + b * r₂ + ε := by
      linear_combination ε * hab
    linarith [mul_lt_mul_of_pos_left hr₁ ha_pos, mul_lt_mul_of_pos_left hr₂ hb_pos]
  have hne_top : infConv f g (a • x₁ + b • x₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hstep zero_lt_one)
  rcases eq_or_ne (infConv f g (a • x₁ + b • x₂)) ⊥ with hbot | hne_bot
  · rw [hbot]; exact bot_le
  obtain ⟨t, ht⟩ := exists_coe_eq hne_bot hne_top
  rw [← ht, EReal.coe_le_coe_iff]
  by_contra! hgt
  have hmid := hstep (show 0 < (t - (a * r₁ + b * r₂)) / 2 by linarith)
  rw [← ht, EReal.coe_le_coe_iff] at hmid
  linarith

private lemma pairing_add_sub (x z : E) (y : F) : B x y = B z y + B (x - z) y := by
  rw [← add_sub_cancel z x, map_add, LinearMap.add_apply, add_sub_cancel_left]

/-- **Rockafellar–Moreau conjugation of infimal convolution** (pointwise form):
$(f \mathbin{\square} g)^\star(y) = f^\star(y) + g^\star(y)$ when $f, g > -\infty$. -/
theorem fenchelConjugate_infConv_apply {f g : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) (y : F) :
    TauCeti.fenchelConjugate B (infConv f g) y =
      TauCeti.fenchelConjugate B f y + TauCeti.fenchelConjugate B g y := by
  refine le_antisymm (TauCeti.fenchelConjugate_le B fun x ↦ ?_) ?_
  · rw [EReal.coe_sub_le_comm, le_infConv_iff]
    intro z; rw [EReal.coe_sub_le_comm]
    rcases eq_or_ne (f z) ⊤ with hfz | hfz
    · rw [hfz, EReal.top_add_of_ne_bot (hg (x - z)), EReal.sub_top]; exact bot_le
    rcases eq_or_ne (g (x - z)) ⊤ with hgz | hgz
    · rw [hgz, EReal.add_top_of_ne_bot (hf z), EReal.sub_top]; exact bot_le
    obtain ⟨r, hr⟩ := exists_coe_eq (hf z) hfz
    obtain ⟨s, hs⟩ := exists_coe_eq (hg (x - z)) hgz
    have hBxy := pairing_add_sub B x z y
    have hsplit : (B x y : EReal) - (f z + g (x - z)) =
        ((B z y : EReal) - f z) + ((B (x - z) y : EReal) - g (x - z)) := by
      rw [← hr, ← hs, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
        ← EReal.coe_add]; congr 1; linarith
    rw [hsplit]
    exact add_le_add (TauCeti.sub_le_fenchelConjugate B f z y)
      (TauCeti.sub_le_fenchelConjugate B g (x - z) y)
  · by_cases hf_top : ∀ z, f z = ⊤
    · rw [(TauCeti.fenchelConjugate_eq_bot_iff B).2 hf_top, EReal.bot_add]; exact bot_le
    by_cases hg_top : ∀ w, g w = ⊤
    · rw [(TauCeti.fenchelConjugate_eq_bot_iff B).2 hg_top, EReal.add_bot]; exact bot_le
    obtain ⟨z₀, hz₀⟩ := not_forall.1 hf_top
    obtain ⟨w₀, hw₀⟩ := not_forall.1 hg_top
    set L := TauCeti.fenchelConjugate B (infConv f g) y
    have hpair : ∀ z, f z ≠ ⊤ →
        ((B z y : EReal) - f z) + TauCeti.fenchelConjugate B g y ≤ L := by
      intro z hfz
      obtain ⟨r, hr⟩ := exists_coe_eq (hf z) hfz
      set a : ℝ := B z y - r
      have ha_eq : (a : EReal) = (B z y : EReal) - f z := by rw [← hr, EReal.coe_sub]
      rw [← ha_eq, add_comm]
      refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot a))
        (.inl (EReal.coe_ne_top a))).1 (TauCeti.fenchelConjugate_le B fun w ↦ ?_)
      refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot a))
        (.inl (EReal.coe_ne_top a))).2 ?_
      rcases eq_or_ne (g w) ⊤ with hgw | hgw
      · rw [hgw, EReal.sub_top, EReal.bot_add]; exact bot_le
      obtain ⟨s, hs⟩ := exists_coe_eq (hg w) hgw
      have hBzw : B (z + w) y = B z y + B w y := by rw [map_add, LinearMap.add_apply]
      have hterm : ((B w y : EReal) - g w) + (a : EReal) =
          (B (z + w) y : EReal) - (f z + g ((z + w) - z)) := by
        rw [add_sub_cancel_left, ← hr, ← hs, ← EReal.coe_sub, ← EReal.coe_add,
          ← EReal.coe_add, ← EReal.coe_sub]; congr 1; linarith
      rw [hterm]
      exact (EReal.sub_le_sub le_rfl (infConv_le_add f g (z + w) z)).trans
        (TauCeti.sub_le_fenchelConjugate B (infConv f g) (z + w) y)
    rcases eq_or_ne (TauCeti.fenchelConjugate B g y) ⊤ with hg_conj_top | hg_conj_top
    · obtain ⟨r, hr⟩ := exists_coe_eq (hf z₀) hz₀
      have hz₀_coe : (B z₀ y : EReal) - f z₀ ≠ ⊥ := by
        rw [← hr, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
      have h₀ := hpair z₀ hz₀; rw [hg_conj_top, EReal.add_top_of_ne_bot hz₀_coe] at h₀
      exact le_top.trans h₀
    · obtain ⟨c, hc⟩ := exists_coe_eq (TauCeti.fenchelConjugate_ne_bot B hw₀ y) hg_conj_top
      rw [← hc]
      refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c))
        (.inl (EReal.coe_ne_top c))).1 (TauCeti.fenchelConjugate_le B fun z ↦ ?_)
      refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c))
        (.inl (EReal.coe_ne_top c))).2 ?_
      rcases eq_or_ne (f z) ⊤ with hfz | hfz
      · rw [hfz, EReal.sub_top, EReal.bot_add]; exact bot_le
      · rw [hc]; exact hpair z hfz

/-- **Rockafellar–Moreau conjugation of infimal convolution** (function-equality form):
$(f \mathbin{\square} g)^\star = f^\star + g^\star$ whenever $f$ and $g$ never take $-\infty$. -/
theorem fenchelConjugate_infConv {f g : E → EReal}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥) :
    TauCeti.fenchelConjugate B (infConv f g) =
      TauCeti.fenchelConjugate B f + TauCeti.fenchelConjugate B g :=
  funext (fenchelConjugate_infConv_apply B hf hg)

/-- If $f^\star(y) < +\infty$ and $g^\star(y) < +\infty$ at a common dual vector $y \in F$, then
$f \mathbin{\square} g$ never takes the value $-\infty$. -/
theorem infConv_ne_bot_of_fenchelConjugate_ne_top {f g : E → EReal} {y : F}
    (hyf : TauCeti.fenchelConjugate B f y ≠ ⊤)
    (hyg : TauCeti.fenchelConjugate B g y ≠ ⊤) (x : E) :
    infConv f g x ≠ ⊥ := by
  have hf : ∀ w, f w ≠ ⊥ := fun _ hz ↦ hyf (TauCeti.fenchelConjugate_eq_top_of_eq_bot B hz y)
  have hg : ∀ w, g w ≠ ⊥ := fun _ hz ↦ hyg (TauCeti.fenchelConjugate_eq_top_of_eq_bot B hz y)
  intro hx
  have htop := TauCeti.fenchelConjugate_eq_top_of_eq_bot B hx y
  rw [fenchelConjugate_infConv_apply B hf hg y] at htop
  exact EReal.add_ne_top hyf hyg htop

/-- Associativity of infimal convolution when $f^\star(y), g^\star(y), h^\star(y) < +\infty$ at a
common dual vector $y \in F$. -/
theorem infConv_assoc_of_fenchelConjugate_ne_top {f g h : E → EReal} {y : F}
    (hyf : TauCeti.fenchelConjugate B f y ≠ ⊤)
    (hyg : TauCeti.fenchelConjugate B g y ≠ ⊤)
    (hyh : TauCeti.fenchelConjugate B h y ≠ ⊤) :
    infConv (infConv f g) h = infConv f (infConv g h) :=
  infConv_assoc
    (fun _ hz ↦ hyf (TauCeti.fenchelConjugate_eq_top_of_eq_bot B hz y))
    (fun _ hz ↦ hyg (TauCeti.fenchelConjugate_eq_top_of_eq_bot B hz y))
    (fun _ hz ↦ hyh (TauCeti.fenchelConjugate_eq_top_of_eq_bot B hz y))
    (infConv_ne_bot_of_fenchelConjugate_ne_top B hyf hyg)
    (infConv_ne_bot_of_fenchelConjugate_ne_top B hyg hyh)

/-- **Subdifferential of an exact infimal convolution**: $\partial_B(f \mathbin{\square} g)(x) =
\partial_B f(z) \cap \partial_B g(x - z)$ when exact at $x$ via $z$. -/
theorem subdifferential_infConv_eq_inter {f g : E → EReal} {x z : E}
    (hf : ∀ w, f w ≠ ⊥) (hg : ∀ w, g w ≠ ⊥) (hex : IsInfConvExactAt f g x z) :
    TauCeti.subdifferential B (infConv f g) x =
      TauCeti.subdifferential B f z ∩ TauCeti.subdifferential B g (x - z) := by
  rcases hex with ⟨hfz_bot, hfz_top, hgw_bot, hgw_top, hconv⟩
  ext y
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, Set.mem_inter_iff,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    fenchelConjugate_infConv_apply B hf hg y, hconv]
  have hBxy := pairing_add_sub B x z y
  have hrearr : f z + g (x - z) +
      (TauCeti.fenchelConjugate B f y + TauCeti.fenchelConjugate B g y) =
        (f z + TauCeti.fenchelConjugate B f y) +
          (g (x - z) + TauCeti.fenchelConjugate B g y) := by abel
  constructor
  · intro heq
    have hf_conj_bot := TauCeti.fenchelConjugate_ne_bot B hfz_top y
    have hg_conj_bot := TauCeti.fenchelConjugate_ne_bot B hgw_top y
    rw [hrearr] at heq
    have hf_conj_top : TauCeti.fenchelConjugate B f y ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot hfz_bot,
        EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hgw_bot, hg_conj_bot⟩)] at heq
      exact EReal.coe_ne_top _ heq.symm
    have hg_conj_top : TauCeti.fenchelConjugate B g y ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot hgw_bot,
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hfz_bot, hf_conj_bot⟩)] at heq
      exact EReal.coe_ne_top _ heq.symm
    obtain ⟨r₁, hr₁⟩ := exists_coe_eq hfz_bot hfz_top
    obtain ⟨r₂, hr₂⟩ := exists_coe_eq hgw_bot hgw_top
    obtain ⟨s₁, hs₁⟩ := exists_coe_eq hf_conj_bot hf_conj_top
    obtain ⟨s₂, hs₂⟩ := exists_coe_eq hg_conj_bot hg_conj_top
    have hfy₁ := TauCeti.le_add_fenchelConjugate B hfz_bot hf_conj_bot
    have hfy₂ := TauCeti.le_add_fenchelConjugate B hgw_bot hg_conj_bot
    rw [← hr₁, ← hs₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy₁
    rw [← hr₂, ← hs₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy₂
    rw [← hr₁, ← hr₂, ← hs₁, ← hs₂, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, hBxy] at heq
    exact ⟨by rw [← hr₁, ← hs₁, ← EReal.coe_add, EReal.coe_eq_coe_iff]; linarith,
      by rw [← hr₂, ← hs₂, ← EReal.coe_add, EReal.coe_eq_coe_iff]; linarith⟩
  · rintro ⟨heq₁, heq₂⟩
    rw [hrearr, heq₁, heq₂, ← EReal.coe_add, hBxy]

end InfConvConvexAndDuality

/-! ### Huber regularization and non-exactness witnesses -/

section HuberAndWitnesses

/-- The Huber loss function $h_\gamma : \mathbb{R} \to \mathbb{R}$ with parameter $\gamma$:
$\frac{x^2}{2\gamma}$ for $|x| \le \gamma$ and $|x| - \frac{\gamma}{2}$ for $|x| > \gamma$. -/
noncomputable def huberLoss (γ x : ℝ) : ℝ :=
  if |x| ≤ γ then x ^ 2 / (2 * γ) else |x| - γ / 2

/-- Definitional unfolding of `VariationalAnalysis.huberLoss`. -/
theorem huberLoss_def (γ x : ℝ) :
    huberLoss γ x = if |x| ≤ γ then x ^ 2 / (2 * γ) else |x| - γ / 2 := (rfl)

/-- Quadratic-regime formula for the Huber loss when $|x| \le \gamma$. -/
@[simp, grind =] theorem huberLoss_of_abs_le {γ x : ℝ} (h : |x| ≤ γ) :
    huberLoss γ x = x ^ 2 / (2 * γ) := by simp [huberLoss, h]

/-- Linear-regime formula for the Huber loss when $|x| > \gamma$. -/
theorem huberLoss_of_lt_abs {γ x : ℝ} (h : γ < |x|) : huberLoss γ x = |x| - γ / 2 := by
  simp [huberLoss, not_le.2 h]

/-- Evenness of the Huber loss: $h_\gamma(-x) = h_\gamma(x)$. -/
@[simp] theorem huberLoss_neg (γ x : ℝ) : huberLoss γ (-x) = huberLoss γ x := by simp [huberLoss]

/-- The unique minimizer attaining the Huber infimal convolution at $(\gamma, x)$. -/
noncomputable def huberMinimizer (γ x : ℝ) : ℝ :=
  if |x| ≤ γ then 0 else if 0 ≤ x then x - γ else x + γ

/-- Definitional unfolding of `VariationalAnalysis.huberMinimizer`. -/
theorem huberMinimizer_def (γ x : ℝ) :
    huberMinimizer γ x = if |x| ≤ γ then 0 else if 0 ≤ x then x - γ else x + γ := (rfl)

/-- In the quadratic regime $|x| \le \gamma$, the Huber minimizer vanishes. -/
@[simp, grind =] theorem huberMinimizer_of_abs_le {γ x : ℝ} (h : |x| ≤ γ) :
    huberMinimizer γ x = 0 := by simp [huberMinimizer, h]

private lemma huberLoss_le_and_eq_of_nonneg {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 ≤ x) (z : ℝ) :
    huberLoss γ x ≤ |z| + (x - z) ^ 2 / (2 * γ) ∧
      (|z| + (x - z) ^ 2 / (2 * γ) = huberLoss γ x ↔ z = huberMinimizer γ x) := by
  have h2γ : (0 : ℝ) < 2 * γ := by positivity
  by_cases hle : |x| ≤ γ
  · rw [huberLoss_of_abs_le hle, huberMinimizer_of_abs_le hle]
    have hxz : x * z ≤ γ * |z| :=
      (le_abs_self (x * z)).trans <| (abs_mul x z).le.trans
        (mul_le_mul_of_nonneg_right hle (abs_nonneg z))
    have hident : |z| + (x - z) ^ 2 / (2 * γ) - x ^ 2 / (2 * γ) =
        (z ^ 2 + 2 * (γ * |z| - x * z)) / (2 * γ) := by field_simp [h2γ.ne']; ring
    have hnum : 0 ≤ z ^ 2 + 2 * (γ * |z| - x * z) := by nlinarith [sq_nonneg z]
    refine ⟨by linarith [div_nonneg hnum h2γ.le], ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩⟩
    have hd : (z ^ 2 + 2 * (γ * |z| - x * z)) / (2 * γ) = 0 := by linarith
    have hzero := (div_eq_zero_iff.1 hd).resolve_right h2γ.ne'
    exact sq_eq_zero_iff.1 (by nlinarith [sq_nonneg z])
  · have hgt : γ < |x| := lt_of_not_ge hle
    have hxγ : γ < x := by rwa [abs_of_nonneg hx0] at hgt
    have hmin_eq : huberMinimizer γ x = x - γ := by simp [huberMinimizer, hle, hx0]
    rw [huberLoss_of_lt_abs hgt, hmin_eq, abs_of_nonneg hx0]
    have hident : |z| + (x - z) ^ 2 / (2 * γ) - (x - γ / 2) =
        (|z| - z) + (z - (x - γ)) ^ 2 / (2 * γ) := by field_simp [h2γ.ne']; ring
    have hterm1 : 0 ≤ |z| - z := sub_nonneg.2 (le_abs_self z)
    have hterm2 : 0 ≤ (z - (x - γ)) ^ 2 / (2 * γ) := div_nonneg (sq_nonneg _) h2γ.le
    refine ⟨by linarith, ⟨fun heq ↦ ?_, ?_⟩⟩
    · have hsq0 : (z - (x - γ)) ^ 2 / (2 * γ) = 0 := by linarith
      linarith [sq_eq_zero_iff.1 ((div_eq_zero_iff.1 hsq0).resolve_right h2γ.ne')]
    · rintro rfl; rw [abs_of_nonneg (by linarith : 0 ≤ x - γ)]; field_simp [h2γ.ne']; ring

private lemma huberLoss_le_and_eq_iff {γ : ℝ} (hγ : 0 < γ) (x z : ℝ) :
    huberLoss γ x ≤ |z| + (x - z) ^ 2 / (2 * γ) ∧
      (|z| + (x - z) ^ 2 / (2 * γ) = huberLoss γ x ↔ z = huberMinimizer γ x) := by
  rcases le_or_gt 0 x with hx0 | hx_neg
  · exact huberLoss_le_and_eq_of_nonneg hγ hx0 z
  · have hsym := huberLoss_le_and_eq_of_nonneg hγ (neg_nonneg.2 hx_neg.le) (-z)
    have hmin_neg : huberMinimizer γ (-x) = -huberMinimizer γ x := by
      by_cases hle : |x| ≤ γ; · simp [huberMinimizer, hle]
      simp [huberMinimizer, hle, neg_nonneg.2 hx_neg.le, not_le.2 hx_neg]; ring
    have hsq : (-x - -z) ^ 2 = (x - z) ^ 2 := by ring
    rwa [huberLoss_neg, abs_neg, hsq, hmin_neg, neg_inj] at hsym

/-- **Huber loss as an infimal convolution**: for $\gamma > 0$, the infimal convolution of
$t \mapsto |t|$ and $t \mapsto \frac{t^2}{2\gamma}$ on $\mathbb{R}$ equals `huberLoss γ`. -/
theorem infConv_abs_sq_div_eq_huberLoss {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    infConv (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x =
      (huberLoss γ x : EReal) := by
  refine le_antisymm ?_ (le_infConv_iff.2 fun z ↦ ?_)
  · have hmin := (huberLoss_le_and_eq_iff hγ x (huberMinimizer γ x)).2.2 rfl
    refine (infConv_le_add (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x (huberMinimizer γ x)).trans ?_
    rw [← EReal.coe_add, hmin]
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact (huberLoss_le_and_eq_iff hγ x z).1

/-- Exactness characterization for the Huber infimal convolution ($\gamma > 0$). -/
theorem isInfConvExactAt_abs_sq_div_iff {γ : ℝ} (hγ : 0 < γ) (x z : ℝ) :
    IsInfConvExactAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x z ↔
        z = huberMinimizer γ x := by
  rw [isInfConvExactAt_iff, infConv_abs_sq_div_eq_huberLoss hγ x, ← EReal.coe_add]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.coe_eq_coe_iff,
    true_and]
  exact ⟨fun h ↦ (huberLoss_le_and_eq_iff hγ x z).2.1 h.symm,
    fun h ↦ ((huberLoss_le_and_eq_iff hγ x z).2.2 h).symm⟩

/-- `huberMinimizer γ x` attains the Huber infimal convolution ($\gamma > 0$). -/
theorem isInfConvExactAt_abs_sq_div_huberMinimizer {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    IsInfConvExactAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x (huberMinimizer γ x) :=
  (isInfConvExactAt_abs_sq_div_iff hγ x (huberMinimizer γ x)).2 rfl

/-- For $\gamma > 0$ and $x \in \mathbb{R}$, the Huber infimal convolution is exact. -/
theorem exists_isInfConvExactAt_abs_sq_div {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ∃ z : ℝ, IsInfConvExactAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x z :=
  ⟨huberMinimizer γ x, isInfConvExactAt_abs_sq_div_huberMinimizer hγ x⟩

/-- Uniqueness of the Huber infimal convolution minimizer ($\gamma > 0$). -/
theorem existsUnique_isInfConvExactAt_abs_sq_div {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ∃! z : ℝ, IsInfConvExactAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal))
      (fun t : ℝ ↦ ((t ^ 2 / (2 * γ) : ℝ) : EReal)) x z :=
  ⟨huberMinimizer γ x, isInfConvExactAt_abs_sq_div_huberMinimizer hγ x,
    fun z hz ↦ (isInfConvExactAt_abs_sq_div_iff hγ x z).1 hz⟩

/-- **Finite non-exact infimal convolution witness**: $(\exp \mathbin{\square} 0)(x) = 0$. -/
theorem infConv_exp_zero (x : ℝ) :
    infConv (fun t : ℝ ↦ (Real.exp t : EReal)) (fun _ : ℝ ↦ (0 : EReal)) x = 0 := by
  set f₀ : ℝ → EReal := fun t ↦ (Real.exp t : EReal)
  have h0 : (0 : EReal) ≤ infConv f₀ (fun _ ↦ 0) x :=
    le_infConv_iff.2 fun z ↦ by rw [add_zero]; exact EReal.coe_nonneg.2 (Real.exp_pos z).le
  refine le_antisymm ?_ h0
  have h1 : infConv f₀ (fun _ ↦ 0) x ≤ 1 := by simpa [f₀] using infConv_le_add f₀ (fun _ ↦ 0) x 0
  obtain ⟨r, hr⟩ := exists_coe_eq (fun hb ↦ EReal.coe_ne_bot 0 (le_bot_iff.1 (h0.trans_eq hb)))
    (ne_top_of_le_ne_top (EReal.coe_ne_top 1) h1)
  rw [← hr, EReal.coe_nonpos]; by_contra! hr_pos
  have hlog := infConv_le_add f₀ (fun _ ↦ 0) x (Real.log (r / 2))
  rw [← hr, add_zero] at hlog
  simp only [f₀, Real.exp_log (half_pos hr_pos), EReal.coe_le_coe_iff] at hlog
  linarith

/-- No $z \in \mathbb{R}$ attains $(\exp \mathbin{\square} 0)(x) = 0$. -/
theorem not_isInfConvExactAt_exp_zero (x z : ℝ) :
    ¬ IsInfConvExactAt (fun t : ℝ ↦ (Real.exp t : EReal)) (fun _ : ℝ ↦ (0 : EReal)) x z := by
  rw [isInfConvExactAt_iff, infConv_exp_zero x, add_zero]
  exact fun ⟨_, _, _, _, heq⟩ ↦ (Real.exp_pos z).ne' (EReal.coe_eq_zero.1 heq.symm)

/-- Nontrivial positive witness for `IsInfConvExactAt` on $\mathbb{R}$. -/
theorem exists_nontrivial_isInfConvExactAt :
    ∃ (f g : ℝ → EReal) (x z : ℝ), Nontrivial ℝ ∧ IsInfConvExactAt f g x z :=
  ⟨fun t ↦ ((|t| : ℝ) : EReal), fun t ↦ ((t ^ 2 / (2 * 1) : ℝ) : EReal), 0, huberMinimizer 1 0,
    inferInstance, isInfConvExactAt_abs_sq_div_huberMinimizer zero_lt_one 0⟩

/-- Nontrivial negative witness for `IsInfConvExactAt` on $\mathbb{R}$ with finite values. -/
theorem exists_nontrivial_not_isInfConvExactAt :
    ∃ (f g : ℝ → EReal) (x z : ℝ),
      Nontrivial ℝ ∧ infConv f g x ≠ ⊥ ∧ infConv f g x ≠ ⊤ ∧
        f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ g (x - z) ≠ ⊥ ∧ g (x - z) ≠ ⊤ ∧ ¬ IsInfConvExactAt f g x z := by
  refine ⟨fun t ↦ (Real.exp t : EReal), fun _ ↦ 0, 0, 0, inferInstance, ?_, ?_,
    EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot 0, EReal.coe_ne_top 0,
    not_isInfConvExactAt_exp_zero 0 0⟩
  · rw [infConv_exp_zero 0]; exact EReal.coe_ne_bot 0
  · rw [infConv_exp_zero 0]; exact EReal.coe_ne_top 0

end HuberAndWitnesses

end VariationalAnalysis

end
