/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/Optimization/VariationalAnalysis/ClarkeJacobian.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/Optimization/VariationalAnalysis/ClarkeJacobian.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below.
* `bouligandJacobianAvoid`, `mem_convexHull_of_tendsto` and
  `clarkeSubdiff_subset_convexHull_bouligandJacobianAvoid` made public (were `private`), with docstrings, for
  `SVaiterLib/Analysis/Clarke.lean` and `SVaiterLib/Conservative/Lemmas.lean`.
* `Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar` is now a `public import` (needed by the statement of
  `clarkeSubdiff_subset_convexHull_bouligandJacobianAvoid`). -/
module

public import SVaiterLib.PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Clarke Generalized Jacobians, Goldstein Subdifferentials, and Matrix Chain Rules

Vector-valued nonsmooth differential calculus on real normed, inner product, and Euclidean spaces:
Bouligand/Clarke generalized Jacobians, Rademacher nonemptiness and Carathéodory compactness,
strict/$C^1$ collapses, closed-graph upper semicontinuity, Aubin–Cellina compact unions,
multivariate $\delta$-Goldstein generalized Jacobians, scalar Rademacher equality, Clarke's
generalized chain rules, Euclidean matrix isomorphism, basis-independent Frobenius inner product
with Riesz representation and strict hyperplane separation, $L^2$ graph Jacobian API, and witnesses.

## Main declarations
- `bouligandJacobian`, `clarkeJacobian`, `nonempty_bouligandJacobian`, `isCompact_clarkeJacobian`,
  `HasStrictFDerivAt.clarkeJacobian_eq_singleton`, `mem_clarkeJacobian_of_tendsto`,
  `isCompact_biUnion_clarkeJacobian`, `goldsteinJacobian`, `isCompact_goldsteinJacobian`,
  `norm_le_of_mem_goldsteinJacobian`, `mem_goldsteinJacobian_of_tendsto`.
- `clarkeJacobian_eq_clarkeSubdiff`, `clarkeSubdiff_comp_subset`,
  `clarkeSubdiff_comp_eq_of_hasStrictFDerivAt`, `clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt`.
- `euclideanCLMToMatrix`, `euclideanCLMToMatrix_adjoint`, `frobeniusInner`,
  `exists_frobeniusInner_eq_of_clm_dual`, `exists_frobenius_strict_sep_of_not_mem_closed_convex`.
- `graphCLM`, `clarkeJacobian_graphLp`, `goldsteinJacobian_graphLp`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace VariationalAnalysis

section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Private Helpers -/

/-- Limiting Jacobians along sequences avoiding `S`: limits of `fderiv ℝ G (u k)` along `u k → x`,
`u k ∉ S`, `G` differentiable at `u k`. -/
def bouligandJacobianAvoid (G : E → F) (S : Set E) (x : E) : Set (E →L[ℝ] F) :=
  {M | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ S ∧ DifferentiableAt ℝ G (u k)) ∧
    Tendsto (fun k ↦ fderiv ℝ G (u k)) atTop (𝓝 M)}

private lemma tendsto_inv_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma inv_add_one_pos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity

private lemma mem_cb_zero {V : Type*} [NormedAddCommGroup V] {K : ℝ≥0} {x : V} (h : ‖x‖ ≤ K) :
    x ∈ Metric.closedBall (0 : V) (K : ℝ) := by simpa [dist_zero_right] using h

private lemma hasDerivAt_line (z d : E) (s : ℝ) : HasDerivAt (fun t : ℝ ↦ z + t • d) d s := by
  simpa using ((hasDerivAt_id s).smul_const d).const_add z

private lemma tendsto_of_dist_inv_add_one {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hb : Tendsto b atTop (𝓝 c)) (hab : ∀ n, dist (a n) (b n) < (n + 1 : ℝ)⁻¹) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_triangle (a n) (b n) c).trans (add_le_add (hab n).le le_rfl))
    (by simpa using tendsto_inv_add_one.add (tendsto_iff_dist_tendsto_zero.1 hb))

private lemma mem_bouligandJacobianAvoid_of_tendsto {G : E → F} {S : Set E} {z : ℕ → E} {x : E}
    {Ms : ℕ → E →L[ℝ] F} {M : E →L[ℝ] F} (hz : Tendsto z atTop (𝓝 x))
    (hMs : ∀ n, Ms n ∈ bouligandJacobianAvoid G S (z n)) (hM : Tendsto Ms atTop (𝓝 M)) :
    M ∈ bouligandJacobianAvoid G S x := by
  choose y hyS hyd hyz hyf using fun n : ℕ ↦ show ∃ y : E, y ∉ S ∧ DifferentiableAt ℝ G y ∧
      dist y (z n) < (n + 1 : ℝ)⁻¹ ∧ dist (fderiv ℝ G y) (Ms n) < (n + 1 : ℝ)⁻¹ by
    obtain ⟨u, huz, hud, huf⟩ := hMs n
    obtain ⟨k, hk1, hk2⟩ := ((huz.eventually (Metric.ball_mem_nhds (z n) (inv_add_one_pos n))).and
      (huf.eventually (Metric.ball_mem_nhds (Ms n) (inv_add_one_pos n)))).exists
    exact ⟨u k, (hud k).1, (hud k).2, Metric.mem_ball.1 hk1, Metric.mem_ball.1 hk2⟩
  exact ⟨y, tendsto_of_dist_inv_add_one hz hyz, fun k ↦ ⟨hyS k, hyd k⟩,
    tendsto_of_dist_inv_add_one hM hyf⟩

private lemma norm_le_of_mem_bouligandJacobianAvoid {G : E → F} {S : Set E} {K : ℝ≥0} {U : Set E}
    {x : E} (hU : U ∈ 𝓝 x) (hG : LipschitzOnWith K G U) {M : E →L[ℝ] F}
    (hM : M ∈ bouligandJacobianAvoid G S x) : ‖M‖ ≤ K :=
  let ⟨_, hux, _, huf⟩ := hM
  le_of_tendsto huf.norm ((hux.eventually (interior_mem_nhds.2 hU)).mono fun _ hk ↦
    norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 hk) hG)

private lemma measure_not_diff_eq_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ] {G : E → F}
    {K : ℝ≥0} {V : Set E} (hV : IsOpen V) (hG : LipschitzOnWith K G V) :
    μ {z ∈ V | ¬ DifferentiableAt ℝ G z} = 0 := by
  rw [show {z ∈ V | ¬ DifferentiableAt ℝ G z} = {z | ¬ (z ∈ V → DifferentiableAt ℝ G z)} by
    ext; simp]
  exact ae_iff.1 (LocallyLipschitzOn.ae_differentiableAt_of_mem (μ := μ)
    (fun _ hz ↦ ⟨K, V, nhdsWithin_le_nhds (hV.mem_nhds hz), hG⟩) hV)

private lemma exists_eval_eq_of_dual_clm [FiniteDimensional ℝ E] (Λ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ v : E, ∀ ξ : E →L[ℝ] ℝ, Λ ξ = ξ v :=
  let g := Λ.toLinearMap.comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap
  ⟨(Module.evalEquiv ℝ E).symm g, fun ξ ↦ (Module.apply_evalEquiv_symm_apply ℝ E ξ g).symm⟩

/-- If `xs n ∈ convexHull (T n)` with `T n` in a fixed compact set, `xs n → x`, and every limit of
points of a subsequence of `T` lies in the compact set `S`, then `x ∈ convexHull S`. -/
theorem mem_convexHull_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S K : Set V} (hS : IsCompact S) (hK : IsCompact K) {T : ℕ → Set V}
    (hTK : ∀ n, T n ⊆ K) {xs : ℕ → V} (hx : ∀ n, xs n ∈ convexHull ℝ (T n)) {x : V}
    (hlim : Tendsto xs atTop (𝓝 x)) (hlimT : ∀ {a : ℕ → V} {a₀ : V} {φ : ℕ → ℕ}, StrictMono φ →
      (∀ n, a n ∈ T (φ n)) → Tendsto a atTop (𝓝 a₀) → a₀ ∈ S) : x ∈ convexHull ℝ S := by
  by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hS.convexHull.isClosed hnot
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((Λ.continuous.tendsto x).comp hlim).eventually (Ioi_mem_nhds hgt))
  choose y hyT hyα using fun n : ℕ ↦ show ∃ y ∈ T (n + N), α < Λ y by
    by_contra h; push Not at h
    have hsub : convexHull ℝ (T (n + N)) ⊆ {z | Λ z ≤ α} :=
      convexHull_min h ((convex_Iic α).linear_preimage Λ.toLinearMap)
    exact (hN (n + N) (Nat.le_add_left N n)).not_ge (hsub (hx (n + N)))
  obtain ⟨y₀, _, φ, hφ, hy_lim⟩ := hK.tendsto_subseq fun n ↦ hTK (n + N) (hyT n)
  exact (hlt y₀ (subset_convexHull ℝ S (hlimT (fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) N)
    (fun n ↦ hyT (φ n)) hy_lim))).not_ge (ge_of_tendsto ((Λ.continuous.tendsto y₀).comp hy_lim)
      (.of_forall fun n ↦ (hyα (φ n)).le))

private lemma ereal_limsup_le {α : Type*} {l : Filter α} [l.NeBot] {u : α → EReal} {b : EReal}
    (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  rw [← Filter.limsup_const (f := l) b, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma le_limsup_ereal {α β : Type*} {l : Filter α} {l' : Filter β} [l.NeBot] {Φ : α → β}
    (hΦ : Tendsto Φ l l') {g : β → EReal} {a : EReal} (ha : Tendsto (fun k ↦ g (Φ k)) l (𝓝 a)) :
    a ≤ Filter.limsup g l' := by
  rw [← ha.limsup_eq, Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ↦ hΦ.eventually

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma exists_uniform_lipschitz_ball {G : E → F} {S : Set E} (hS : IsCompact S)
    (hG : ∀ z ∈ S, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K G U) :
    ∃ (K : ℝ≥0) (V : Set E), IsOpen V ∧ S ⊆ V ∧ ∀ z ∈ V, ∃ U ∈ 𝓝 z, LipschitzOnWith K G U := by
  classical
  choose Kf Uf hUf hlipf using fun z (hz : z ∈ S) ↦ hG z hz
  let oU (z : E) : Set E := if hz : z ∈ S then interior (Uf z hz) else ∅
  have ho : ∀ z ∈ S, IsOpen (oU z) := fun z hz ↦ by simp [oU, hz, isOpen_interior]
  obtain ⟨t, htS, htfin, hcov⟩ := hS.elim_finite_subcover_image ho fun z hz ↦
    mem_iUnion₂.2 ⟨z, hz, by simp [oU, hz, mem_interior_iff_mem_nhds.2 (hUf z hz)]⟩
  let tf := htfin.toFinset; have htfS (z) (hz : z ∈ tf) := htS (htfin.mem_toFinset.1 hz)
  refine ⟨tf.attach.sup fun p ↦ Kf p.1 (htfS p.1 p.2), ⋃ z ∈ t, oU z,
    isOpen_biUnion fun z hz ↦ ho z (htS hz), hcov, fun z hz ↦ ?_⟩
  obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 hz; simp only [oU, htS hwt, ↓reduceDIte] at hzw
  exact ⟨Uf w (htS hwt), mem_interior_iff_mem_nhds.1 hzw, (hlipf w (htS hwt)).weaken
    (Finset.le_sup (f := fun p : tf ↦ Kf p.1 (htfS p.1 p.2))
      (Finset.mem_attach tf ⟨w, htfin.mem_toFinset.2 hwt⟩))⟩

private lemma isCompact_biUnion_of_closed_graph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {S : Set E} (hS : IsCompact S) {Φ : E → Set (E →L[ℝ] F)} {K : ℝ≥0}
    (hbd : ∀ z ∈ S, ∀ M ∈ Φ z, ‖M‖ ≤ K)
    (hcg : ∀ (z : ℕ → E) (x : E) (Ms : ℕ → E →L[ℝ] F) (M : E →L[ℝ] F), (∀ n, z n ∈ S) → x ∈ S →
      Tendsto z atTop (𝓝 x) → (∀ n, Ms n ∈ Φ (z n)) → Tendsto Ms atTop (𝓝 M) → M ∈ Φ x) :
    IsCompact (⋃ z ∈ S, Φ z) := by
  let Γ : Set (E × (E →L[ℝ] F)) := {p | p.1 ∈ S ∧ p.2 ∈ Φ p.1}
  have hΓ : IsClosed Γ := isSeqClosed_iff_isClosed.1 fun _ p hps hp ↦
    have hp1 := hS.isClosed.mem_of_tendsto (continuous_fst.tendsto p |>.comp hp)
      (.of_forall fun n ↦ (hps n).1)
    ⟨hp1, hcg _ p.1 _ p.2 (fun n ↦ (hps n).1) hp1 (continuous_fst.tendsto p |>.comp hp)
      (fun n ↦ (hps n).2) (continuous_snd.tendsto p |>.comp hp)⟩
  rw [show (⋃ z ∈ S, Φ z) = Prod.snd '' Γ by ext; simp [Γ]]
  exact ((hS.prod (isCompact_closedBall 0 (K : ℝ))).of_isClosed_subset hΓ
    fun ⟨z, M⟩ ⟨h1, h2⟩ ↦ ⟨h1, mem_cb_zero (hbd z h1 M h2)⟩).image continuous_snd

private lemma tendsto_slope_dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : E → Y} {z d : E} (hΦ : DifferentiableAt ℝ Φ z) {tj : ℕ → ℝ}
    (htj : Tendsto tj atTop (𝓝[≠] (0 : ℝ))) :
    Tendsto (fun j ↦ (tj j)⁻¹ • (Φ (z + tj j • d) - Φ z)) atTop (𝓝 (fderiv ℝ Φ z d)) := by
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • d) := by simpa using hΦ.hasFDerivAt
  simpa [Function.comp_def, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero] using
    (hasDerivAt_iff_tendsto_slope.1 (hΦ'.comp_hasDerivAt 0 (hasDerivAt_line z d 0))).comp htj

private lemma exists_tendsto_slope_seq {G : E → F} {u : ℕ → E} {M : E →L[ℝ] F}
    (hud : ∀ k, DifferentiableAt ℝ G (u k)) (huf : Tendsto (fun k ↦ fderiv ℝ G (u k)) atTop (𝓝 M))
    (v : E) : ∃ t : ℕ → ℝ, (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝[>] (0 : ℝ)) ∧
      Tendsto (fun k ↦ (t k)⁻¹ • (G (u k + t k • v) - G (u k))) atTop (𝓝 (M v)) := by
  choose t ht_pos ht_lt ht_approx using fun k : ℕ ↦ show ∃ t : ℝ, 0 < t ∧ t < (k + 1 : ℝ)⁻¹ ∧
      dist (t⁻¹ • (G (u k + t • v) - G (u k))) (fderiv ℝ G (u k) v) < (k + 1 : ℝ)⁻¹ by
    have hslope := (hasDerivAt_iff_tendsto_slope.1 ((by simpa using (hud k).hasFDerivAt :
      HasFDerivAt G (fderiv ℝ G (u k)) (u k + (0 : ℝ) • v)).comp_hasDerivAt 0
        (hasDerivAt_line (u k) v 0))).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
    have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (k + 1 : ℝ)⁻¹ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (inv_add_one_pos k))
    obtain ⟨t, ht3, ht1, ht2⟩ :=
      (h0.and (h1.and (hslope.eventually (Metric.ball_mem_nhds _ (inv_add_one_pos k))))).exists
    exact ⟨t, ht3, ht1, by simpa [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero] using ht2⟩
  exact ⟨t, ht_pos, tendsto_nhdsWithin_iff.2 ⟨tendsto_of_dist_inv_add_one tendsto_const_nhds
    fun k ↦ by simpa [Real.dist_eq, abs_of_pos (ht_pos k)] using ht_lt k, .of_forall ht_pos⟩,
    tendsto_of_dist_inv_add_one ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto M |>.comp huf)
      ht_approx⟩

omit [NormedSpace ℝ E] in
private lemma exists_lipschitzOnWith_of_isLocallyLipschitzAt {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U :=
  let ⟨K, hK⟩ := hf
  ⟨K.toNNReal, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1
    (by rwa [Real.coe_toNNReal K hK.nonneg])⟩

/-! ### Bouligand and Clarke Generalized Jacobians -/

/-- Bouligand limiting Jacobian `∂_B G(x)`: limits of `fderiv ℝ G (u k)` along `u k → x`. -/
def bouligandJacobian (G : E → F) (x : E) : Set (E →L[ℝ] F) :=
  {M | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ k, DifferentiableAt ℝ G (u k)) ∧
    Tendsto (fun k ↦ fderiv ℝ G (u k)) atTop (𝓝 M)}

/-- Definitional unfolding of `bouligandJacobian`. -/
theorem bouligandJacobian_def (G : E → F) (x : E) : bouligandJacobian G x = {M | ∃ u : ℕ → E,
    Tendsto u atTop (𝓝 x) ∧ (∀ k, DifferentiableAt ℝ G (u k)) ∧
    Tendsto (fun k ↦ fderiv ℝ G (u k)) atTop (𝓝 M)} := rfl

/-- Membership characterization of `bouligandJacobian`. -/
@[simp, grind =] theorem mem_bouligandJacobian_iff {G : E → F} {x : E} {M : E →L[ℝ] F} :
    M ∈ bouligandJacobian G x ↔ ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
      (∀ k, DifferentiableAt ℝ G (u k)) ∧ Tendsto (fun k ↦ fderiv ℝ G (u k)) atTop (𝓝 M) := Iff.rfl

private lemma bouligandJacobianAvoid_empty (G : E → F) (x : E) :
    bouligandJacobianAvoid G ∅ x = bouligandJacobian G x := by ext; simp [bouligandJacobianAvoid]

/-- Clarke generalized Jacobian `∂_C G(x) = convexHull ℝ (bouligandJacobian G x)`. -/
def clarkeJacobian (G : E → F) (x : E) : Set (E →L[ℝ] F) := convexHull ℝ (bouligandJacobian G x)

/-- Definitional unfolding of `clarkeJacobian`. -/
theorem clarkeJacobian_def (G : E → F) (x : E) :
    clarkeJacobian G x = convexHull ℝ (bouligandJacobian G x) := rfl

/-- Membership characterization of `clarkeJacobian`. -/
@[simp, grind =] theorem mem_clarkeJacobian_iff {G : E → F} {x : E} {M : E →L[ℝ] F} :
    M ∈ clarkeJacobian G x ↔ M ∈ convexHull ℝ (bouligandJacobian G x) := Iff.rfl

/-- `bouligandJacobian G x ⊆ clarkeJacobian G x`. -/
theorem bouligandJacobian_subset_clarkeJacobian (G : E → F) (x : E) :
    bouligandJacobian G x ⊆ clarkeJacobian G x := subset_convexHull ℝ _

/-- `clarkeJacobian G x` is always convex. -/
theorem convex_clarkeJacobian (G : E → F) (x : E) : Convex ℝ (clarkeJacobian G x) :=
  convex_convexHull ℝ _

/-- If `G` is Fréchet differentiable at `x`, then `fderiv ℝ G x ∈ bouligandJacobian G x`. -/
theorem fderiv_mem_bouligandJacobian {G : E → F} {x : E} (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ G x ∈ bouligandJacobian G x := ⟨_, tendsto_const_nhds, fun _ ↦ hG, tendsto_const_nhds⟩

/-- If `G` is Fréchet differentiable at `x`, then `fderiv ℝ G x ∈ clarkeJacobian G x`. -/
theorem fderiv_mem_clarkeJacobian {G : E → F} {x : E} (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ G x ∈ clarkeJacobian G x :=
  bouligandJacobian_subset_clarkeJacobian G x (fderiv_mem_bouligandJacobian hG)

/-- Locality of `bouligandJacobian` under eventual equality near `x`. -/
theorem bouligandJacobian_congr {G₁ G₂ : E → F} {x : E} (h : G₁ =ᶠ[𝓝 x] G₂) :
    bouligandJacobian G₁ x = bouligandJacobian G₂ x := by
  have aux {A B : E → F} (hAB : A =ᶠ[𝓝 x] B) : bouligandJacobian A x ⊆ bouligandJacobian B x := by
    rintro M ⟨u, hux, hud, huf⟩; obtain ⟨U, hU, hopen, hxU⟩ := mem_nhds_iff.1 hAB
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hux.eventually (hopen.mem_nhds hxU))
    have hloc (k : ℕ) : A =ᶠ[𝓝 (u (k + N))] B :=
      Filter.mem_of_superset (hopen.mem_nhds (hN (k + N) (Nat.le_add_left N k))) hU
    exact ⟨fun k ↦ u (k + N), hux.comp (tendsto_add_atTop_nat N),
      fun k ↦ (hud (k + N)).congr_of_eventuallyEq (hloc k).symm,
      (huf.comp (tendsto_add_atTop_nat N)).congr fun k ↦ (hloc k).fderiv_eq⟩
  exact subset_antisymm (aux h) (aux h.symm)

/-- Locality of `clarkeJacobian` under eventual equality near `x`. -/
theorem clarkeJacobian_congr {G₁ G₂ : E → F} {x : E} (h : G₁ =ᶠ[𝓝 x] G₂) :
    clarkeJacobian G₁ x = clarkeJacobian G₂ x := by
  rw [clarkeJacobian_def, clarkeJacobian_def, bouligandJacobian_congr h]

/-- Sequential closed graph of `bouligandJacobian`. -/
theorem mem_bouligandJacobian_of_tendsto {G : E → F} {z : ℕ → E} {x : E} {Ms : ℕ → E →L[ℝ] F}
    {M : E →L[ℝ] F} (hz : Tendsto z atTop (𝓝 x)) (hMs : ∀ n, Ms n ∈ bouligandJacobian G (z n))
    (hM : Tendsto Ms atTop (𝓝 M)) : M ∈ bouligandJacobian G x := bouligandJacobianAvoid_empty G x ▸
  mem_bouligandJacobianAvoid_of_tendsto hz (fun n ↦ bouligandJacobianAvoid_empty G (z n) ▸ hMs n) hM

/-- `bouligandJacobian G x` is closed in operator norm. -/
theorem isClosed_bouligandJacobian (G : E → F) (x : E) : IsClosed (bouligandJacobian G x) :=
  isSeqClosed_iff_isClosed.1 fun _ _ ↦ mem_bouligandJacobian_of_tendsto tendsto_const_nhds

/-- Operator-norm bound for `bouligandJacobian` under local `K`-Lipschitz continuity. -/
theorem norm_le_of_mem_bouligandJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) {M : E →L[ℝ] F} (hM : M ∈ bouligandJacobian G x) : ‖M‖ ≤ K :=
  norm_le_of_mem_bouligandJacobianAvoid hU hG (bouligandJacobianAvoid_empty G x ▸ hM)

/-- Operator-norm bound for `clarkeJacobian` under local `K`-Lipschitz continuity. -/
theorem norm_le_of_mem_clarkeJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) {M : E →L[ℝ] F} (hM : M ∈ clarkeJacobian G x) : ‖M‖ ≤ K := by
  simpa [dist_zero_right] using (convexHull_min (s := bouligandJacobian G x)
    (fun _ hA ↦ mem_cb_zero (norm_le_of_mem_bouligandJacobian hU hG hA))
    (convex_closedBall (0 : E →L[ℝ] F) (K : ℝ))) hM

/-- Strict Fréchet differentiability collapses `bouligandJacobian G x` to `{L}`. -/
theorem _root_.HasStrictFDerivAt.bouligandJacobian_eq_singleton {G : E → F} {L : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G L x) : bouligandJacobian G x = {L} := by
  refine subset_antisymm ?_ (singleton_subset_iff.2 (hG.hasFDerivAt.fderiv ▸
    fderiv_mem_bouligandJacobian hG.differentiableAt))
  rintro M ⟨u, hux, hud, huf⟩; rw [mem_singleton_iff]
  refine tendsto_nhds_unique huf (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hG.isLittleO.bound (half_pos hε))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hux (r / 2) (half_pos hr)
  refine ⟨N, fun k hk ↦ (dist_eq_norm _ _).trans_lt <|
    (((hud k).hasFDerivAt.sub L.hasFDerivAt).le_of_lip' (half_pos hε).le ?_).trans_lt
      (half_lt_self hε)⟩
  filter_upwards [Metric.ball_mem_nhds (u k) (half_pos hr)] with y hy
  have hmx : (y, u k) ∈ Metric.ball (x, x) r := Metric.mem_ball.2 <| Prod.dist_eq.trans_lt
    (max_lt ((dist_triangle y (u k) x).trans_lt ((add_lt_add (Metric.mem_ball.1 hy)
      (hN k hk)).trans_eq (add_halves r))) ((hN k hk).trans (half_lt_self hr)))
  simpa [show (G y - L y) - (G (u k) - L (u k)) = G y - G (u k) - L (y - u k) by
    rw [map_sub]; abel] using hball hmx

/-- Strict Fréchet differentiability collapses `clarkeJacobian G x` to `{L}`. -/
theorem _root_.HasStrictFDerivAt.clarkeJacobian_eq_singleton {G : E → F} {L : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G L x) : clarkeJacobian G x = {L} := by
  rw [clarkeJacobian_def, hG.bouligandJacobian_eq_singleton, convexHull_singleton]

/-- If `G` is $C^1$ at `x`, then `clarkeJacobian G x = {fderiv ℝ G x}`. -/
theorem _root_.ContDiffAt.clarkeJacobian_eq_singleton {G : E → F} {x : E}
    (hG : ContDiffAt ℝ 1 G x) : clarkeJacobian G x = {fderiv ℝ G x} :=
  (hG.hasStrictFDerivAt_fderiv one_ne_zero).clarkeJacobian_eq_singleton

/-- Differentiability near `x` with continuous `fderiv ℝ G` at `x` collapses `clarkeJacobian`. -/
theorem clarkeJacobian_eq_singleton_of_continuousAt_fderiv {G : E → F} {x : E}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y) (hcont : ContinuousAt (fderiv ℝ G) x) :
    clarkeJacobian G x = {fderiv ℝ G x} := (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
  (hdiff.mono fun _ h ↦ h.hasFDerivAt) hcont).clarkeJacobian_eq_singleton

section FiniteDim
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
/-- In finite dimensions, `bouligandJacobian G x` is compact under local Lipschitz continuity. -/
theorem isCompact_bouligandJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) : IsCompact (bouligandJacobian G x) :=
  (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset (isClosed_bouligandJacobian G x)
    fun _ hM ↦ mem_cb_zero (norm_le_of_mem_bouligandJacobian hU hG hM)

/-- In finite dimensions, `bouligandJacobian G x` is nonempty under local Lipschitz continuity. -/
theorem nonempty_bouligandJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) : (bouligandJacobian G x).Nonempty := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
  have hnull := measure_not_diff_eq_zero (μ := μ) isOpen_interior (hG.mono interior_subset)
  choose u hu_mem hud using fun n : ℕ ↦
    show ∃ z ∈ Metric.ball x (n + 1 : ℝ)⁻¹ ∩ interior U, DifferentiableAt ℝ G z by
      by_contra hnone; push Not at hnone
      exact ((Metric.isOpen_ball.inter isOpen_interior).measure_pos μ
        ⟨x, Metric.mem_ball_self (inv_add_one_pos n), mem_interior_iff_mem_nhds.2 hU⟩).ne'
        (measure_mono_null (t := {z ∈ interior U | ¬ DifferentiableAt ℝ G z})
          (fun z hz ↦ ⟨hz.2, hnone z hz⟩) hnull)
  have hu_t := tendsto_of_dist_inv_add_one tendsto_const_nhds fun n ↦ Metric.mem_ball.1 (hu_mem n).1
  obtain ⟨M, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) (K : ℝ)).tendsto_subseq
    fun n ↦ mem_cb_zero <| norm_fderiv_le_of_lipschitzOn ℝ (Filter.mem_of_superset
      (isOpen_interior.mem_nhds (hu_mem n).2) interior_subset) hG
  exact ⟨M, u ∘ φ, hu_t.comp hφ.tendsto_atTop, fun k ↦ hud (φ k), hlim⟩

/-- In finite dimensions, `clarkeJacobian G x` is nonempty under local Lipschitz continuity. -/
theorem nonempty_clarkeJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) : (clarkeJacobian G x).Nonempty :=
  (nonempty_bouligandJacobian hU hG).mono (bouligandJacobian_subset_clarkeJacobian G x)

/-- In finite dimensions, `clarkeJacobian G x` is compact under local Lipschitz continuity. -/
theorem isCompact_clarkeJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) : IsCompact (clarkeJacobian G x) :=
  (isCompact_bouligandJacobian hU hG).convexHull

/-- In finite dimensions, `clarkeJacobian G x` is closed under local Lipschitz continuity. -/
theorem isClosed_clarkeJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) : IsClosed (clarkeJacobian G x) :=
  (isCompact_clarkeJacobian hU hG).isClosed

/-- Sequential closed graph / upper semicontinuity of `clarkeJacobian` in finite dimensions. -/
theorem mem_clarkeJacobian_of_tendsto {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hG : LipschitzOnWith K G U) {z : ℕ → E} {Ms : ℕ → E →L[ℝ] F} {M : E →L[ℝ] F}
    (hz : Tendsto z atTop (𝓝 x)) (hMs : ∀ n, Ms n ∈ clarkeJacobian G (z n))
    (hM : Tendsto Ms atTop (𝓝 M)) : M ∈ clarkeJacobian G x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually (interior_mem_nhds.2 hU))
  exact mem_convexHull_of_tendsto (isCompact_bouligandJacobian hU hG)
    (isCompact_closedBall 0 (K : ℝ)) (fun n _ hA ↦ mem_cb_zero <| norm_le_of_mem_bouligandJacobian
      (Filter.mem_of_superset (isOpen_interior.mem_nhds (hN (n + N) (Nat.le_add_left N n)))
        interior_subset) hG hA)
    (fun n ↦ hMs (n + N)) (hM.comp (tendsto_add_atTop_nat N)) fun hφ ↦
      mem_bouligandJacobian_of_tendsto ((hz.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)

/-- Aubin–Cellina compact union for `bouligandJacobian` over a compact set `S`. -/
theorem isCompact_biUnion_bouligandJacobian {G : E → F} {S : Set E} (hS : IsCompact S)
    (hG : ∀ z ∈ S, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K G U) :
    IsCompact (⋃ z ∈ S, bouligandJacobian G z) :=
  let ⟨_, _, _, hSV, hVlip⟩ := exists_uniform_lipschitz_ball hS hG
  isCompact_biUnion_of_closed_graph hS
    (fun z hz _ hM ↦ let ⟨_, hU, hl⟩ := hVlip z (hSV hz); norm_le_of_mem_bouligandJacobian hU hl hM)
    (fun _ _ _ _ _ _ ↦ mem_bouligandJacobian_of_tendsto)

/-- Aubin–Cellina compact union for `clarkeJacobian` over a compact set `S`. -/
theorem isCompact_biUnion_clarkeJacobian {G : E → F} {S : Set E} (hS : IsCompact S)
    (hG : ∀ z ∈ S, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K G U) :
    IsCompact (⋃ z ∈ S, clarkeJacobian G z) :=
  let ⟨_, _, _, hSV, hVlip⟩ := exists_uniform_lipschitz_ball hS hG
  isCompact_biUnion_of_closed_graph hS
    (fun z hz _ hM ↦ let ⟨_, hU, hl⟩ := hVlip z (hSV hz); norm_le_of_mem_clarkeJacobian hU hl hM)
    (fun _ x _ _ _ hx ↦ let ⟨_, hU, hl⟩ := hVlip x (hSV hx); mem_clarkeJacobian_of_tendsto hU hl)
end FiniteDim

/-! ### Multivariate $\delta$-Goldstein Generalized Jacobian -/

/-- The multivariate `δ`-Goldstein generalized Jacobian `∂_δ^G G(x)`. -/
def goldsteinJacobian (G : E → F) (δ : ℝ) (x : E) : Set (E →L[ℝ] F) :=
  convexHull ℝ (⋃ z ∈ Metric.closedBall x δ, clarkeJacobian G z)

/-- Definitional unfolding of `goldsteinJacobian`. -/
theorem goldsteinJacobian_def (G : E → F) (δ : ℝ) (x : E) :
    goldsteinJacobian G δ x = convexHull ℝ (⋃ z ∈ Metric.closedBall x δ, clarkeJacobian G z) := rfl

/-- Membership characterization of `goldsteinJacobian`. -/
@[simp, grind =] theorem mem_goldsteinJacobian_iff {G : E → F} {δ : ℝ} {x : E} {M : E →L[ℝ] F} :
    M ∈ goldsteinJacobian G δ x ↔
      M ∈ convexHull ℝ (⋃ z ∈ Metric.closedBall x δ, clarkeJacobian G z) := Iff.rfl

/-- `goldsteinJacobian G δ x` is convex. -/
theorem convex_goldsteinJacobian (G : E → F) (δ : ℝ) (x : E) :
    Convex ℝ (goldsteinJacobian G δ x) := convex_convexHull ℝ _

/-- Monotonicity of `goldsteinJacobian` in the radius `δ`. -/
theorem goldsteinJacobian_mono (G : E → F) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (x : E) :
    goldsteinJacobian G δ₁ x ⊆ goldsteinJacobian G δ₂ x :=
  convexHull_mono (biUnion_subset_biUnion_left (Metric.closedBall_subset_closedBall hδ))

/-- Any Clarke Jacobian element at `z ∈ closedBall x δ` lies in `goldsteinJacobian G δ x`. -/
theorem mem_goldsteinJacobian_of_mem_clarkeJacobian {G : E → F} {δ : ℝ} {x z : E} {M : E →L[ℝ] F}
    (hz : z ∈ Metric.closedBall x δ) (hM : M ∈ clarkeJacobian G z) :
    M ∈ goldsteinJacobian G δ x := subset_convexHull ℝ _ (mem_biUnion hz hM)

/-- At `δ = 0`, `goldsteinJacobian G 0 x = clarkeJacobian G x`. -/
@[simp, grind =] theorem goldsteinJacobian_zero (G : E → F) (x : E) :
    goldsteinJacobian G 0 x = clarkeJacobian G x := by
  rw [goldsteinJacobian_def, Metric.closedBall_zero, biUnion_singleton]
  exact (convex_clarkeJacobian G x).convexHull_eq

/-- For `δ < 0`, `goldsteinJacobian G δ x = ∅`. -/
theorem goldsteinJacobian_eq_empty_of_neg (G : E → F) {δ : ℝ} (hδ : δ < 0) (x : E) :
    goldsteinJacobian G δ x = ∅ := by
  rw [goldsteinJacobian_def, Metric.closedBall_eq_empty.2 hδ, biUnion_empty, convexHull_empty]

/-- For `0 ≤ δ`, `clarkeJacobian G x ⊆ goldsteinJacobian G δ x`. -/
theorem clarkeJacobian_subset_goldsteinJacobian (G : E → F) {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    clarkeJacobian G x ⊆ goldsteinJacobian G δ x := fun _ ↦
  mem_goldsteinJacobian_of_mem_clarkeJacobian (Metric.mem_closedBall_self hδ)

/-- Global Lipschitz norm bound `‖M‖ ≤ K` for `M ∈ goldsteinJacobian G δ x`. -/
theorem norm_le_of_mem_goldsteinJacobian {G : E → F} {K : ℝ≥0} (hG : LipschitzWith K G) {δ : ℝ}
    {x : E} {M : E →L[ℝ] F} (hM : M ∈ goldsteinJacobian G δ x) : ‖M‖ ≤ K := by
  simpa [dist_zero_right] using (convexHull_min
    (fun _ hA ↦ let ⟨_, _, hAz⟩ := mem_iUnion₂.1 hA
      mem_cb_zero (norm_le_of_mem_clarkeJacobian univ_mem hG.lipschitzOnWith hAz))
    (convex_closedBall (0 : E →L[ℝ] F) (K : ℝ))) hM

section FiniteDim
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
/-- Nonemptiness of `goldsteinJacobian G δ x` for `0 ≤ δ` under local Lipschitz continuity. -/
theorem nonempty_goldsteinJacobian {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : U ∈ 𝓝 x) (hG : LipschitzOnWith K G U) : (goldsteinJacobian G δ x).Nonempty :=
  (nonempty_clarkeJacobian hU hG).mono (clarkeJacobian_subset_goldsteinJacobian G hδ x)

/-- Compactness of `goldsteinJacobian G δ x` when `G` is locally Lipschitz on `closedBall x δ`. -/
theorem isCompact_goldsteinJacobian {G : E → F} {δ : ℝ} {x : E}
    (hG : ∀ z ∈ Metric.closedBall x δ, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K G U) :
    IsCompact (goldsteinJacobian G δ x) :=
  (isCompact_biUnion_clarkeJacobian (isCompact_closedBall x δ) hG).convexHull

/-- Closedness of `goldsteinJacobian G δ x` when `G` is locally Lipschitz on `closedBall x δ`. -/
theorem isClosed_goldsteinJacobian {G : E → F} {δ : ℝ} {x : E}
    (hG : ∀ z ∈ Metric.closedBall x δ, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K G U) :
    IsClosed (goldsteinJacobian G δ x) := (isCompact_goldsteinJacobian hG).isClosed

/-- Sequential closed graph of `goldsteinJacobian G δ` in `x` for locally Lipschitz `G`. -/
theorem mem_goldsteinJacobian_of_tendsto {G : E → F} (hG : LocallyLipschitz G) {δ : ℝ}
    {xs : ℕ → E} {x : E} {Ms : ℕ → E →L[ℝ] F} {M : E →L[ℝ] F} (hx : Tendsto xs atTop (𝓝 x))
    (hMs : ∀ n, Ms n ∈ goldsteinJacobian G δ (xs n)) (hM : Tendsto Ms atTop (𝓝 M)) :
    M ∈ goldsteinJacobian G δ x := by
  by_cases hδ : δ < 0
  · exfalso; have h0 := hMs 0; rwa [goldsteinJacobian_eq_empty_of_neg G hδ] at h0
  push Not at hδ; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx 1 zero_lt_one
  have hB_cpt : IsCompact (Metric.closedBall x (δ + 1)) := isCompact_closedBall x (δ + 1)
  obtain ⟨K, _, _, hBV, hVlip⟩ := exists_uniform_lipschitz_ball hB_cpt fun z _ ↦ hG z
  have hsubB (n : ℕ) : Metric.closedBall (xs (n + N)) δ ⊆ Metric.closedBall x (δ + 1) :=
    fun z hz ↦ (dist_triangle z (xs (n + N)) x).trans
      (add_le_add (Metric.mem_closedBall.1 hz) (hN (n + N) (Nat.le_add_left N n)).le)
  refine mem_convexHull_of_tendsto
    (isCompact_biUnion_clarkeJacobian (isCompact_closedBall x δ) fun z _ ↦ hG z)
    (isCompact_closedBall 0 (K : ℝ)) (fun n _ hA ↦ by
      obtain ⟨z, hz, hAz⟩ := mem_iUnion₂.1 hA; obtain ⟨U, hU, hlip⟩ := hVlip z (hBV (hsubB n hz))
      exact mem_cb_zero (norm_le_of_mem_clarkeJacobian hU hlip hAz))
    (fun n ↦ hMs (n + N)) (hM.comp (tendsto_add_atTop_nat N)) fun {a} {_} {φ} hφ ha halim ↦ ?_
  choose zn hzn_ball hAn_cj using fun n ↦ mem_iUnion₂.1 (ha n)
  obtain ⟨z₀, hz₀B, ψ, hψ, hz_lim⟩ := hB_cpt.tendsto_subseq fun n ↦ hsubB (φ n) (hzn_ball n)
  obtain ⟨U, hU, hlip⟩ := hVlip z₀ (hBV hz₀B)
  exact mem_biUnion (Metric.mem_closedBall.2 <| le_of_tendsto (hz_lim.dist
    (((hx.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop).comp hψ.tendsto_atTop))
    (.of_forall fun k ↦ Metric.mem_closedBall.1 (hzn_ball (ψ k))))
    (mem_clarkeJacobian_of_tendsto hU hlip hz_lim (fun k ↦ hAn_cj (ψ k))
      (halim.comp hψ.tendsto_atTop))
end FiniteDim

/-! ### Scalar Bridge and Clarke's Generalized Chain Rule -/

private lemma locLip {X : Type*} [NormedAddCommGroup X] {f : X → ℝ} {K : ℝ≥0} {U : Set X} {y : X}
    (h : U ∈ 𝓝 y) (hl : LipschitzOnWith K f U) : IsLocallyLipschitzWithAt (K : ℝ) f y :=
  isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨U, h, hl⟩

/-- Sequential closed graph of `clarkeSubdiff` on a normed space. -/
theorem mem_clarkeSubdiff_of_tendsto {f : E → ℝ} {z : ℕ → E} {x : E} {ξs : ℕ → E →L[ℝ] ℝ}
    {ξ : E →L[ℝ] ℝ} (hf : IsLocallyLipschitzAt f x) (hz : Tendsto z atTop (𝓝 x))
    (hξs : ∀ n, ξs n ∈ clarkeSubdiff f (z n)) (hξ : Tendsto ξs atTop (𝓝 ξ)) :
    ξ ∈ clarkeSubdiff f x := by
  intro v; obtain ⟨K, hK⟩ := hf; set d := (clarkeDirDeriv f x v).toReal
  have hd_coe : (d : EReal) = clarkeDirDeriv f x v := hK.coe_toReal_clarkeDirDeriv v
  rw [← hd_coe, EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) < ((d + ε / 2 : ℝ) : EReal) := by
    rw [← clarkeDirDeriv_def, ← hd_coe]; exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 (eventually_lt_of_limsup_lt hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hle : ∀ p ∈ Metric.ball x r ×ˢ V,
      (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) ≤ ((d + ε / 2 : ℝ) : EReal) :=
    fun p hp ↦ le_of_lt (hUV ⟨hball hp.1, hp.2⟩)
  exact (le_of_tendsto ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ξ |>.comp hξ)
    ((hz.eventually (Metric.ball_mem_nhds x hr)).mono fun n hn ↦ EReal.coe_le_coe_iff.1
      ((hξs n v).trans (clarkeDirDeriv_def f (z n) v ▸ ereal_limsup_le
        (Filter.mem_of_superset (Filter.prod_mem_prod (Metric.isOpen_ball.mem_nhds hn) hV)
          fun _ hp ↦ hle _ hp))))).trans (by linarith)

/-- Every Bouligand limiting Jacobian of a scalar function lies in `clarkeSubdiff f x`. -/
theorem bouligandJacobian_subset_clarkeSubdiff (f : E → ℝ) (x : E) :
    bouligandJacobian f x ⊆ clarkeSubdiff f x := by
  rintro M ⟨u, hux, hud, huf⟩ v; obtain ⟨t, _, ht_t, hslope⟩ := exists_tendsto_slope_seq hud huf v
  rw [clarkeDirDeriv_def]
  exact le_limsup_ereal (hux.prodMk ht_t) ((EReal.continuous_coe_iff.2 continuous_id).tendsto (M v)
    |>.comp (hslope.congr fun k ↦ by simp [smul_eq_mul, inv_mul_eq_div]))

/-- Every Clarke generalized Jacobian element of a scalar function lies in `clarkeSubdiff f x`. -/
theorem clarkeJacobian_subset_clarkeSubdiff (f : E → ℝ) (x : E) :
    clarkeJacobian f x ⊆ clarkeSubdiff f x :=
  convexHull_min (bouligandJacobian_subset_clarkeSubdiff f x) (convex_clarkeSubdiff f x)

private lemma diff_div_le_of_ae_fderiv_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ] {f : E → ℝ} {S : Set E}
    (hS : μ S = 0) {K : ℝ≥0} {x v : E} {r α : ℝ} (hr : 0 < r)
    (hf : LipschitzOnWith K f (Metric.ball x (2 * r)))
    (hderiv_le : ∀ z ∈ Metric.ball x (2 * r), z ∉ S → DifferentiableAt ℝ f z → fderiv ℝ f z v ≤ α)
    {y : E} (hy : y ∈ Metric.ball x r) {t : ℝ} (ht : 0 < t) (htv : t * ‖v‖ < r) :
    (f (y + t • v) - f y) / t ≤ α := by
  obtain ⟨T, hNT, hT_meas, hT_null⟩ := exists_measurable_superset_of_null
    (measure_union_null hS (measure_not_diff_eq_zero (μ := μ) Metric.isOpen_ball hf))
  have hA : MeasurableSet {p : E × ℝ | p.1 + p.2 • v ∈ T} :=
    hT_meas.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hprod : (μ.prod (volume.restrict (Icc 0 t))) {p : E × ℝ | p.1 + p.2 • v ∈ T} = 0 := by
    rw [Measure.prod_apply_symm hA]
    have hz (s : ℝ) : μ ((fun w : E ↦ (w, s)) ⁻¹' {p | p.1 + p.2 • v ∈ T}) = 0 := by
      change μ ((fun w : E ↦ w + s • v) ⁻¹' T) = 0; rw [measure_preimage_add_right, hT_null]
    simp_rw [hz]; simp
  have hae : ∀ᵐ w ∂μ, ∀ᵐ s ∂(volume.restrict (Icc 0 t)), w + s • v ∉ T := Measure.ae_ae_of_ae_prod
    (ae_iff.2 (by
      rw [show {p : E × ℝ | ¬ p.1 + p.2 • v ∉ T} = {p : E × ℝ | p.1 + p.2 • v ∈ T} by ext; simp]
      exact hprod))
  choose w hw_mem hw_good using fun n : ℕ ↦ (Measure.dense_of_ae hae).inter_open_nonempty _
    (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨y, Metric.mem_ball_self (inv_add_one_pos n), hy⟩
  have hstep {z : E} {s : ℝ} (hz : z ∈ Metric.ball x r) (hs : s ∈ Icc 0 t) :
      z + s • v ∈ Metric.ball x (2 * r) := by
    rw [Metric.mem_ball]; have h1 : dist (z + s • v) z = s * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    linarith [dist_triangle (z + s • v) z x, Metric.mem_ball.1 hz,
      mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)]
  have hw_bound (n : ℕ) : f (w n + t • v) - f (w n) ≤ t * α := by
    let g : ℝ → ℝ := f ∘ fun s ↦ w n + s • v
    have hline : LipschitzOnWith ‖v‖₊ (fun s : ℝ ↦ w n + s • v) (uIcc 0 t) :=
      lipschitzOnWith_iff_dist_le_mul.2 fun _ _ _ _ ↦ by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.dist_eq,
          Real.norm_eq_abs, coe_nnNorm, mul_comm]
    have hg := (hf.comp hline fun s hs ↦
      hstep (hw_mem n).2 (uIcc_of_le ht.le ▸ hs)).absolutelyContinuousOnInterval
    rw [show f (w n + t • v) - f (w n) = g t - g 0 by simp [g], ← hg.integral_deriv_eq_sub,
      show t * α = ∫ _ in (0 : ℝ)..t, α by simp]
    refine intervalIntegral.integral_mono_ae_restrict ht.le hg.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw_good n] with s hs hnotT
    have hsb := hstep (hw_mem n).2 hs
    have hd : DifferentiableAt ℝ f (w n + s • v) := by_contra fun h ↦ hnotT (hNT (.inr ⟨hsb, h⟩))
    exact (hd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line (w n) v s)).deriv ▸
      hderiv_le _ hsb (fun h ↦ hnotT (hNT (.inl h))) hd
  have hw_t := tendsto_of_dist_inv_add_one tendsto_const_nhds fun n ↦ Metric.mem_ball.1 (hw_mem n).1
  exact (div_le_iff₀ ht).2 (mul_comm t α ▸ le_of_tendsto
    (((hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
      (hstep hy ⟨ht.le, le_rfl⟩))).tendsto.comp (hw_t.add tendsto_const_nhds)).sub
      ((hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) hy))).tendsto.comp hw_t)) (.of_forall hw_bound))

/-- Clarke's Theorem 2.5.1 (null-set version, dual form): the Clarke subdifferential is contained in the
convex hull of the limiting Jacobians along sequences avoiding any Haar-null set `S`. -/
theorem clarkeSubdiff_subset_convexHull_bouligandJacobianAvoid [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ] {f : E → ℝ}
    {S : Set E} (hS : μ S = 0) {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) :
    clarkeSubdiff f x ⊆ convexHull ℝ (bouligandJacobianAvoid f S x) := by
  have hB : IsCompact (bouligandJacobianAvoid f S x) :=
    (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset
      (isSeqClosed_iff_isClosed.1 fun _ _ ↦
        mem_bouligandJacobianAvoid_of_tendsto tendsto_const_nhds)
      fun _ hM ↦ mem_cb_zero (norm_le_of_mem_bouligandJacobianAvoid hU hf hM)
  intro ξ₀ hξ₀; by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hB.convexHull.isClosed hnot
  obtain ⟨v, hv⟩ := exists_eval_eq_of_dual_clm Λ
  have hr_exists : ∃ r > 0, Metric.ball x (2 * r) ⊆ interior U ∧
      ∀ z ∈ Metric.ball x (2 * r), z ∉ S → DifferentiableAt ℝ f z → fderiv ℝ f z v ≤ α := by
    by_contra hno; push Not at hno
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
    let rn (n : ℕ) : ℝ := min (r₀ / 2) ((n + 1 : ℝ)⁻¹ / 2)
    choose zs hzs_b hzsS hzsd hzs_gt using fun n ↦
      hno (rn n) (lt_min (half_pos hr₀) (half_pos (inv_add_one_pos n)))
        ((Metric.ball_subset_ball (by linarith [min_le_left (r₀ / 2) ((n + 1 : ℝ)⁻¹ / 2)])).trans
          hball₀)
    obtain ⟨M, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E →L[ℝ] ℝ) (K : ℝ)).tendsto_subseq
      fun n ↦ mem_cb_zero <| norm_fderiv_le_of_lipschitzOn ℝ (Filter.mem_of_superset
        (isOpen_interior.mem_nhds (hball₀ ((Metric.mem_ball.1 (hzs_b n)).trans_le
          (by linarith [min_le_left (r₀ / 2) ((n + 1 : ℝ)⁻¹ / 2)])))) interior_subset) hf
    have hzs_t := tendsto_of_dist_inv_add_one tendsto_const_nhds fun n ↦
      (Metric.mem_ball.1 (hzs_b n)).trans_le
        (by linarith [min_le_right (r₀ / 2) ((n + 1 : ℝ)⁻¹ / 2)])
    exact (hv M ▸ hlt M (subset_convexHull ℝ _ ⟨zs ∘ φ, hzs_t.comp hφ.tendsto_atTop,
      fun k ↦ ⟨hzsS (φ k), hzsd (φ k)⟩, hlim⟩)).not_ge
      (ge_of_tendsto ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto M |>.comp hlim)
        (.of_forall fun k ↦ (hzs_gt (φ k)).le))
  obtain ⟨r, hr, hball_sub, hderiv_le⟩ := hr_exists
  exact (hv ξ₀ ▸ hgt).not_ge (EReal.coe_le_coe_iff.1 ((hξ₀ v).trans (clarkeDirDeriv_def f x v ▸
    ereal_limsup_le (b := (α : EReal)) (Filter.mem_of_superset (Filter.prod_mem_prod
      (Metric.ball_mem_nhds x hr) (Ioo_mem_nhdsGT (div_pos hr (by positivity : (0 : ℝ) < ‖v‖ + 1))))
      fun ⟨y, t⟩ ⟨hy, ht0, htlt⟩ ↦ EReal.coe_le_coe_iff.2 (diff_div_le_of_ae_fderiv_le hS hr
        (hf.mono (hball_sub.trans interior_subset)) hderiv_le hy ht0 (by
          have h1 := (by nlinarith : t * ‖v‖ ≤ t * (‖v‖ + 1)).trans_lt
            (mul_lt_mul_of_pos_right htlt (by positivity))
          rwa [div_mul_cancel₀ _ (by positivity)] at h1))))))

/-- Exact scalar equality `clarkeJacobian f x = clarkeSubdiff f x` in finite dimensions. -/
theorem clarkeJacobian_eq_clarkeSubdiff [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) : clarkeJacobian f x = clarkeSubdiff f x := by
  obtain ⟨_, _, hU, hlip⟩ := exists_lipschitzOnWith_of_isLocallyLipschitzAt hf
  refine subset_antisymm (clarkeJacobian_subset_clarkeSubdiff f x) ?_
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  rw [clarkeJacobian_def, ← bouligandJacobianAvoid_empty]
  exact clarkeSubdiff_subset_convexHull_bouligandJacobianAvoid
    (μ := (Module.Basis.ofVectorSpace ℝ E).addHaar) measure_empty hU hlip

private lemma exists_mem_clarkeSubdiff_fderiv_comp_eq [FiniteDimensional ℝ F] {G : E → F}
    {f : F → ℝ} {Kf : ℝ≥0} {Uf : Set F} {z : E} (hUf : IsOpen Uf) (hGz : G z ∈ Uf)
    (hflip : LipschitzOnWith Kf f Uf) (hGd : DifferentiableAt ℝ G z)
    (hhd : DifferentiableAt ℝ (f ∘ G) z) (d : E) :
    ∃ v ∈ clarkeSubdiff f (G z), fderiv ℝ (f ∘ G) z d = v (fderiv ℝ G z d) := by
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.mem_nhds_iff.1 (hUf.mem_nhds hGz)
  have ht_cont : Tendsto (fun j : ℕ ↦ G (z + ((j : ℝ) + 1)⁻¹ • d)) atTop (𝓝 (G z)) :=
    hGd.continuousAt.tendsto.comp (by
      simpa using (tendsto_const_nhds (x := z)).add (tendsto_inv_add_one.smul tendsto_const_nhds))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ht_cont.eventually (Metric.ball_mem_nhds (G z) hρ))
  let tj (j : ℕ) : ℝ := ((j + J : ℝ) + 1)⁻¹; have hGz_lip := locLip (hUf.mem_nhds hGz) hflip
  choose wj hwj_b vj hvj_s hwj_d hmv using fun j : ℕ ↦ show ∃ wj ∈ Metric.ball (G z) ρ,
      ∃ vj ∈ clarkeSubdiff f wj, dist wj (G z) ≤ dist (G (z + tj j • d)) (G z) ∧
        f (G (z + tj j • d)) - f (G z) = vj (G (z + tj j • d) - G z) by
    have hyb : G (z + tj j • d) ∈ Metric.ball (G z) ρ := by
      simpa [tj, Nat.cast_add] using hJ (j + J) (Nat.le_add_left J j)
    by_cases heq : G z = G (z + tj j • d)
    · obtain ⟨vj, hvj⟩ := hGz_lip.nonempty_clarkeSubdiff
      exact ⟨G z, Metric.mem_ball_self hρ, vj, hvj, by simp [heq], by simp [heq]⟩
    · have hseg := (convex_ball (G z) ρ).segment_subset (Metric.mem_ball_self hρ) hyb
      obtain ⟨q, hq, vj, hvj, hmv⟩ := exists_mem_openSegment_clarkeSubdiff_eq heq fun q hq ↦
        ⟨Kf, locLip (hUf.mem_nhds (hball_ρ (hseg hq))) hflip⟩
      obtain ⟨a, b, _, hb, hab, hqe⟩ := openSegment_subset_segment ℝ _ _ hq
      refine ⟨q, hseg (openSegment_subset_segment ℝ _ _ hq), vj, hvj, ?_, hmv⟩
      rw [← hqe, dist_eq_norm, dist_eq_norm,
        show a • G z + b • G (z + tj j • d) - G z = b • (G (z + tj j • d) - G z) by
          rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  obtain ⟨v, _, ψ, hψ, hv_lim⟩ := (isCompact_closedBall (0 : F →L[ℝ] ℝ) (Kf : ℝ)).tendsto_subseq
    fun j ↦ mem_cb_zero <| (locLip (hUf.mem_nhds (hball_ρ (hwj_b j)))
      hflip).norm_le_of_mem_clarkeSubdiff (hvj_s j)
  have hwj_lim := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hwj_d
    ((tendsto_iff_dist_tendsto_zero.1 (ht_cont.comp (tendsto_add_atTop_nat J))).congr
      fun j ↦ by simp [tj, Nat.cast_add]))
  refine ⟨v, mem_clarkeSubdiff_of_tendsto hGz_lip.isLocallyLipschitzAt
    (hwj_lim.comp hψ.tendsto_atTop) (fun j ↦ hvj_s (ψ j)) hv_lim, ?_⟩
  have htj : Tendsto tj atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_inv_add_one.comp (tendsto_add_atTop_nat J)).congr fun j ↦ by simp [tj, Nat.cast_add],
      .of_forall fun _ ↦ ne_of_gt (inv_pos.2 (by positivity))⟩
  exact tendsto_nhds_unique ((tendsto_slope_dir hhd (d := d) htj).comp hψ.tendsto_atTop)
    (((isBoundedBilinearMap_apply.continuous.tendsto (v, fderiv ℝ G z d)).comp
      (hv_lim.prodMk_nhds ((tendsto_slope_dir hGd (d := d) htj).comp hψ.tendsto_atTop))).congr
      fun j ↦ by dsimp only [Function.comp_def]; rw [map_smul, ← hmv (ψ j)])

/-- **Clarke's Generalized Chain Rule**: `∂_C (f ∘ G) x ⊆ conv {v ∘ M | v ∈ ∂_C f, M ∈ ∂_C G}`. -/
theorem clarkeSubdiff_comp_subset [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {G : E → F}
    {f : F → ℝ} {KG : ℝ≥0} {UG : Set E} {x : E} (hUG : UG ∈ 𝓝 x) (hG : LipschitzOnWith KG G UG)
    (hf : IsLocallyLipschitzAt f (G x)) : clarkeSubdiff (f ∘ G) x ⊆ convexHull ℝ {ξ : E →L[ℝ] ℝ |
      ∃ v ∈ clarkeSubdiff f (G x), ∃ M ∈ clarkeJacobian G x, ξ = v.comp M} := by
  obtain ⟨Kf, Uf, hUf, hflip⟩ := exists_lipschitzOnWith_of_isLocallyLipschitzAt hf
  set Uf' := interior Uf; have hflip' := hflip.mono (s := Uf') interior_subset
  have hGcont := hG.continuousOn.continuousAt hUG
  have hV_mem := Filter.inter_mem hUG (hGcont.preimage_mem_nhds (interior_mem_nhds.2 hUf))
  have hcomp_lip : LipschitzOnWith (Kf * KG) (f ∘ G) (UG ∩ G ⁻¹' Uf') :=
    hflip'.comp (hG.mono inter_subset_left) fun _ hz ↦ hz.2
  set P : Set (E →L[ℝ] ℝ) :=
    {ξ | ∃ v ∈ clarkeSubdiff f (G x), ∃ M ∈ clarkeJacobian G x, ξ = v.comp M}
  have hC_closed : IsClosed (convexHull ℝ P) := by
    have hP_eq : P = (fun p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) ↦ p.1.comp p.2) ''
        (clarkeSubdiff f (G x) ×ˢ clarkeJacobian G x) := by ext; simp [P, eq_comm]
    exact (hP_eq ▸ ((clarkeJacobian_eq_clarkeSubdiff hf ▸ isCompact_clarkeJacobian hUf hflip).prod
      (isCompact_clarkeJacobian hUG hG)).image
      (ContinuousLinearMap.compL ℝ E F ℝ).continuous₂).convexHull.isClosed
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
  have hS_null := measure_not_diff_eq_zero (μ := μ) (V := interior (UG ∩ G ⁻¹' Uf'))
    isOpen_interior (hG.mono (interior_subset.trans inter_subset_left))
  refine (clarkeSubdiff_subset_convexHull_bouligandJacobianAvoid (μ := μ) hS_null hV_mem
    hcomp_lip).trans (convexHull_min ?_ (convex_convexHull ℝ _))
  intro L hL; by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hC_closed hnot
  obtain ⟨d, hd⟩ := exists_eval_eq_of_dual_clm Λ; obtain ⟨u, hux, hud, huf⟩ := hL
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hux.eventually (interior_mem_nhds.2 hV_mem))
  have hNk (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  have hGd (k : ℕ) : DifferentiableAt ℝ G (u (k + N)) :=
    by_contra fun hnd ↦ (hud (k + N)).1 ⟨hNk k, hnd⟩
  choose vs hvs_mem hvs_eq using fun k ↦ exists_mem_clarkeSubdiff_fderiv_comp_eq isOpen_interior
    (interior_subset (hNk k)).2 hflip' (hGd k) (hud (k + N)).2 d
  obtain ⟨⟨v, M⟩, _, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : F →L[ℝ] ℝ) (Kf : ℝ)).prod
    (isCompact_closedBall (0 : E →L[ℝ] F) (KG : ℝ))).tendsto_subseq
      (x := fun k ↦ (vs k, fderiv ℝ G (u (k + N)))) fun k ↦
      ⟨mem_cb_zero <| (locLip (isOpen_interior.mem_nhds (interior_subset (hNk k)).2)
        hflip').norm_le_of_mem_clarkeSubdiff (hvs_mem k),
       mem_cb_zero <| norm_fderiv_le_of_lipschitzOn ℝ (Filter.mem_of_superset
        (isOpen_interior.mem_nhds (hNk k)) (interior_subset.trans inter_subset_left)) hG⟩
  have hv_lim := (continuous_fst.tendsto _).comp hlim
  have hM_lim := (continuous_snd.tendsto _).comp hlim
  have hu_sub := (hux.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
  have hL_eq : L d = (v.comp M) d := tendsto_nhds_unique
    ((ContinuousLinearMap.apply ℝ ℝ d).continuous.tendsto L |>.comp
      ((huf.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop))
    (((isBoundedBilinearMap_apply.continuous.tendsto (v, M d)).comp (hv_lim.prodMk_nhds
      ((ContinuousLinearMap.apply ℝ F d).continuous.tendsto M |>.comp hM_lim))).congr
      fun k ↦ (hvs_eq (φ k)).symm)
  exact (hd L ▸ hgt).not_gt (hL_eq ▸ hd (v.comp M) ▸ hlt (v.comp M)
    (subset_convexHull ℝ P ⟨v, mem_clarkeSubdiff_of_tendsto hf (hGcont.tendsto.comp hu_sub)
      (fun k ↦ hvs_mem (φ k)) hv_lim, M, bouligandJacobian_subset_clarkeJacobian G x
      ⟨fun k ↦ u (φ k + N), hu_sub, fun k ↦ hGd (φ k), hM_lim⟩, rfl⟩))

/-- **Exact Clarke chain rule** under strict diff: `∂_C (f ∘ G) x = {L.comp M | M ∈ ∂_C G x}`. -/
theorem clarkeSubdiff_comp_eq_of_hasStrictFDerivAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : E → F} {f : F → ℝ} {L : F →L[ℝ] ℝ} {KG : ℝ≥0} {UG : Set E} {x : E}
    (hUG : UG ∈ 𝓝 x) (hG : LipschitzOnWith KG G UG) (hf : HasStrictFDerivAt f L (G x)) :
    clarkeSubdiff (f ∘ G) x = (fun M : E →L[ℝ] F ↦ L.comp M) '' clarkeJacobian G x := by
  refine subset_antisymm ?_ ?_
  · have hsub := clarkeSubdiff_comp_subset hUG hG
      (let ⟨K, _, hU, hl⟩ := hf.exists_lipschitzOnWith; ⟨K, locLip hU hl⟩)
    rw [show {ξ : E →L[ℝ] ℝ | ∃ v ∈ clarkeSubdiff f (G x), ∃ M ∈ clarkeJacobian G x,
        ξ = v.comp M} = (fun M : E →L[ℝ] F ↦ L.comp M) '' clarkeJacobian G x by
      ext; rw [hf.clarkeSubdiff_eq_singleton]; simp [eq_comm]] at hsub
    exact hsub.trans_eq ((convex_clarkeJacobian G x).linear_image
      (ContinuousLinearMap.compL ℝ E F ℝ L).toLinearMap).convexHull_eq
  · rw [show (fun M : E →L[ℝ] F ↦ L.comp M) '' clarkeJacobian G x =
        convexHull ℝ ((fun M : E →L[ℝ] F ↦ L.comp M) '' bouligandJacobian G x) from
        (ContinuousLinearMap.compL ℝ E F ℝ L).toLinearMap.image_convexHull _]
    refine convexHull_min ?_ (convex_clarkeSubdiff (f ∘ G) x)
    rintro _ ⟨M, ⟨u, hux, hud, huf⟩, rfl⟩ v; rw [clarkeDirDeriv_def]
    obtain ⟨t, ht_pos, ht_t, hG_slope⟩ := exists_tendsto_slope_seq hud huf v
    have hGcont := hG.continuousOn.continuousAt hUG
    let Δ (k : ℕ) := G (u k + t k • v) - G (u k)
    have ha_lim : Tendsto (fun k ↦ G (u k + t k • v)) atTop (𝓝 (G x)) := hGcont.tendsto.comp
      (by simpa using hux.add ((ht_t.mono_right nhdsWithin_le_nhds).smul tendsto_const_nhds))
    have herr_lim : Tendsto (fun k ↦ (f (G (u k + t k • v)) - f (G (u k)) - L (Δ k)) / t k)
        atTop (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set δ := ε / (‖M v‖ + 2); have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (((ha_lim.prodMk_nhds (hGcont.tendsto.comp hux)).eventually (hf.isLittleO.bound hδ)).and
          (hG_slope.eventually (Metric.ball_mem_nhds (M v) one_pos)))
      refine ⟨N, fun k hk ↦ ?_⟩; obtain ⟨hlit, hgb⟩ := hN k hk
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ht_pos k)]
      have hns : (t k)⁻¹ * ‖Δ k‖ < ‖M v‖ + 1 := by
        have h := norm_le_insert' ((t k)⁻¹ • Δ k) (M v)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)] at h
        linarith only [h, show ‖(t k)⁻¹ • Δ k - M v‖ < 1 by
          simpa [Metric.mem_ball, dist_eq_norm] using hgb]
      calc _ ≤ (δ * ‖Δ k‖) / t k := div_le_div_of_nonneg_right
            (by simpa [Δ, map_sub, Real.norm_eq_abs] using hlit) (ht_pos k).le
        _ = δ * ((t k)⁻¹ * ‖Δ k‖) := by ring
        _ < δ * (‖M v‖ + 2) := mul_lt_mul_of_pos_left (by linarith only [hns]) hδ
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hs := herr_lim.add ((L.continuous.tendsto (M v)).comp hG_slope); rw [zero_add] at hs
    exact le_limsup_ereal (hux.prodMk ht_t) ((EReal.continuous_coe_iff.2 continuous_id).tendsto
      (L (M v)) |>.comp (hs.congr fun k ↦ by
        dsimp only [Function.comp_def, Δ]; rw [map_smul, smul_eq_mul, inv_mul_eq_div]; ring))
end Normed
section Hilbert
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
/-- Hilbert-space column-vector form of the exact Clarke chain rule under strict diff. -/
theorem clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt {G : H₁ → H₂} {f : H₂ → ℝ} {L : H₂ →L[ℝ] ℝ}
    {KG : ℝ≥0} {UG : Set H₁} {x : H₁} (hUG : UG ∈ 𝓝 x) (hG : LipschitzOnWith KG G UG)
    (hf : HasStrictFDerivAt f L (G x)) : clarkeGradSubdiff (f ∘ G) x =
      (fun M : H₁ →L[ℝ] H₂ ↦ M.adjoint (gradient f (G x))) '' clarkeJacobian G x := by
  have hcomp (M : H₁ →L[ℝ] H₂) : L.comp M = innerSL ℝ (M.adjoint (gradient f (G x))) := by
    ext v; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, ← hf.hasFDerivAt.fderiv]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H₂) (y := fderiv ℝ f (G x))
      (x := M v)).symm
  ext g; rw [mem_clarkeGradSubdiff_iff, clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hUG hG hf]
  simp only [mem_image]
  exact ⟨fun ⟨M, hM, hMg⟩ ↦ ⟨M, hM, ext_inner_right ℝ fun v ↦
      DFunLike.congr_fun (hcomp M ▸ hMg) v⟩, fun ⟨M, hM, hMg⟩ ↦ ⟨M, hM, hMg ▸ hcomp M⟩⟩

/-- $C^1$ corollary of the Hilbert-space column-vector exact Clarke chain rule. -/
theorem clarkeGradSubdiff_comp_eq_of_contDiffAt {G : H₁ → H₂} {f : H₂ → ℝ} {KG : ℝ≥0} {UG : Set H₁}
    {x : H₁} (hUG : UG ∈ 𝓝 x) (hG : LipschitzOnWith KG G UG) (hf : ContDiffAt ℝ 1 f (G x)) :
    clarkeGradSubdiff (f ∘ G) x =
      (fun M : H₁ →L[ℝ] H₂ ↦ M.adjoint (gradient f (G x))) '' clarkeJacobian G x :=
  clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt hUG hG (hf.hasStrictFDerivAt_fderiv one_ne_zero)
end Hilbert

/-! ### Canonical Euclidean Matrix Isomorphism and Basis-Independent Frobenius Inner Product -/

/-- Canonical isomorphism `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) ≃ₗ Matrix`. -/
noncomputable def euclideanCLMToMatrix (n m : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  (LinearMap.toContinuousLinearMap :
    (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] _).symm ≪≫ₗ
    (Matrix.toEuclideanLin (n := Fin n) (m := Fin m)).symm

/-- Definitional unfolding of `euclideanCLMToMatrix`. -/
theorem euclideanCLMToMatrix_def (n m : ℕ) : euclideanCLMToMatrix n m =
    (LinearMap.toContinuousLinearMap : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ≃ₗ[ℝ] _).symm ≪≫ₗ
      (Matrix.toEuclideanLin (n := Fin n) (m := Fin m)).symm := rfl

/-- Entry formula for `euclideanCLMToMatrix`. -/
@[simp, grind =] theorem euclideanCLMToMatrix_apply {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i : Fin m) (j : Fin n) :
    euclideanCLMToMatrix n m L i j = L (EuclideanSpace.single j 1) i := by
  simp [euclideanCLMToMatrix, Matrix.toLpLin, LinearMap.toMatrix'_apply]

/-- Inverse action of `euclideanCLMToMatrix` via matrix-vector multiplication. -/
@[simp, grind =] theorem ofLp_euclideanCLMToMatrix_symm_apply {n m : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ((euclideanCLMToMatrix n m).symm M v).ofLp = M *ᵥ v.ofLp := by
  simp [euclideanCLMToMatrix, Matrix.toLpLin, Matrix.toLin'_apply]

/-- At differentiable `z`, entry `(i, j)` of `fderiv ℝ G z` is the `j`-th partial derivative. -/
theorem euclideanCLMToMatrix_fderiv_apply {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {z : EuclideanSpace ℝ (Fin n)}
    (hG : DifferentiableAt ℝ G z) (i : Fin m) (j : Fin n) :
    euclideanCLMToMatrix n m (fderiv ℝ G z) i j =
      deriv (fun t : ℝ ↦ G (z + t • EuclideanSpace.single j 1) i) 0 := by
  rw [euclideanCLMToMatrix_apply]
  exact ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 ((by simpa using hG.hasFDerivAt :
    HasFDerivAt G (fderiv ℝ G z) (z + (0 : ℝ) • EuclideanSpace.single j 1)).comp_hasDerivAt 0
      (hasDerivAt_line z (EuclideanSpace.single j 1) 0))).deriv.symm

/-- Under `euclideanCLMToMatrix`, the operator adjoint corresponds to the matrix transpose. -/
theorem euclideanCLMToMatrix_adjoint {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    euclideanCLMToMatrix m n L.adjoint = (euclideanCLMToMatrix n m L)ᵀ := by
  ext j i; rw [euclideanCLMToMatrix_apply, Matrix.transpose_apply, euclideanCLMToMatrix_apply]
  simpa [PiLp.inner_apply, PiLp.single_apply] using
    L.adjoint_inner_right (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i 1)

/-- Column-vector action of the operator adjoint on `EuclideanSpace`. -/
theorem ofLp_adjoint_eq_transpose_mulVec {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin m)) :
    (L.adjoint w).ofLp = (euclideanCLMToMatrix n m L)ᵀ *ᵥ w.ofLp := by
  conv_lhs => rw [← (euclideanCLMToMatrix m n).symm_apply_apply L.adjoint]
  rw [ofLp_euclideanCLMToMatrix_symm_apply, euclideanCLMToMatrix_adjoint]

/-- Matrix representation of the Clarke generalized Jacobian on `EuclideanSpace`. -/
theorem image_euclideanCLMToMatrix_clarkeJacobian {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanCLMToMatrix n m '' clarkeJacobian G x = convexHull ℝ {M : Matrix (Fin m) (Fin n) ℝ |
      ∃ u : ℕ → EuclideanSpace ℝ (Fin n), Tendsto u atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ G (u k)) ∧
        Tendsto (fun k ↦ euclideanCLMToMatrix n m (fderiv ℝ G (u k))) atTop (𝓝 M)} := by
  let e := (euclideanCLMToMatrix n m).toContinuousLinearEquiv
  change (euclideanCLMToMatrix n m).toLinearMap '' _ = _
  rw [clarkeJacobian_def, LinearMap.image_convexHull]; congr 1; ext M
  simp only [mem_image, LinearEquiv.coe_coe, mem_bouligandJacobian_iff, mem_ofPred_eq]
  exact ⟨fun ⟨L, ⟨u, hux, hud, huf⟩, hLM⟩ ↦ ⟨u, hux, hud, hLM ▸ (e.continuous.tendsto L).comp huf⟩,
    fun ⟨u, hux, hud, huf⟩ ↦ ⟨e.symm M, ⟨u, hux, hud, ((e.symm.continuous.tendsto M).comp huf).congr
      fun k ↦ (euclideanCLMToMatrix n m).symm_apply_apply _⟩, e.apply_symm_apply M⟩⟩

/-- Matrix representation of the `δ`-Goldstein generalized Jacobian on `EuclideanSpace`. -/
theorem image_euclideanCLMToMatrix_goldsteinJacobian {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : euclideanCLMToMatrix n m '' goldsteinJacobian G δ x =
    convexHull ℝ (⋃ z ∈ Metric.closedBall x δ, euclideanCLMToMatrix n m '' clarkeJacobian G z) := by
  change (euclideanCLMToMatrix n m).toLinearMap '' _ = _
  rw [goldsteinJacobian_def, LinearMap.image_convexHull, image_iUnion₂]; rfl
section FrobeniusInner
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Basis-independent Frobenius inner product `⟨M, A⟩_F = Tr(M^* A)` on `E →L[ℝ] F`. -/
noncomputable def frobeniusInner (M A : E →L[ℝ] F) : ℝ :=
  LinearMap.trace ℝ E (M.adjoint.comp A).toLinearMap

/-- Definitional unfolding of `frobeniusInner`. -/
theorem frobeniusInner_def (M A : E →L[ℝ] F) :
    frobeniusInner M A = LinearMap.trace ℝ E (M.adjoint.comp A).toLinearMap := rfl

/-- Orthonormal-basis expansion `frobeniusInner M A = ∑ j, ⟪M (b j), A (b j)⟫_ℝ`. -/
theorem frobeniusInner_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (M A : E →L[ℝ] F) :
    frobeniusInner M A = ∑ j : ι, ⟪M (b j), A (b j)⟫_ℝ := by
  classical
  rw [frobeniusInner_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  exact M.adjoint_inner_right (b j) (A (b j))

/-- Additivity of `frobeniusInner` in the right argument. -/
theorem frobeniusInner_add_right (M A₁ A₂ : E →L[ℝ] F) :
    frobeniusInner M (A₁ + A₂) = frobeniusInner M A₁ + frobeniusInner M A₂ := by
  simp only [frobeniusInner_def, ← map_add]; congr 1; ext u; exact map_add M.adjoint (A₁ u) (A₂ u)

/-- Additivity of `frobeniusInner` in the left argument. -/
theorem frobeniusInner_add_left (M₁ M₂ A : E →L[ℝ] F) :
    frobeniusInner (M₁ + M₂) A = frobeniusInner M₁ A + frobeniusInner M₂ A := by
  simp only [frobeniusInner_def, ← map_add]; congr 1; ext u; simp [map_add]

/-- Homogeneity of `frobeniusInner` in the right argument. -/
theorem frobeniusInner_smul_right (M : E →L[ℝ] F) (r : ℝ) (A : E →L[ℝ] F) :
    frobeniusInner M (r • A) = r * frobeniusInner M A := by
  simp only [frobeniusInner_def, ← smul_eq_mul, ← map_smul]; congr 1; ext u
  exact map_smul M.adjoint r (A u)

/-- Homogeneity of `frobeniusInner` in the left argument. -/
theorem frobeniusInner_smul_left (r : ℝ) (M A : E →L[ℝ] F) :
    frobeniusInner (r • M) A = r * frobeniusInner M A := by
  simp only [frobeniusInner_def, ← smul_eq_mul, ← map_smul]; congr 1; ext u; simp

/-- Left-zero identity for `frobeniusInner`. -/
@[simp, grind =] theorem frobeniusInner_zero_left (A : E →L[ℝ] F) :
    frobeniusInner (0 : E →L[ℝ] F) A = 0 := by simpa using frobeniusInner_smul_left (0 : ℝ) 0 A

/-- Right-zero identity for `frobeniusInner`. -/
@[simp, grind =] theorem frobeniusInner_zero_right (M : E →L[ℝ] F) :
    frobeniusInner M (0 : E →L[ℝ] F) = 0 := by simpa using frobeniusInner_smul_right M (0 : ℝ) 0
end FrobeniusInner
section FrobeniusFiniteDim
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- Symmetry of `frobeniusInner` in finite dimensions. -/
theorem frobeniusInner_comm (M A : E →L[ℝ] F) : frobeniusInner M A = frobeniusInner A M := by
  simp_rw [frobeniusInner_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- Nonnegativity of `frobeniusInner M M` in finite dimensions. -/
theorem frobeniusInner_self_nonneg (M : E →L[ℝ] F) : 0 ≤ frobeniusInner M M := by
  rw [frobeniusInner_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

/-- Strict definiteness of `frobeniusInner M M` in finite dimensions. -/
theorem frobeniusInner_self_eq_zero_iff (M : E →L[ℝ] F) : frobeniusInner M M = 0 ↔ M = 0 := by
  let e := stdOrthonormalBasis ℝ E; rw [frobeniusInner_eq_sum_orthonormalBasis e]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 (j) := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ real_inner_self_nonneg).1 h j
    (Finset.mem_univ j)
  ext u; rw [← e.sum_repr' u, map_sum, zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, inner_self_eq_zero.1 (h0 j), smul_zero]

/-- Riesz representation of every dual functional on `E →L[ℝ] F` via `frobeniusInner`. -/
theorem exists_frobeniusInner_eq_of_clm_dual (Λ : (E →L[ℝ] F) →L[ℝ] ℝ) :
    ∃ M : E →L[ℝ] F, ∀ A : E →L[ℝ] F, Λ A = frobeniusInner M A := by
  let φ : (E →L[ℝ] F) →ₗ[ℝ] Module.Dual ℝ (E →L[ℝ] F) :=
    { toFun := fun M ↦ ⟨⟨frobeniusInner M, frobeniusInner_add_right M⟩, frobeniusInner_smul_right M⟩
      map_add' := fun M₁ M₂ ↦ by ext A; exact frobeniusInner_add_left M₁ M₂ A
      map_smul' := fun r M ↦ by ext A; exact frobeniusInner_smul_left r M A }
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.1 <| eq_bot_iff.2 fun M hM ↦
    (frobeniusInner_self_eq_zero_iff M).1 (LinearMap.congr_fun hM M)
  obtain ⟨M, hM⟩ := (φ.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj Λ.toLinearMap
  exact ⟨M, fun A ↦ (LinearMap.congr_fun hM A).symm⟩

/-- Strict Frobenius hyperplane separation for any closed convex subset `S ⊆ E →L[ℝ] F`. -/
theorem exists_frobenius_strict_sep_of_not_mem_closed_convex {S : Set (E →L[ℝ] F)}
    (hconv : Convex ℝ S) (hclosed : IsClosed S) {B : E →L[ℝ] F} (hB : B ∉ S) :
    ∃ (M : E →L[ℝ] F) (α : ℝ), α < frobeniusInner M B ∧ ∀ A ∈ S, frobeniusInner M A < α :=
  let ⟨Λ, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hclosed hB
  let ⟨M, hM⟩ := exists_frobeniusInner_eq_of_clm_dual Λ
  ⟨M, α, hM B ▸ hgt, fun A hA ↦ hM A ▸ hlt A hA⟩

/-- Strict Frobenius hyperplane separation specialized to `goldsteinJacobian`. -/
theorem exists_frobenius_strict_sep_of_not_mem_goldsteinJacobian {G : E → F} {δ : ℝ} {x : E}
    (hG : ∀ z ∈ Metric.closedBall x δ, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K G U)
    {B : E →L[ℝ] F} (hB : B ∉ goldsteinJacobian G δ x) :
    ∃ (M : E →L[ℝ] F) (α : ℝ), α < frobeniusInner M B ∧
      ∀ A ∈ goldsteinJacobian G δ x, frobeniusInner M A < α :=
  exists_frobenius_strict_sep_of_not_mem_closed_convex (convex_goldsteinJacobian G δ x)
    (isClosed_goldsteinJacobian hG) hB
end FrobeniusFiniteDim

/-! ### Product and Graph Jacobian API -/

section GraphJacobian
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear graph embedding `v ↦ WithLp.toLp 2 (v, M v)` into `WithLp 2 (E × F)`. -/
noncomputable def graphCLM (M : E →L[ℝ] F) : E →L[ℝ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E).prod M)

/-- Definitional unfolding of `graphCLM`. -/
theorem graphCLM_def (M : E →L[ℝ] F) : graphCLM M =
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ E).prod M) := rfl

/-- Evaluation of `graphCLM M` at `v`. -/
@[simp, grind =] theorem graphCLM_apply (M : E →L[ℝ] F) (v : E) :
    graphCLM M v = WithLp.toLp 2 (v, M v) := rfl

/-- Hilbert-space adjoint formula `(graphCLM M).adjoint (u, w) = u + M.adjoint w`. -/
theorem graphCLM_adjoint_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (M : H₁ →L[ℝ] H₂) (u : H₁) (w : H₂) :
    (graphCLM M).adjoint (WithLp.toLp 2 (u, w)) = u + M.adjoint w :=
  ext_inner_right ℝ fun _ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, graphCLM_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left]; simp [WithLp.prod_inner_apply]

/-- Differentiability equivalence for `x ↦ WithLp.toLp 2 (x, G x)`. -/
theorem differentiableAt_graphLp_iff {G : E → F} {x : E} :
    DifferentiableAt ℝ (fun z ↦ WithLp.toLp 2 (z, G z)) x ↔ DifferentiableAt ℝ G x :=
  ⟨fun h ↦ (WithLp.sndL 2 ℝ E F).differentiableAt.comp x h, fun h ↦
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiableAt.comp x
      (differentiableAt_id.prodMk h)⟩

/-- Fréchet derivative of the $L^2$ graph map at a differentiable point `x`. -/
theorem fderiv_graphLp {G : E → F} {x : E} (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun z ↦ WithLp.toLp 2 (z, G z)) x = graphCLM (fderiv ℝ G x) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk hG.hasFDerivAt)).fderiv

private noncomputable def graphAffineMap : (E →L[ℝ] F) →ᵃ[ℝ] (E →L[ℝ] WithLp 2 (E × F)) where
  toFun := graphCLM
  linear := ContinuousLinearMap.compL ℝ E F (WithLp 2 (E × F))
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp (.inr ℝ E F))
  map_vadd' _ _ := by ext; exact WithLp.ofLp_injective 2 (by simp [vadd_eq_add, graphCLM_apply])

/-- Exact Bouligand limiting Jacobian of the $L^2$ graph map `x ↦ WithLp.toLp 2 (x, G x)`. -/
theorem bouligandJacobian_graphLp (G : E → F) (x : E) :
    bouligandJacobian (fun z ↦ WithLp.toLp 2 (z, G z)) x = graphCLM '' bouligandJacobian G x := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap
  have hcont : Continuous (graphCLM : (E →L[ℝ] F) → (E →L[ℝ] WithLp 2 (E × F))) := by
    rw [show (graphCLM : (E →L[ℝ] F) → _) = fun M ↦ e.comp (.inl ℝ E F) + (e.comp (.inr ℝ E F)).comp
      M by funext M; ext; exact WithLp.ofLp_injective 2 (by simp [graphCLM_apply, e])]
    exact continuous_const.add (ContinuousLinearMap.compL ℝ E F (WithLp 2 (E × F)) _).continuous
  ext N; simp only [mem_image, mem_bouligandJacobian_iff]
  refine ⟨fun ⟨u, hux, hud, huf⟩ ↦ ?_, fun ⟨M, ⟨u, hux, hud, huf⟩, hMN⟩ ↦ hMN ▸ ⟨u, hux, fun k ↦
    differentiableAt_graphLp_iff.2 (hud k), ((hcont.tendsto M).comp huf).congr fun k ↦
      (fderiv_graphLp (hud k)).symm⟩⟩
  have hudG (k : ℕ) := differentiableAt_graphLp_iff.1 (hud k)
  let M : E →L[ℝ] F := (WithLp.sndL 2 ℝ E F).comp N
  have hM : Tendsto (fun k ↦ fderiv ℝ G (u k)) atTop (𝓝 M) :=
    (((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × F)) F (WithLp.sndL 2 ℝ E F)).continuous.tendsto
      N).comp huf).congr fun k ↦ by
        change (WithLp.sndL 2 ℝ E F).comp (fderiv ℝ (fun z ↦ WithLp.toLp 2 (z, G z)) (u k)) = _
        rw [fderiv_graphLp (hudG k)]; ext; rfl
  exact ⟨M, ⟨u, hux, hudG, hM⟩, tendsto_nhds_unique
    (((hcont.tendsto M).comp hM).congr fun k ↦ (fderiv_graphLp (hudG k)).symm) huf⟩

/-- Exact Clarke generalized Jacobian of the $L^2$ graph map `x ↦ WithLp.toLp 2 (x, G x)`. -/
theorem clarkeJacobian_graphLp (G : E → F) (x : E) :
    clarkeJacobian (fun z ↦ WithLp.toLp 2 (z, G z)) x = graphCLM '' clarkeJacobian G x := by
  rw [clarkeJacobian_def, clarkeJacobian_def, bouligandJacobian_graphLp]
  exact (graphAffineMap (E := E) (F := F)).image_convexHull _ |>.symm

/-- Exact `δ`-Goldstein generalized Jacobian of the $L^2$ graph map. -/
theorem goldsteinJacobian_graphLp (G : E → F) (δ : ℝ) (x : E) :
    goldsteinJacobian (fun z ↦ WithLp.toLp 2 (z, G z)) δ x =
      graphCLM '' goldsteinJacobian G δ x := by
  rw [goldsteinJacobian_def, goldsteinJacobian_def, show (⋃ z ∈ Metric.closedBall x δ,
    clarkeJacobian (fun w ↦ WithLp.toLp 2 (w, G w)) z) = graphAffineMap '' (⋃ z ∈
      Metric.closedBall x δ, clarkeJacobian G z) by
        rw [image_iUnion₂]; exact iUnion₂_congr fun z _ ↦ clarkeJacobian_graphLp G z]
  exact (graphAffineMap (E := E) (F := F)).image_convexHull _ |>.symm
end GraphJacobian

/-! ### Nontrivial Witnesses -/

/-- Exact Bouligand limiting Jacobian of `abs : ℝ → ℝ` at `0`: `{id, -id}`. -/
theorem bouligandJacobian_abs_zero : bouligandJacobian (abs : ℝ → ℝ) 0 =
    {ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ} := by
  ext M; simp only [mem_bouligandJacobian_iff, mem_insert_iff, mem_singleton_iff]; constructor
  · rintro ⟨u, _, hud, huf⟩
    refine (isClosed_singleton.union isClosed_singleton).mem_of_tendsto huf (.of_forall fun k ↦ ?_)
    rcases lt_or_gt_of_ne (fun hk : u k = 0 ↦ not_differentiableAt_abs_zero (hk ▸ hud k)) with h | h
    · right; ext; simpa [fderiv_apply_one_eq_deriv] using (hasDerivAt_abs_neg h).deriv
    · left; ext; simpa [fderiv_apply_one_eq_deriv] using (hasDerivAt_abs_pos h).deriv
  · rintro (rfl | rfl)
    · have hp (k : ℕ) := hasDerivAt_abs_pos (inv_add_one_pos k)
      exact ⟨_, tendsto_inv_add_one, fun k ↦ (hp k).differentiableAt, tendsto_const_nhds.congr
        fun k ↦ by ext; simpa [fderiv_apply_one_eq_deriv] using (hp k).deriv.symm⟩
    · have hn (k : ℕ) := hasDerivAt_abs_neg (neg_lt_zero.2 (inv_add_one_pos k))
      exact ⟨fun k ↦ -((k : ℝ) + 1)⁻¹, by simpa using tendsto_inv_add_one.neg, fun k ↦
        (hn k).differentiableAt, tendsto_const_nhds.congr fun k ↦ by
          ext; simpa [fderiv_apply_one_eq_deriv] using (hn k).deriv.symm⟩

/-- Exact Clarke generalized Jacobian of `abs : ℝ → ℝ` at `0`: `{c • id | c ∈ [-1, 1]}`. -/
theorem clarkeJacobian_abs_zero : clarkeJacobian (abs : ℝ → ℝ) 0 =
    (fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) '' Icc (-1) 1 := by
  rw [clarkeJacobian_def, bouligandJacobian_abs_zero]
  let φ : ℝ →ₗ[ℝ] (ℝ →L[ℝ] ℝ) := LinearMap.smulRight LinearMap.id (ContinuousLinearMap.id ℝ ℝ)
  change convexHull ℝ _ = φ '' Icc (-1) 1
  rw [show ({ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) =
      φ '' {-1, 1} by ext; simp [φ, or_comm], ← φ.image_convexHull, convexHull_pair,
      segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Non-Lipschitz sharpness witness: `bouligandJacobian (fun x : ℝ ↦ Real.sqrt |x|) 0 = ∅`. -/
theorem bouligandJacobian_sqrt_abs_zero :
    bouligandJacobian (fun x : ℝ ↦ Real.sqrt |x|) 0 = ∅ := by
  ext M; simp only [mem_bouligandJacobian_iff, mem_empty_iff_false, iff_false]
  rintro ⟨u, hux, hud, huf⟩
  have hsq : (fun x : ℝ ↦ (Real.sqrt |x|) ^ 2) = abs := funext fun x ↦ Real.sq_sqrt (abs_nonneg x)
  have hprod (k : ℕ) : |2 * Real.sqrt |u k| * deriv (fun x : ℝ ↦ Real.sqrt |x|) (u k)| = 1 := by
    have hd1 := ((hud k).hasDerivAt.pow 2).congr_of_eventuallyEq (.of_forall fun x ↦
      (Real.sq_sqrt (abs_nonneg x)).symm) |>.congr_deriv (by simp [pow_one] : _ =
        2 * Real.sqrt |u k| * deriv (fun x : ℝ ↦ Real.sqrt |x|) (u k))
    rcases lt_or_gt_of_ne (fun hk : u k = 0 ↦ not_differentiableAt_abs_zero
      (hsq ▸ (hk ▸ hud k).pow 2)) with h | h
    · rw [hd1.unique (hasDerivAt_abs_neg h)]; norm_num
    · rw [hd1.unique (hasDerivAt_abs_pos h)]; norm_num
  have hlim := (((tendsto_const_nhds (x := (2 : ℝ))).mul (by
      simpa [abs_zero, Real.sqrt_zero] using hux.abs.sqrt)).mul
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto M |>.comp huf).congr
      fun _ ↦ fderiv_apply_one_eq_deriv)).abs
  simp only [mul_zero, zero_mul, abs_zero] at hlim
  exact absurd (tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hprod k).symm))
    (by norm_num)

/-- Non-Lipschitz sharpness witness: `clarkeJacobian (fun x : ℝ ↦ Real.sqrt |x|) 0 = ∅`. -/
theorem clarkeJacobian_sqrt_abs_zero : clarkeJacobian (fun x : ℝ ↦ Real.sqrt |x|) 0 = ∅ := by
  rw [clarkeJacobian_def, bouligandJacobian_sqrt_abs_zero, convexHull_empty]

/-- Positive Frobenius inner product witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem frobeniusInner_id_euclidean_two :
    frobeniusInner (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 2 := by
  rw [frobeniusInner_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)]; simp

/-- Positive 2D Clarke Jacobian witness: `diag(0, 1) ∈ clarkeJacobian (x ↦ (|x₀|, x₁)) 0`. -/
theorem clarkeJacobian_euclidean_abs_pair_zero :
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![|x 0|, x 1]
    (euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![0, 1]) ∈ clarkeJacobian G 0 := by
  intro G
  let D (a : ℝ) := (euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![a, 1])
  have hmk (s : ℝ) (hs : s = 1 ∨ s = -1) : D s ∈ bouligandJacobian G 0 := by
    let u (k : ℕ) : EuclideanSpace ℝ (Fin 2) := (s * ((k : ℝ) + 1)⁻¹) • EuclideanSpace.single 0 1
    have hux : Tendsto u atTop (𝓝 0) := by
      simpa [u] using (tendsto_inv_add_one.const_mul s).smul_const (EuclideanSpace.single 0 (1 : ℝ))
    have hev (k : ℕ) : G =ᶠ[𝓝 (u k)] D s :=
      Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_const.mul
        (EuclideanSpace.proj 0).continuous)).mem_nhds (by
          change 0 < s * (u k 0); simp only [u, PiLp.smul_apply, EuclideanSpace.single,
            PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one]
          rcases hs with rfl | rfl <;> norm_num <;> positivity)) fun z hz ↦ by
        ext i; fin_cases i
        · rcases hs with rfl | rfl
          · simp [G, D, abs_of_pos (show 0 < z 0 by simpa using hz), Matrix.mulVec_diagonal]
          · simp [G, D, abs_of_neg (show z 0 < 0 by linarith [show 0 < -z 0 by simpa using hz]),
              Matrix.mulVec_diagonal]
        · simp [G, D, Matrix.mulVec_diagonal]
    exact ⟨u, hux, fun k ↦ (D s).differentiableAt.congr_of_eventuallyEq (hev k),
      tendsto_const_nhds.congr fun k ↦ by rw [(hev k).fderiv_eq, ContinuousLinearMap.fderiv]⟩
  have hmid : D 0 = (1 / 2 : ℝ) • D 1 + (1 / 2 : ℝ) • D (-1) :=
    (euclideanCLMToMatrix 2 2).injective <| by
      simp only [D, map_add, map_smul, LinearEquiv.apply_symm_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  change D 0 ∈ _; rw [hmid]; exact convex_clarkeJacobian G 0
    (bouligandJacobian_subset_clarkeJacobian G 0 (hmk 1 (.inl rfl)))
    (bouligandJacobian_subset_clarkeJacobian G 0 (hmk (-1) (.inr rfl)))
    (by norm_num) (by norm_num) (by norm_num)
end VariationalAnalysis
