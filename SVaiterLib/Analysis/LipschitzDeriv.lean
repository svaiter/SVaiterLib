import Mathlib

/-!
# Maps with a Lipschitz derivative

Generic facts on real normed spaces:

* transfer of Lipschitz bounds between `iteratedFDeriv ℝ (n + 1) f` and `iteratedFDeriv ℝ n (fderiv ℝ f)`
  (`lipschitzWith_iteratedFDeriv_succ_iff`), hence from `iteratedFDeriv ℝ 1 f` / `iteratedFDeriv ℝ 2 f` to
  `fderiv ℝ f` / `fderiv ℝ (fderiv ℝ f)`;
* the **quadratic Taylor bound** `‖f q - f p - f'(p)(q - p)‖ ≤ L/2 ‖q - p‖²` for a map whose derivative is
  `L`-Lipschitz (`norm_sub_sub_fderiv_le`), and conversely differentiability from a quadratic remainder
  (`hasFDerivAt_of_norm_sub_le_sq`);
* bounds for differences of products of continuous linear maps (`norm_comp_sub_comp_le`,
  `norm_apply_sub_apply_le`), for evaluation maps (`norm_clm_apply_le`) and for trilinear maps
  (`norm_apply_three_le`), and the third derivative as a trilinear map (`fderiv_fderiv_fderiv_apply_eq`).

Originally developed for the formalization of M. Dagréou et al., arXiv:2201.13409v4
(https://github.com/svaiter/dagreou2022bilevel).
-/

open scoped Topology
open Filter Set Asymptotics

namespace SVaiterLib

noncomputable section

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ## Lipschitz bounds: from `iteratedFDeriv` to iterated `fderiv` -/

/-- `∇^{n+1} f` is `L`-Lipschitz iff `∇^n (∇f)` is: the two differ by a linear isometry. -/
theorem lipschitzWith_iteratedFDeriv_succ_iff {L : NNReal} {n : ℕ} {f : V → W} :
    LipschitzWith L (iteratedFDeriv ℝ (n + 1) f) ↔ LipschitzWith L (iteratedFDeriv ℝ n (fderiv ℝ f)) := by
  have key : ∀ p q : V, dist (iteratedFDeriv ℝ (n + 1) f p) (iteratedFDeriv ℝ (n + 1) f q)
      = dist (iteratedFDeriv ℝ n (fderiv ℝ f) p) (iteratedFDeriv ℝ n (fderiv ℝ f) q) := by
    intro p q
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    exact LinearIsometryEquiv.dist_map _ _ _
  simp only [lipschitzWith_iff_dist_le_mul, key]

/-- `∇⁰ f` is `L`-Lipschitz iff `f` is. -/
theorem lipschitzWith_iteratedFDeriv_zero_iff {L : NNReal} {f : V → W} :
    LipschitzWith L (iteratedFDeriv ℝ 0 f) ↔ LipschitzWith L f := by
  have key : ∀ p q : V, dist (iteratedFDeriv ℝ 0 f p) (iteratedFDeriv ℝ 0 f q) = dist (f p) (f q) := by
    intro p q
    rw [iteratedFDeriv_zero_eq_comp]
    exact LinearIsometryEquiv.dist_map _ _ _
  simp only [lipschitzWith_iff_dist_le_mul, key]

/-- An `L`-Lipschitz `iteratedFDeriv ℝ 1 f` makes `fderiv ℝ f` `L`-Lipschitz. -/
theorem lipschitzWith_fderiv_of_iteratedFDeriv_one {L : NNReal} {f : V → W}
    (h : LipschitzWith L (iteratedFDeriv ℝ 1 f)) : LipschitzWith L (fderiv ℝ f) :=
  lipschitzWith_iteratedFDeriv_zero_iff.1 (lipschitzWith_iteratedFDeriv_succ_iff.1 h)

/-- An `L`-Lipschitz `iteratedFDeriv ℝ 2 f` makes `fderiv ℝ (fderiv ℝ f)` `L`-Lipschitz. -/
theorem lipschitzWith_fderiv_fderiv_of_iteratedFDeriv_two {L : NNReal} {f : V → W}
    (h : LipschitzWith L (iteratedFDeriv ℝ 2 f)) : LipschitzWith L (fderiv ℝ (fderiv ℝ f)) :=
  lipschitzWith_fderiv_of_iteratedFDeriv_one (lipschitzWith_iteratedFDeriv_succ_iff.1 h)

/-- A `C²` map has a differentiable derivative. -/
theorem differentiable_fderiv_of_contDiff_two {f : V → W} (h : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

/-- A `C³` map has a differentiable second derivative. -/
theorem differentiable_fderiv_fderiv_of_contDiff_three {f : V → W} (h : ContDiff ℝ 3 f) :
    Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
  ((h.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)

/-- The third iterated `fderiv`, applied to `a, b, c`, is `iteratedFDeriv ℝ 3 f q ![a, b, c]`. -/
theorem fderiv_fderiv_fderiv_apply_eq {f : V → ℝ} (q a b c : V) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) q a b c = iteratedFDeriv ℝ 3 f q ![a, b, c] := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

/-! ## Taylor bound and differentiability from a quadratic remainder -/

/-- **Quadratic Taylor bound.** If `f` has derivative `f'` everywhere and `f'` is `L`-Lipschitz, then
`‖f q - f p - f'(p)(q - p)‖ ≤ L/2 ‖q - p‖²`. -/
theorem norm_sub_sub_fderiv_le {f : V → W} {f' : V → V →L[ℝ] W} {L : ℝ}
    (hf : ∀ p, HasFDerivAt f (f' p) p) (hL : ∀ p q, ‖f' p - f' q‖ ≤ L * ‖p - q‖) (p q : V) :
    ‖f q - f p - f' p (q - p)‖ ≤ L / 2 * ‖q - p‖ ^ 2 := by
  set h := q - p with hh
  let φ : ℝ → W := fun t => f (p + t • h) - f p - t • f' p h
  have hφ : ∀ t, HasDerivAt φ (f' (p + t • h) h - f' p h) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ => p + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add p
    have h1 : HasDerivAt (fun s : ℝ => f (p + s • h)) (f' (p + t • h) h) t :=
      (hf (p + t • h)).comp_hasDerivAt t hpath
    have h2 : HasDerivAt (fun s : ℝ => s • f' p h) (f' p h) t := by
      simpa using (hasDerivAt_id t).smul_const (f' p h)
    exact (h1.sub_const (f p)).sub h2
  have hB : ∀ t, HasDerivAt (fun t : ℝ => L / 2 * ‖h‖ ^ 2 * t ^ 2) (L * ‖h‖ ^ 2 * t) t := by
    intro t
    have := (hasDerivAt_pow 2 t).const_mul (L / 2 * ‖h‖ ^ 2)
    convert this using 1
    push_cast; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ) (a := 0) (b := 1)
    (f' := fun t => f' (p + t • h) h - f' p h)
    (fun t _ => (hφ t).continuousAt.continuousWithinAt)
    (fun t _ => (hφ t).hasDerivWithinAt) (B := fun t => L / 2 * ‖h‖ ^ 2 * t ^ 2)
    (by simp [φ]) hB
    (by
      intro t ht
      rw [← sub_apply]
      calc ‖(f' (p + t • h) - f' p) h‖ ≤ ‖f' (p + t • h) - f' p‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖p + t • h - p‖ * ‖h‖ := by gcongr; exact hL _ _
        _ = L * ‖h‖ ^ 2 * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring)
    (right_mem_Icc.2 zero_le_one)
  simpa [φ, hh] using key

/-- A map with a quadratic remainder `‖f (x + k) - f x - f' k‖ ≤ C ‖k‖²` is differentiable at `x`, with
derivative `f'`. -/
theorem hasFDerivAt_of_norm_sub_le_sq {f : V → W} {f' : V →L[ℝ] W} {x : V} {C : ℝ}
    (h : ∀ k, ‖f (x + k) - f x - f' k‖ ≤ C * ‖k‖ ^ 2) : HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun k => f (x + k) - f x - f' k) =O[𝓝 0] (fun k : V => ‖k‖ ^ 2) :=
    IsBigO.of_bound C (Eventually.of_forall fun k => by simpa using h k)
  exact h1.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-! ## Products of continuous linear maps -/

/-- `‖A ∘ B - A' ∘ B'‖ ≤ ‖A - A'‖ ‖B‖ + ‖A'‖ ‖B - B'‖`. -/
theorem norm_comp_sub_comp_le (A A' : V →L[ℝ] W) (B B' : U →L[ℝ] V) :
    ‖A.comp B - A'.comp B'‖ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ := by
  have e : A.comp B - A'.comp B' = (A - A').comp B + A'.comp (B - B') := by
    ext v; simp
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

/-- `‖A v - A' v'‖ ≤ ‖A - A'‖ ‖v‖ + ‖A'‖ ‖v - v'‖`. -/
theorem norm_apply_sub_apply_le (A A' : V →L[ℝ] W) (v v' : V) :
    ‖A v - A' v'‖ ≤ ‖A - A'‖ * ‖v‖ + ‖A'‖ * ‖v - v'‖ := by
  have e : A v - A' v' = (A - A') v + A' (v - v') := by simp
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.le_opNorm _ _))

/-- The evaluation map `T ↦ T v` has norm at most `‖v‖`. -/
theorem norm_clm_apply_le (v : V) : ‖ContinuousLinearMap.apply ℝ W v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]; exact T.le_opNorm v

/-- `‖T(a, b, c)‖ ≤ ‖T‖ ‖a‖ ‖b‖ ‖c‖` for a continuous trilinear map `T`. -/
theorem norm_apply_three_le (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) W) (a b c : V) :
    ‖T ![a, b, c]‖ ≤ ‖T‖ * (‖a‖ * ‖b‖ * ‖c‖) := by
  refine (T.le_opNorm _).trans ?_
  gcongr
  rw [Fin.prod_univ_three]
  rfl

end

end SVaiterLib
