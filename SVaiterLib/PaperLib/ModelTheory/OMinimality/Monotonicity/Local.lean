/- Ported to SVaiterLib from PaperLib (google-deepmind/formal-papers, Apache-2.0), commit
b2c4f738f3933a9eb0929fd7f27a98fd92eaa729, file `PaperLib/ModelTheory/OMinimality/Monotonicity/Local.lean`:
https://github.com/google-deepmind/formal-papers/blob/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729/PaperLib/ModelTheory/OMinimality/Monotonicity/Local.lean
Changes: `PaperLib.*` imports renamed to `SVaiterLib.PaperLib.*`; anything else is listed below. -/
module

public import SVaiterLib.PaperLib.ModelTheory.OMinimality.Monotonicity.Defs

import SVaiterLib.PaperLib.ModelTheory.OMinimality.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Local Monotonicity Dichotomies for Unary Definable Functions

Local constant-or-injective subinterval extraction, elimination of local up-down oscillation,
local strict monotonicity extraction from injectivity, and the local monotonicity dichotomy on
open intervals in densely ordered o-minimal structures.

## Main declarations

- `FirstOrder.Language.strictMonoOn_of_local_up_up_isOpenIntervalOrRay`.
- `FirstOrder.Language.exists_const_or_injOn_Ioo_of_definableFun`,
  `FirstOrder.Language.exists_const_or_injOn_Ioo`.
- `FirstOrder.Language.exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn_definableFun`,
  `FirstOrder.Language.exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn`.
- `FirstOrder.Language.exists_isConstOrStrictMonoOn_Ioo_of_definableFun`,
  `FirstOrder.Language.exists_isConstOrStrictMonoOn_Ioo`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section LocalHelpers

private lemma definable_congr {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {s t : Set (α → M)} (hs : A.Definable L s) (h : ∀ v, v ∈ s ↔ v ∈ t) : A.Definable L t :=
  (Set.ext h) ▸ hs

private lemma def₁_of_def {L : Language} {M : Type*} [L.Structure M] {A : Set M} {P : M → Prop}
    (h : A.Definable L {v : Fin 1 → M | P (v 0)}) : A.Definable₁ L {x : M | P x} := h

private lemma def₁_congr {L : Language} {M : Type*} [L.Structure M] {A : Set M} {P : M → Prop}
    {s : Set (Fin 1 → M)} (hs : A.Definable L s) (h : ∀ v, v ∈ s ↔ P (v 0)) :
    A.Definable₁ L {x : M | P x} := definable_congr hs h

private lemma def_and {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P Q : (α → M) → Prop} (hP : A.Definable L {v | P v}) (hQ : A.Definable L {v | Q v}) :
    A.Definable L {v | P v ∧ Q v} := hP.inter hQ

private lemma def_imp {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P Q : (α → M) → Prop} (hP : A.Definable L {v | P v}) (hQ : A.Definable L {v | Q v}) :
    A.Definable L {v | P v → Q v} := definable_congr (hP.himp hQ) fun _ ↦ Iff.rfl

private lemma def₁_inter {L : Language} {M : Type*} [L.Structure M] {A S₁ S₂ : Set M}
    (h₁ : A.Definable₁ L S₁) (h₂ : A.Definable₁ L S₂) : A.Definable₁ L (S₁ ∩ S₂) := h₁.inter h₂

private lemma defProj {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*} (i : α) :
    A.DefinableFun L (fun v : α → M ↦ v i) := Set.DefinableFun.proj L

private lemma definableFun_comp₁ {L : Language} {M : Type*} [L.Structure M] {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {α : Type*} {g : (α → M) → M}
    (hg : A.DefinableFun L g) : A.DefinableFun L (fun v : α → M ↦ f (g v)) :=
  hf.comp (g := fun v (_ : Fin 1) ↦ g v) (fun _ ↦ hg)

private lemma definable_mem_of_definable₁ {L : Language} {M : Type*} [L.Structure M] {A S : Set M}
    (hS : A.Definable₁ L S) {α : Type*} {g : (α → M) → M} (hg : A.DefinableFun L g) :
    A.Definable L {v : α → M | g v ∈ S} :=
  hS.preimage_map (F := fun v (_ : Fin 1) ↦ g v) (fun _ ↦ hg)

private lemma definable_exists₁ {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P : (α → M) → M → Prop}
    (hP : A.Definable L {w : α ⊕ Fin 1 → M | P (w ∘ Sum.inl) (w (Sum.inr 0))}) :
    A.Definable L {v : α → M | ∃ y : M, P v y} :=
  definable_congr hP.exists_of_finite fun _ ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, hy⟩⟩

private lemma definable_forall₁ {L : Language} {M : Type*} [L.Structure M] {A : Set M} {α : Type*}
    {P : (α → M) → M → Prop}
    (hP : A.Definable L {w : α ⊕ Fin 1 → M | P (w ∘ Sum.inl) (w (Sum.inr 0))}) :
    A.Definable L {v : α → M | ∀ y : M, P v y} :=
  definable_congr hP.forall_of_finite fun _ ↦ ⟨fun h y ↦ h (fun _ ↦ y), fun h u ↦ h (u 0)⟩

private lemma dual_bridge_le {L : Language} {M N : Type*} [LinearOrder M] [LinearOrder N]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] (e : N ≃ M)
    (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u)
    {α : Type*} {t₁ t₂ : (α → M) → M} (ht₁ : (Set.univ : Set M).DefinableFun L t₁)
    (ht₂ : (Set.univ : Set M).DefinableFun L t₂) :
    (Set.univ : Set M).Definable L {v : α → M | e.symm (t₁ v) ≤ e.symm (t₂ v)} :=
  he.elim (fun h ↦ definable_congr (ht₁.definable_le ht₂) fun _ ↦ by simp [h])
    fun h ↦ definable_congr (ht₂.definable_le ht₁) fun _ ↦ by simp [h]

private lemma dual_bridge_lt {L : Language} {M N : Type*} [LinearOrder M] [LinearOrder N]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] (e : N ≃ M)
    (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u)
    {α : Type*} {t₁ t₂ : (α → M) → M} (ht₁ : (Set.univ : Set M).DefinableFun L t₁)
    (ht₂ : (Set.univ : Set M).DefinableFun L t₂) :
    (Set.univ : Set M).Definable L {v : α → M | e.symm (t₁ v) < e.symm (t₂ v)} :=
  definable_congr (dual_bridge_le e he ht₂ ht₁).compl fun _ ↦ not_le

private lemma exists_Ioo_right_disjoint_of_finite {M : Type*} [LinearOrder M] [DenselyOrdered M]
    {x b : M} (hxb : x < b) {F : Set M} (hF : F.Finite) :
    ∃ u ∈ Set.Ioo x b, Disjoint (Set.Ioo x u) F := by
  classical
  have hFI : (F ∩ Set.Ioo x b).Finite := hF.inter_of_left _
  rcases (F ∩ Set.Ioo x b).eq_empty_or_nonempty with hemp | hne
  · obtain ⟨u, hxu, hub⟩ := exists_between hxb
    exact ⟨u, ⟨hxu, hub⟩, disjoint_left.mpr fun z hz hzF ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp z) ⟨hzF, hz.1, hz.2.trans hub⟩⟩
  · let m := hFI.toFinset.min' (hFI.toFinset_nonempty.mpr hne)
    have hm : m ∈ F ∩ Set.Ioo x b := hFI.mem_toFinset.mp (Finset.min'_mem _ _)
    exact ⟨m, hm.2, disjoint_left.mpr fun z hz hzF ↦ hz.2.not_ge
      (Finset.min'_le _ z (hFI.mem_toFinset.mpr ⟨hzF, hz.1, hz.2.trans hm.2.2⟩))⟩

private lemma exists_Ioo_left_disjoint_of_finite {M : Type*} [LinearOrder M] [DenselyOrdered M]
    {a x : M} (hax : a < x) {F : Set M} (hF : F.Finite) :
    ∃ w ∈ Set.Ioo a x, Disjoint (Set.Ioo w x) F := by
  obtain ⟨u, hu, hdisj⟩ := exists_Ioo_right_disjoint_of_finite
    (show OrderDual.toDual x < OrderDual.toDual a from hax) (hF.image OrderDual.toDual)
  exact ⟨OrderDual.ofDual u, ⟨hu.2, hu.1⟩, disjoint_left.mpr fun z hz hzF ↦
    disjoint_left.mp hdisj (show OrderDual.toDual z ∈ Set.Ioo (OrderDual.toDual x) u from
      ⟨hz.2, hz.1⟩) ⟨z, hzF, rfl⟩⟩

end LocalHelpers

section LocalMonotonicity
variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- If `e.symm ∘ f` is locally strictly increasing on both sides of every point of an open interval
or ray `J`, then `e.symm ∘ f` is globally `StrictMonoOn` on `J`. -/
theorem strictMonoOn_of_local_up_up_isOpenIntervalOrRay {N : Type*} [LinearOrder N]
    {f : M → M} (hfu : (Set.univ : Set M).DefinableFun L (fun v : Fin 1 → M ↦ f (v 0)))
    (e : N ≃ M) (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u)
    {J : Set M} (hJ : J.IsOpenIntervalOrRay)
    (hB : ∀ x ∈ J, (∃ w < x, ∀ y ∈ J ∩ Set.Ioo w x, e.symm (f y) < e.symm (f x)) ∧
      (∃ u > x, ∀ y ∈ J ∩ Set.Ioo x u, e.symm (f x) < e.symm (f y))) :
    StrictMonoOn (e.symm ∘ f) J := by
  have hJord := hJ.ordConnected
  intro x hx y₀ hy₀ hxy₀
  by_contra! hgy₀
  let T : Set M := (J ∩ Set.Ioi x) ∩ {y : M | e.symm (f y) ≤ e.symm (f x)}
  have hTdef : (Set.univ : Set M).Definable₁ L T :=
    def₁_inter (def₁_inter (definable₁_isOpenIntervalOrRay hJ)
      (def₁_of_def ((L.definableFun_const _ (mem_univ x)).definable_lt (defProj (0 : Fin 1)))))
      (def₁_of_def (dual_bridge_le e he (definableFun_comp₁ hfu (defProj (0 : Fin 1)))
        (L.definableFun_const _ (mem_univ (f x)))))
  have hy₀T : y₀ ∈ T := ⟨⟨hy₀, hxy₀⟩, hgy₀⟩
  obtain ⟨u_x, hux_gt, hux_lt⟩ := (hB x hx).2
  obtain ⟨u₁, hxu₁, hu₁_r⟩ := exists_between (lt_min hxy₀ hux_gt)
  have hu₁_lb : u₁ ∈ lowerBounds T := fun y hy ↦ le_of_not_gt fun hyu ↦
    (hux_lt y ⟨hy.1.1, hy.1.2, hyu.trans (lt_min_iff.mp hu₁_r).2⟩).not_ge hy.2
  obtain ⟨s, hs⟩ := exists_isGLB_of_definable₁ hTdef ⟨y₀, hy₀T⟩ ⟨u₁, hu₁_lb⟩
  have hxs : x < s := hxu₁.trans_le (hs.2 hu₁_lb)
  have hs_y₀ : s ≤ y₀ := hs.1 hy₀T
  have hsJ : s ∈ J := hJord.out hx hy₀ ⟨hxs.le, hs_y₀⟩
  obtain ⟨⟨w_s, hws_lt, hws_rel⟩, ⟨u_s, hus_gt, hus_rel⟩⟩ := hB s hsJ
  obtain ⟨y₁, hy₁_l, hy₁_r⟩ := exists_between (max_lt hxs hws_lt)
  have hy₁J : y₁ ∈ J := hJord.out hx hsJ ⟨(max_lt_iff.mp hy₁_l).1.le, hy₁_r.le⟩
  have hgxs : e.symm (f x) < e.symm (f s) :=
    (lt_of_not_ge fun hle ↦ hy₁_r.not_ge (hs.1 ⟨⟨hy₁J, (max_lt_iff.mp hy₁_l).1⟩, hle⟩)).trans
      (hws_rel y₁ ⟨hy₁J, (max_lt_iff.mp hy₁_l).2, hy₁_r⟩)
  have hsy₀_lt : s < y₀ := lt_of_le_of_ne hs_y₀ fun h ↦ hgxs.not_ge (h ▸ hgy₀)
  obtain ⟨u₂, hsu₂, hu₂_r⟩ := exists_between (lt_min hsy₀_lt hus_gt)
  refine hsu₂.not_ge (hs.2 fun y hy ↦ ?_)
  have hsy : s < y := lt_of_le_of_ne (hs.1 hy) fun h ↦ hgxs.not_ge (h ▸ hy.2)
  exact le_of_not_gt fun hyu ↦
    (hgxs.trans (hus_rel y ⟨hy.1.1, hsy, hyu.trans (lt_min_iff.mp hu₂_r).2⟩)).not_ge hy.2

/-- **Local constant-or-injective subinterval extraction** (`DefinableFun` form). -/
theorem exists_const_or_injOn_Ioo_of_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {a b : M} (hab : a < b) :
    ∃ c d : M, a ≤ c ∧ c < d ∧ d ≤ b ∧
      ((∃ y : M, ∀ x ∈ Set.Ioo c d, f x = y) ∨ Set.InjOn f (Set.Ioo c d)) := by
  classical
  have hfu := hf.mono (subset_univ A)
  have hIdef := definable₁_isOpenIntervalOrRay (L := L) (.Ioo a b)
  have hfib_def : ∀ y : M, (Set.univ : Set M).Definable₁ L (Set.Ioo a b ∩ f ⁻¹' {y}) := fun y ↦
    def₁_inter hIdef
      (def₁_of_def ((definableFun_comp₁ hfu (defProj (0 : Fin 1))).ofPred_eq
        (L.definableFun_const _ (mem_univ y))))
  by_cases hinf_fib : ∃ y : M, (Set.Ioo a b ∩ f ⁻¹' {y}).Infinite
  · obtain ⟨y, hy⟩ := hinf_fib
    obtain ⟨c, d, hcd, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ (hfib_def y)).mp hy
    obtain ⟨hac, hdb⟩ := (Ioo_subset_Ioo_iff hcd).mp (hsub.trans inter_subset_left)
    exact ⟨c, d, hac, hcd, hdb, Or.inl ⟨y, fun x hx ↦ (hsub hx).2⟩⟩
  · push Not at hinf_fib
    have himg_inf : (f '' Set.Ioo a b).Infinite := fun hfin ↦
      Set.Ioo_infinite hab ((hfin.biUnion fun y _ ↦ hinf_fib y).subset fun x hx ↦
        mem_biUnion ⟨x, hx, rfl⟩ ⟨hx, rfl⟩)
    obtain ⟨y₁, y₂, hy₁₂, hy_sub⟩ :=
      (infinite_iff_exists_Ioo_subset_of_definable₁ (definable₁_image hfu hIdef)).mp himg_inf
    let S : Set M := (Set.Ioo a b ∩ {x : M | f x ∈ Set.Ioo y₁ y₂}) ∩
      {x : M | ∀ z : M, z ∈ Set.Ioo a b ∧ f z = f x → x ≤ z}
    have hmin : (Set.univ : Set M).Definable₁ L
        {x : M | ∀ z : M, z ∈ Set.Ioo a b ∧ f z = f x → x ≤ z} :=
      def₁_congr (definable_forall₁ <| def_imp
        (def_and (definable_mem_of_definable₁ hIdef (defProj (Sum.inr 0)))
          ((definableFun_comp₁ hfu (defProj (Sum.inr 0))).ofPred_eq
            (definableFun_comp₁ hfu (defProj (Sum.inl 0)))))
        ((defProj (Sum.inl 0)).definable_le (defProj (Sum.inr 0)))) fun _ ↦ Iff.rfl
    have hSdef : (Set.univ : Set M).Definable₁ L S := def₁_inter (def₁_inter hIdef
      (def₁_of_def (definable_mem_of_definable₁ (definable₁_isOpenIntervalOrRay (.Ioo y₁ y₂))
        (definableFun_comp₁ hfu (defProj (0 : Fin 1)))))) hmin
    have hSinj : Set.InjOn f S := fun x₁ hx₁ x₂ hx₂ heq ↦
      le_antisymm (hx₁.2 x₂ ⟨hx₂.1.1, heq.symm⟩) (hx₂.2 x₁ ⟨hx₁.1.1, heq⟩)
    have hSsurj : Set.Ioo y₁ y₂ ⊆ f '' S := fun y hy ↦ by
      obtain ⟨x_w, hx_w, hfx_w⟩ := hy_sub hy
      let sF := (hinf_fib y).toFinset
      let x₀ := sF.min' ((hinf_fib y).toFinset_nonempty.mpr ⟨x_w, hx_w, hfx_w⟩)
      obtain ⟨hx₀_I, hfx₀⟩ := (hinf_fib y).mem_toFinset.mp (Finset.min'_mem sF _)
      exact ⟨x₀, ⟨⟨hx₀_I, show f x₀ ∈ Set.Ioo y₁ y₂ from hfx₀.symm ▸ hy⟩, fun z hz ↦
        Finset.min'_le sF z ((hinf_fib y).mem_toFinset.mpr ⟨hz.1, hz.2.trans hfx₀⟩)⟩, hfx₀⟩
    have hSinf : S.Infinite := fun hSfin ↦ Set.Ioo_infinite hy₁₂ ((hSfin.image f).subset hSsurj)
    obtain ⟨c, d, hcd, hcd_sub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hSdef).mp hSinf
    obtain ⟨hac, hdb⟩ := (Ioo_subset_Ioo_iff hcd).mp (hcd_sub.trans fun _ hx ↦ hx.1.1)
    exact ⟨c, d, hac, hcd, hdb, Or.inr (hSinj.mono hcd_sub)⟩

/-- **Local constant-or-injective subinterval extraction** (graph form). -/
theorem exists_const_or_injOn_Ioo {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {a b : M} (hab : a < b) :
    ∃ c d : M, a ≤ c ∧ c < d ∧ d ≤ b ∧
      ((∃ y : M, ∀ x ∈ Set.Ioo c d, f x = y) ∨ Set.InjOn f (Set.Ioo c d)) :=
  exists_const_or_injOn_Ioo_of_definableFun (definable₂_graph_iff_definableFun.mp hf) hab

private lemma exists_right_record_of_bdd_up_down {N : Type*} [LinearOrder N] [DenselyOrdered N]
    {f : M → M} (hfu : (Set.univ : Set M).DefinableFun L (fun v : Fin 1 → M ↦ f (v 0)))
    (e : N ≃ M) (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u)
    {c' d' p : M} {r₂ : N} (hp : p ∈ Set.Ioo c' d') (hinj : Set.InjOn f (Set.Ioo c' d'))
    (hbdd' : ∀ x ∈ Set.Ioo c' d', e.symm (f x) < r₂)
    (hR : ∀ x ∈ Set.Ioo c' d', ∃ u ∈ Set.Ioo x d', ∀ y ∈ Set.Ioo x u, e.symm (f y) < e.symm (f x))
    (hex_ge : ∃ y₀ ∈ Set.Ioo p d', e.symm (f p) ≤ e.symm (f y₀)) :
    ∃ s ∈ Set.Ioo p d', ∀ y ∈ Set.Ioo s d', e.symm (f y) < e.symm (f s) := by
  classical
  let g : M → N := e.symm ∘ f
  have hIpd_def := definable₁_isOpenIntervalOrRay (L := L) (.Ioo p d')
  obtain ⟨μ, hμ⟩ : ∃ q : N, IsLUB (g '' Set.Ioo p d') q :=
    image_comp e.symm f (Set.Ioo p d') ▸ dual_bridge_lub e he (definable₁_image hfu hIpd_def)
      ((Set.nonempty_Ioo.mpr hp.2).image f) ⟨r₂, by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact (hbdd' t ⟨hp.1.trans ht.1, ht.2⟩).le⟩
  obtain ⟨y₀, hy₀, hgp_le_y₀⟩ := hex_ge
  have hgp_lt_μ : g p < μ := (lt_of_le_of_ne hgp_le_y₀ (mt (fun heq ↦
    hinj hp ⟨hp.1.trans hy₀.1, hy₀.2⟩ (e.symm.injective heq)) hy₀.1.ne)).trans_le
    (hμ.1 ⟨y₀, hy₀, rfl⟩)
  by_cases hex_eq : ∃ s ∈ Set.Ioo p d', g s = μ
  · obtain ⟨s, hs_pd, hgs⟩ := hex_eq
    have hsJ' : s ∈ Set.Ioo c' d' := ⟨hp.1.trans hs_pd.1, hs_pd.2⟩
    exact ⟨s, hs_pd, fun y hy ↦ lt_of_le_of_ne
      (show g y ≤ g s from hgs ▸ hμ.1 ⟨y, ⟨hs_pd.1.trans hy.1, hy.2⟩, rfl⟩)
      (mt (fun heq ↦ hinj ⟨hsJ'.1.trans hy.1, hy.2⟩ hsJ' (e.symm.injective heq)) hy.1.ne')⟩
  · push Not at hex_eq
    have hlt_μ : ∀ t ∈ Set.Ioo p d', g t < μ := fun t ht ↦
      lt_of_le_of_ne (hμ.1 ⟨t, ht, rfl⟩) (hex_eq t ht)
    let LRec : Set M := Set.Ioo p d' ∩ {t : M | ∀ z : M, (p < z ∧ z < t) → g z < g t}
    have hLRec_def : (Set.univ : Set M).Definable₁ L LRec :=
      def₁_inter hIpd_def <| def₁_of_def <| definable_forall₁ <| def_imp
        (def_and
          ((L.definableFun_const (Fin 1 ⊕ Fin 1) (mem_univ p)).definable_lt (defProj (Sum.inr 0)))
          (definable_lt_coords (L := L) Set.univ (α := Fin 1 ⊕ Fin 1) (Sum.inr 0) (Sum.inl 0)))
        (dual_bridge_lt e he (definableFun_comp₁ hfu (defProj (Sum.inr 0)))
          (definableFun_comp₁ hfu (defProj (Sum.inl 0))))
    have hstep : ∀ r ∈ Set.Ioo (g p) μ, ∃ t ∈ LRec, r < g t := fun r hr ↦ by
      let Ar : Set M := Set.Ioo p d' ∩ {t : M | r < g t}
      have hAr_def : (Set.univ : Set M).Definable₁ L Ar := def₁_inter hIpd_def
        (def₁_congr (dual_bridge_lt e he (L.definableFun_const _ (mem_univ (e r)))
          (definableFun_comp₁ hfu (defProj (0 : Fin 1)))) fun _ ↦ by simp; rfl)
      have hAr_ne : Ar.Nonempty := by_contra fun hn ↦ hr.2.not_ge <| hμ.2 <| by
        rintro _ ⟨t, ht, rfl⟩; exact not_lt.mp fun hgt ↦ hn ⟨t, ht, hgt⟩
      obtain ⟨t₀, ht₀⟩ := hAr_ne
      obtain ⟨u_p, hu_p, hup_lt⟩ := hR p hp
      obtain ⟨u₁, hpu₁, hu₁_m⟩ := exists_between (lt_min ht₀.1.1 hu_p.1)
      have hu₁_lb : u₁ ∈ lowerBounds Ar := fun t ht ↦ le_of_not_gt fun htu₁ ↦
        (hr.1.trans ht.2).not_gt (hup_lt t ⟨ht.1.1, htu₁.trans (lt_min_iff.mp hu₁_m).2⟩)
      obtain ⟨t_star, hts⟩ := exists_isGLB_of_definable₁ hAr_def ⟨t₀, ht₀⟩ ⟨u₁, hu₁_lb⟩
      have hts_pd : t_star ∈ Set.Ioo p d' :=
        ⟨hpu₁.trans_le (hts.2 hu₁_lb), (hts.1 ht₀).trans_lt ht₀.1.2⟩
      have hr_lt : r < g t_star := lt_of_not_ge fun hle ↦ by
        have hts_t₀ : t_star < t₀ := lt_of_le_of_ne (hts.1 ht₀) fun h ↦ hle.not_gt (h ▸ ht₀.2)
        obtain ⟨u_t, hu_t, hut_lt⟩ := hR t_star ⟨hp.1.trans hts_pd.1, hts_pd.2⟩
        obtain ⟨u₂, htsu₂, hu₂_m⟩ := exists_between (lt_min hts_t₀ hu_t.1)
        refine htsu₂.not_ge (hts.2 fun t ht ↦ le_of_not_gt fun htu₂ ↦ ?_)
        have htst : t_star < t := lt_of_le_of_ne (hts.1 ht) fun h ↦ hle.not_gt (h ▸ ht.2)
        exact (hut_lt t ⟨htst, htu₂.trans (lt_min_iff.mp hu₂_m).2⟩).not_gt (hle.trans_lt ht.2)
      exact ⟨t_star, ⟨hts_pd, fun z hz ↦ (not_lt.mp fun hzr ↦ hz.2.not_ge
        (hts.1 ⟨⟨hz.1, hz.2.trans hts_pd.2⟩, hzr⟩)).trans_lt hr_lt⟩, hr_lt⟩
    have hLRec_inf : LRec.Infinite := fun hfin ↦ by
      have himg : (g '' LRec ∩ Set.Ioo (g p) μ).Finite := (hfin.image g).inter_of_left _
      rcases (g '' LRec ∩ Set.Ioo (g p) μ).eq_empty_or_nonempty with hemp | hne
      · obtain ⟨r, hr⟩ := exists_between hgp_lt_μ
        obtain ⟨t, htL, hrt⟩ := hstep r hr
        exact (Set.eq_empty_iff_forall_notMem.mp hemp (g t))
          ⟨⟨t, htL, rfl⟩, hr.1.trans hrt, hlt_μ t htL.1⟩
      · let m := himg.toFinset.max' (himg.toFinset_nonempty.mpr hne)
        have hm : m ∈ g '' LRec ∩ Set.Ioo (g p) μ := himg.mem_toFinset.mp (Finset.max'_mem _ _)
        obtain ⟨r, hmr, hrμ⟩ := exists_between hm.2.2
        obtain ⟨t, htL, hrt⟩ := hstep r ⟨hm.2.1.trans hmr, hrμ⟩
        exact (hmr.trans hrt).not_ge (Finset.le_max' _ (g t)
          (himg.mem_toFinset.mpr ⟨⟨t, htL, rfl⟩, hm.2.1.trans (hmr.trans hrt), hlt_μ t htL.1⟩))
    obtain ⟨α, β, hαβ, hsub⟩ :=
      (infinite_iff_exists_Ioo_subset_of_definable₁ hLRec_def).mp hLRec_inf
    obtain ⟨z₁, hz₁⟩ := exists_between hαβ
    obtain ⟨u, hu, hu_lt⟩ := hR z₁ ⟨hp.1.trans (hsub hz₁).1.1, (hsub hz₁).1.2⟩
    obtain ⟨z₂, hz₁z₂, hz₂_m⟩ := exists_between (lt_min hz₁.2 hu.1)
    have hz₂_L : z₂ ∈ LRec := hsub ⟨hz₁.1.trans hz₁z₂, (lt_min_iff.mp hz₂_m).1⟩
    exact False.elim ((hu_lt z₂ ⟨hz₁z₂, (lt_min_iff.mp hz₂_m).2⟩).not_gt
      (hz₂_L.2 z₁ ⟨(hsub hz₁).1.1, hz₁z₂⟩))

private lemma false_of_local_up_down {N : Type*} [LinearOrder N] [DenselyOrdered N]
    {f : M → M} (hfu : (Set.univ : Set M).DefinableFun L (fun v : Fin 1 → M ↦ f (v 0)))
    (e : N ≃ M) (he : (∀ u v : N, u ≤ v ↔ e u ≤ e v) ∨ ∀ u v : N, u ≤ v ↔ e v ≤ e u)
    {c d : M} (hcd : c < d) (hinj : Set.InjOn f (Set.Ioo c d))
    (hB : ∀ x ∈ Set.Ioo c d,
      (∃ w ∈ Set.Ioo c x, ∀ y ∈ Set.Ioo w x, e.symm (f y) < e.symm (f x)) ∧
        (∃ u ∈ Set.Ioo x d, ∀ y ∈ Set.Ioo x u, e.symm (f y) < e.symm (f x))) : False := by
  classical
  let g : M → N := e.symm ∘ f
  have hJdef := definable₁_isOpenIntervalOrRay (L := L) (.Ioo c d)
  have hgJ_fin_u : (g '' Set.Ioo c d).IsFiniteUnionOfPointsAndIntervals := image_comp e.symm f _ ▸
    dual_bridge_img_intervals e he (definable₁_image hfu hJdef).isFiniteUnionOfPointsAndIntervals
  have hgJ_inf : (g '' Set.Ioo c d).Infinite := fun hfin ↦ Set.Ioo_infinite hcd
    (Finite.of_injOn (mapsTo_image g _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ hinj hx₁ hx₂ (e.symm.injective h)) hfin)
  obtain ⟨r₁, r₂, hr₁₂, hr_sub⟩ := hgJ_fin_u.infinite_iff_exists_Ioo_subset.mp hgJ_inf
  let K : Set M := Set.Ioo c d ∩ ({x : M | r₁ < g x} ∩ {x : M | g x < r₂})
  have hKdef : (Set.univ : Set M).Definable₁ L K := def₁_inter hJdef (def₁_inter
    (def₁_congr (dual_bridge_lt e he (L.definableFun_const _ (mem_univ (e r₁)))
      (definableFun_comp₁ hfu (defProj (0 : Fin 1)))) fun _ ↦ by simp; rfl)
    (def₁_congr (dual_bridge_lt e he (definableFun_comp₁ hfu (defProj (0 : Fin 1)))
      (L.definableFun_const _ (mem_univ (e r₂)))) fun _ ↦ by simp; rfl))
  have hKinf : K.Infinite := fun hKfin ↦ Set.Ioo_infinite hr₁₂ ((hKfin.image g).subset fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hr_sub hy; exact ⟨x, ⟨hx, hy.1, hy.2⟩, rfl⟩)
  obtain ⟨c', d', hc'd', hc'd'_sub⟩ :=
    (infinite_iff_exists_Ioo_subset_of_definable₁ hKdef).mp hKinf
  have hJ'_sub : Set.Ioo c' d' ⊆ Set.Ioo c d := hc'd'_sub.trans inter_subset_left
  have hR' : ∀ x ∈ Set.Ioo c' d', ∃ u ∈ Set.Ioo x d', ∀ y ∈ Set.Ioo x u, g y < g x := fun x hx ↦ by
    obtain ⟨u, hu, hu_lt⟩ := (hB x (hJ'_sub hx)).2
    obtain ⟨u', hxu', hu'm⟩ := exists_between (lt_min hx.2 hu.1)
    exact ⟨u', ⟨hxu', (lt_min_iff.mp hu'm).1⟩,
      fun y hy ↦ hu_lt y ⟨hy.1, hy.2.trans (lt_min_iff.mp hu'm).2⟩⟩
  let Rec : Set M := Set.Ioo c' d' ∩ {x : M | ∀ y : M, (x < y ∧ y < d') → g y < g x}
  have hcofinal : ∀ p ∈ Set.Ioo c' d', p ∈ Rec ∨ ∃ s ∈ Set.Ioo p d', s ∈ Rec := fun p hp ↦ by
    by_cases hpRec : p ∈ Rec
    · exact Or.inl hpRec
    · simp only [Rec, mem_inter_iff, mem_ofPred_eq, hp, true_and, not_forall, not_lt] at hpRec
      obtain ⟨y₀, hy₀, hle⟩ := hpRec
      obtain ⟨s, hs_pd, hs_rec⟩ := exists_right_record_of_bdd_up_down hfu e he hp
        (hinj.mono hJ'_sub) (fun x hx ↦ (hc'd'_sub hx).2.2) hR' ⟨y₀, hy₀, hle⟩
      exact Or.inr ⟨s, hs_pd, ⟨hp.1.trans hs_pd.1, hs_pd.2⟩, hs_rec⟩
  have hRec_def : (Set.univ : Set M).Definable₁ L Rec :=
    def₁_inter (definable₁_isOpenIntervalOrRay (.Ioo c' d')) <| def₁_of_def <| definable_forall₁ <|
      def_imp (def_and
          (definable_lt_coords (L := L) Set.univ (α := Fin 1 ⊕ Fin 1) (Sum.inl 0) (Sum.inr 0))
          ((defProj (Sum.inr 0)).definable_lt
            (L.definableFun_const (Fin 1 ⊕ Fin 1) (mem_univ d'))))
      (dual_bridge_lt e he (definableFun_comp₁ hfu (defProj (Sum.inr 0)))
        (definableFun_comp₁ hfu (defProj (Sum.inl 0))))
  have hRec_inf : Rec.Infinite := fun hRec_fin ↦ by
    rcases Rec.eq_empty_or_nonempty with hemp | hne
    · obtain ⟨p, hp⟩ := exists_between hc'd'
      exact (hcofinal p hp).elim (Set.eq_empty_iff_forall_notMem.mp hemp p)
        fun ⟨s, _, hsR⟩ ↦ (Set.eq_empty_iff_forall_notMem.mp hemp s) hsR
    · let m := hRec_fin.toFinset.max' (hRec_fin.toFinset_nonempty.mpr hne)
      have hm : m ∈ Rec := hRec_fin.mem_toFinset.mp (Finset.max'_mem _ _)
      obtain ⟨p, hmp, hpd'⟩ := exists_between hm.1.2
      rcases hcofinal p ⟨hm.1.1.trans hmp, hpd'⟩ with hpR | ⟨s, hps, hsR⟩
      · exact hmp.not_ge (Finset.le_max' _ p (hRec_fin.mem_toFinset.mpr hpR))
      · exact (hmp.trans hps.1).not_ge (Finset.le_max' _ s (hRec_fin.mem_toFinset.mpr hsR))
  obtain ⟨c_star, d_star, hcd_star, hstar_sub⟩ :=
    (infinite_iff_exists_Ioo_subset_of_definable₁ hRec_def).mp hRec_inf
  obtain ⟨x₁, hx₁⟩ := exists_between hcd_star
  obtain ⟨w₁, hw₁, hw₁_lt⟩ := (hB x₁ (hJ'_sub (hstar_sub hx₁).1)).1
  obtain ⟨x₀, hx₀_l, hx₀_r⟩ := exists_between (max_lt hx₁.1 hw₁.2)
  have hx₀_Rec : x₀ ∈ Rec := hstar_sub ⟨(max_lt_iff.mp hx₀_l).1, hx₀_r.trans hx₁.2⟩
  exact (hw₁_lt x₀ ⟨(max_lt_iff.mp hx₀_l).2, hx₀_r⟩).not_gt
    (hx₀_Rec.2 x₁ ⟨hx₀_r, (hstar_sub hx₁).1.2⟩)

/-- **Local strict monotonicity extraction from injectivity** (`DefinableFun` form). -/
theorem exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {a b : M} (hab : a < b)
    (hinj : Set.InjOn f (Set.Ioo a b)) :
    ∃ c d : M, a ≤ c ∧ c < d ∧ d ≤ b ∧
      (StrictMonoOn f (Set.Ioo c d) ∨ StrictAntiOn f (Set.Ioo c d)) := by
  let _ : TopologicalSpace M := Preorder.topology M
  have _ : OrderTopology M := ⟨rfl⟩
  have hfu := hf.mono (subset_univ A)
  have hIdef := definable₁_isOpenIntervalOrRay (L := L) (.Ioo a b)
  let L_lt (r : M → M → Prop) : Set M := Set.Ioo a b ∩
    {x : M | ∃ w : M, (a < w ∧ w < x) ∧ ∀ y : M, (w < y ∧ y < x) → r (f y) (f x)}
  let R_lt (r : M → M → Prop) : Set M := Set.Ioo a b ∩
    {x : M | ∃ u : M, (x < u ∧ u < b) ∧ ∀ y : M, (x < y ∧ y < u) → r (f x) (f y)}
  let α2 := Fin 1 ⊕ Fin 1; let α3 := α2 ⊕ Fin 1
  have hL_def : ∀ r, (∀ {α : Type} (t₁ t₂ : (α → M) → M),
      (Set.univ : Set M).DefinableFun L t₁ → (Set.univ : Set M).DefinableFun L t₂ →
      (Set.univ : Set M).Definable L {v : α → M | r (t₁ v) (t₂ v)}) →
      (Set.univ : Set M).Definable₁ L (L_lt r) := fun r hr ↦
    def₁_inter hIdef <| def₁_of_def <| definable_exists₁ <| def_and
      (def_and
        ((L.definableFun_const α2 (mem_univ a)).definable_lt (defProj (Sum.inr 0)))
        (definable_lt_coords (L := L) Set.univ (α := α2) (Sum.inr 0) (Sum.inl 0)))
      (definable_forall₁ <| def_imp
        (def_and
          (definable_lt_coords (L := L) Set.univ (α := α3) (Sum.inl (Sum.inr 0)) (Sum.inr 0))
          (definable_lt_coords (L := L) Set.univ (α := α3) (Sum.inr 0) (Sum.inl (Sum.inl 0))))
        (hr _ _ (definableFun_comp₁ hfu (defProj (Sum.inr 0)))
          (definableFun_comp₁ hfu (defProj (Sum.inl (Sum.inl 0))))))
  have hR_def : ∀ r, (∀ {α : Type} (t₁ t₂ : (α → M) → M),
      (Set.univ : Set M).DefinableFun L t₁ → (Set.univ : Set M).DefinableFun L t₂ →
      (Set.univ : Set M).Definable L {v : α → M | r (t₁ v) (t₂ v)}) →
      (Set.univ : Set M).Definable₁ L (R_lt r) := fun r hr ↦
    def₁_inter hIdef <| def₁_of_def <| definable_exists₁ <| def_and
      (def_and
        (definable_lt_coords (L := L) Set.univ (α := α2) (Sum.inl 0) (Sum.inr 0))
        ((defProj (Sum.inr 0)).definable_lt (L.definableFun_const α2 (mem_univ b))))
      (definable_forall₁ <| def_imp
        (def_and
          (definable_lt_coords (L := L) Set.univ (α := α3) (Sum.inl (Sum.inl 0)) (Sum.inr 0))
          (definable_lt_coords (L := L) Set.univ (α := α3) (Sum.inr 0) (Sum.inl (Sum.inr 0))))
        (hr _ _ (definableFun_comp₁ hfu (defProj (Sum.inl (Sum.inl 0))))
          (definableFun_comp₁ hfu (defProj (Sum.inr 0)))))
  let rLt : M → M → Prop := fun u v ↦ u < v; let rGt : M → M → Prop := fun u v ↦ v < u
  let B_uu := L_lt rLt ∩ R_lt rLt; let B_dd := L_lt rGt ∩ R_lt rGt
  let B_ud := L_lt rLt ∩ R_lt rGt; let B_du := L_lt rGt ∩ R_lt rLt
  have hBuu_def := def₁_inter (hL_def rLt fun _ _ ↦ Set.DefinableFun.definable_lt)
    (hR_def rLt fun _ _ ↦ Set.DefinableFun.definable_lt)
  have hBdd_def := def₁_inter (hL_def rGt fun _ _ h₁ h₂ ↦ h₂.definable_lt h₁)
    (hR_def rGt fun _ _ h₁ h₂ ↦ h₂.definable_lt h₁)
  have hBud_def := def₁_inter (hL_def rLt fun _ _ ↦ Set.DefinableFun.definable_lt)
    (hR_def rGt fun _ _ h₁ h₂ ↦ h₂.definable_lt h₁)
  have hBdu_def := def₁_inter (hL_def rGt fun _ _ h₁ h₂ ↦ h₂.definable_lt h₁)
    (hR_def rLt fun _ _ ↦ Set.DefinableFun.definable_lt)
  have hcov : Set.Ioo a b ⊆ B_uu ∪ B_dd ∪ B_ud ∪ B_du := fun x hx ↦ by
    have hSl_def : (Set.univ : Set M).Definable₁ L {y : M | f y < f x} :=
      (definableFun_comp₁ hfu (defProj (0 : Fin 1))).definable_lt
        (L.definableFun_const _ (mem_univ (f x)))
    have hSr_def : (Set.univ : Set M).Definable₁ L {y : M | f x < f y} :=
      (L.definableFun_const _ (mem_univ (f x))).definable_lt
        (definableFun_comp₁ hfu (defProj (0 : Fin 1)))
    obtain ⟨w, hw, hdisj_l⟩ := exists_Ioo_left_disjoint_of_finite hx.1 hSl_def.finite_frontier
    obtain ⟨u, hu, hdisj_r⟩ := exists_Ioo_right_disjoint_of_finite hx.2 hSr_def.finite_frontier
    have hL_split : x ∈ L_lt rLt ∨ x ∈ L_lt rGt :=
      (subset_or_disjoint_of_disjoint_frontier (.Ioo w x) hSl_def hdisj_l).elim
        (fun hsub ↦ Or.inl ⟨hx, w, hw, fun y hy ↦ hsub hy⟩) fun hdisj ↦
        Or.inr ⟨hx, w, hw, fun y hy ↦ lt_of_le_of_ne (not_lt.mp (disjoint_left.mp hdisj hy))
          fun h ↦ hy.2.ne (hinj ⟨hw.1.trans hy.1, hy.2.trans hx.2⟩ hx h.symm)⟩
    have hR_split : x ∈ R_lt rLt ∨ x ∈ R_lt rGt :=
      (subset_or_disjoint_of_disjoint_frontier (.Ioo x u) hSr_def hdisj_r).elim
        (fun hsub ↦ Or.inl ⟨hx, u, hu, fun y hy ↦ hsub hy⟩) fun hdisj ↦
        Or.inr ⟨hx, u, hu, fun y hy ↦ lt_of_le_of_ne (not_lt.mp (disjoint_left.mp hdisj hy))
          fun h ↦ hy.1.ne (hinj hx ⟨hx.1.trans hy.1, hy.2.trans hu.2⟩ h.symm)⟩
    rcases hL_split with hL1 | hL2 <;> rcases hR_split with hR1 | hR2
    exacts [Or.inl (Or.inl (Or.inl ⟨hL1, hR1⟩)), Or.inl (Or.inr ⟨hL1, hR2⟩),
      Or.inr ⟨hL2, hR1⟩, Or.inl (Or.inl (Or.inr ⟨hL2, hR2⟩))]
  have hinf4 : B_uu.Infinite ∨ B_dd.Infinite ∨ B_ud.Infinite ∨ B_du.Infinite := by
    by_contra! hfin
    exact Set.Ioo_infinite hab
      ((((hfin.1.union hfin.2.1).union hfin.2.2.1).union hfin.2.2.2).subset hcov)
  have hrestrict_B : ∀ {c d : M} {rL rR : M → M → Prop},
      Set.Ioo c d ⊆ L_lt rL ∩ R_lt rR → ∀ x ∈ Set.Ioo c d,
        (∃ w ∈ Set.Ioo c x, ∀ y ∈ Set.Ioo w x, rL (f y) (f x)) ∧
          (∃ u ∈ Set.Ioo x d, ∀ y ∈ Set.Ioo x u, rR (f x) (f y)) := fun hsub x hx ↦ by
    obtain ⟨⟨_, w, ⟨_, hwx⟩, hw_rel⟩, ⟨_, u, ⟨hxu, _⟩, hu_rel⟩⟩ := hsub hx
    obtain ⟨w', hw'_l, hw'_r⟩ := exists_between (max_lt hx.1 hwx)
    obtain ⟨u', hu'_l, hu'_r⟩ := exists_between (lt_min hx.2 hxu)
    exact ⟨⟨w', ⟨(max_lt_iff.mp hw'_l).1, hw'_r⟩,
        fun y hy ↦ hw_rel y ⟨(max_lt_iff.mp hw'_l).2.trans hy.1, hy.2⟩⟩,
      ⟨u', ⟨hu'_l, (lt_min_iff.mp hu'_r).1⟩,
        fun y hy ↦ hu_rel y ⟨hy.1, hy.2.trans (lt_min_iff.mp hu'_r).2⟩⟩⟩
  rcases hinf4 with h_inf | h_inf | h_inf | h_inf
  · obtain ⟨c, d, hcd, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hBuu_def).mp h_inf
    obtain ⟨hac, hdb⟩ := (Ioo_subset_Ioo_iff hcd).mp (hsub.trans fun _ hx ↦ hx.1.1)
    exact ⟨c, d, hac, hcd, hdb, Or.inl (strictMonoOn_of_local_up_up_isOpenIntervalOrRay hfu
      (_root_.Equiv.refl M) (Or.inl fun _ _ ↦ Iff.rfl) (.Ioo c d) fun x hx ↦
      let ⟨⟨w, hw, hw_r⟩, ⟨u, hu, hu_r⟩⟩ := hrestrict_B hsub x hx
      ⟨⟨w, hw.2, fun y hy ↦ hw_r y hy.2⟩, ⟨u, hu.1, fun y hy ↦ hu_r y hy.2⟩⟩)⟩
  · obtain ⟨c, d, hcd, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hBdd_def).mp h_inf
    obtain ⟨hac, hdb⟩ := (Ioo_subset_Ioo_iff hcd).mp (hsub.trans fun _ hx ↦ hx.1.1)
    exact ⟨c, d, hac, hcd, hdb, Or.inr (@strictMonoOn_of_local_up_up_isOpenIntervalOrRay L M
      _ _ _ _ _ _ Mᵒᵈ (OrderDual.instLinearOrder M) f hfu OrderDual.ofDual
      (Or.inr fun _ _ ↦ Iff.rfl) (Set.Ioo c d) (.Ioo c d) fun x hx ↦
      let ⟨⟨w, hw, hw_r⟩, ⟨u, hu, hu_r⟩⟩ := hrestrict_B hsub x hx
      ⟨⟨w, hw.2, fun y hy ↦ hw_r y hy.2⟩, ⟨u, hu.1, fun y hy ↦ hu_r y hy.2⟩⟩)⟩
  · obtain ⟨c, d, hcd, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hBud_def).mp h_inf
    exact False.elim (false_of_local_up_down hfu (_root_.Equiv.refl M) (Or.inl fun _ _ ↦ Iff.rfl)
      hcd (hinj.mono (hsub.trans fun _ hx ↦ hx.1.1)) (hrestrict_B hsub))
  · obtain ⟨c, d, hcd, hsub⟩ := (infinite_iff_exists_Ioo_subset_of_definable₁ hBdu_def).mp h_inf
    exact False.elim (@false_of_local_up_down L M _ _ _ _ _ _ Mᵒᵈ (OrderDual.instLinearOrder M)
      inferInstance f hfu OrderDual.ofDual (Or.inr fun _ _ ↦ Iff.rfl) c d hcd
      (hinj.mono (hsub.trans fun _ hx ↦ hx.1.1)) (hrestrict_B hsub))

/-- **Local strict monotonicity extraction from injectivity** (graph form). -/
theorem exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {a b : M} (hab : a < b) (hinj : Set.InjOn f (Set.Ioo a b)) :
    ∃ c d : M, a ≤ c ∧ c < d ∧ d ≤ b ∧
      (StrictMonoOn f (Set.Ioo c d) ∨ StrictAntiOn f (Set.Ioo c d)) :=
  exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn_definableFun
    (definable₂_graph_iff_definableFun.mp hf) hab hinj

/-- **Local monotonicity dichotomy** (`DefinableFun` form). -/
theorem exists_isConstOrStrictMonoOn_Ioo_of_definableFun {A : Set M} {f : M → M}
    (hf : A.DefinableFun L (fun v : Fin 1 → M ↦ f (v 0))) {a b : M} (hab : a < b) :
    ∃ c d : M, a ≤ c ∧ c < d ∧ d ≤ b ∧ Set.IsConstOrStrictMonoOn f (Set.Ioo c d) := by
  obtain ⟨c₁, d₁, hac₁, hc₁d₁, hd₁b, hres⟩ := exists_const_or_injOn_Ioo_of_definableFun hf hab
  rcases hres with ⟨y, hconst⟩ | hinj
  · exact ⟨c₁, d₁, hac₁, hc₁d₁, hd₁b, .const hconst⟩
  · obtain ⟨c, d, hc₁c, hcd, hdd₁, hmono⟩ :=
      exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn_definableFun hf hc₁d₁ hinj
    exact ⟨c, d, hac₁.trans hc₁c, hcd, hdd₁.trans hd₁b, hmono.elim .strictMonoOn .strictAntiOn⟩

/-- **Local monotonicity dichotomy** (graph form). -/
theorem exists_isConstOrStrictMonoOn_Ioo {A : Set M} {f : M → M}
    (hf : A.Definable₂ L f.graph) {a b : M} (hab : a < b) :
    ∃ c d : M, a ≤ c ∧ c < d ∧ d ≤ b ∧ Set.IsConstOrStrictMonoOn f (Set.Ioo c d) :=
  exists_isConstOrStrictMonoOn_Ioo_of_definableFun (definable₂_graph_iff_definableFun.mp hf) hab

end LocalMonotonicity

end FirstOrder.Language
