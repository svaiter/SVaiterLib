import Mathlib.Data.Finset.Sort

/-!
# Consecutive elements of a finite linearly ordered set

From the formalization of [vaiter2013robust](https://github.com/svaiter/vaiter2013robust) (Vaiter, Peyré, Dossal,
Fadili, *Robust sparse analysis regularization*, arXiv:1109.6222).

`S.orderEmbOfFin rfl ⟨k, _⟩` and `S.orderEmbOfFin rfl ⟨k + 1, _⟩` are consecutive elements of `S`: there is no element
of `S` strictly between them; conversely every pair `a < b` of elements of `S` with no element of `S` strictly between
them is of this form.
-/

namespace SVaiterLib

variable {α : Type*} [LinearOrder α]

/-- Pairs of consecutive entries of the increasing enumeration of `S` are exactly the pairs `a < b` of `S` with no
element of `S` strictly between them. -/
theorem exists_orderEmbOfFin_succ_iff (S : Finset α) (P : α → α → Prop) :
    (∃ (k : ℕ) (h : k + 1 < S.card),
        P (S.orderEmbOfFin rfl ⟨k, by omega⟩) (S.orderEmbOfFin rfl ⟨k + 1, h⟩)) ↔
      ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (∀ c ∈ S, ¬(a < c ∧ c < b)) ∧ P a b := by
  constructor
  · rintro ⟨k, hk, hP⟩
    refine ⟨_, S.orderEmbOfFin_mem rfl _, _, S.orderEmbOfFin_mem rfl _, ?_, ?_, hP⟩
    · exact (S.orderEmbOfFin rfl).strictMono (show (⟨k, by omega⟩ : Fin S.card) < ⟨k + 1, hk⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    · intro c hc ⟨h1, h2⟩
      have hcr : c ∈ Set.range (S.orderEmbOfFin rfl) := by rw [S.range_orderEmbOfFin]; exact hc
      obtain ⟨i, rfl⟩ := hcr
      have h1' := (S.orderEmbOfFin rfl).lt_iff_lt.mp h1
      have h2' := (S.orderEmbOfFin rfl).lt_iff_lt.mp h2
      rw [Fin.lt_def] at h1' h2'
      simp only at h1' h2'
      omega
  · rintro ⟨a, ha, b, hb, hab, hno, hP⟩
    have har : a ∈ Set.range (S.orderEmbOfFin rfl) := by rw [S.range_orderEmbOfFin]; exact ha
    have hbr : b ∈ Set.range (S.orderEmbOfFin rfl) := by rw [S.range_orderEmbOfFin]; exact hb
    obtain ⟨i, rfl⟩ := har
    obtain ⟨j, rfl⟩ := hbr
    have hij := (S.orderEmbOfFin rfl).lt_iff_lt.mp hab
    rw [Fin.lt_def] at hij
    have hj : j.val = i.val + 1 := by
      by_contra hne
      have hlt : i.val + 1 < S.card := by omega
      refine hno (S.orderEmbOfFin rfl ⟨i.val + 1, hlt⟩) (S.orderEmbOfFin_mem rfl _) ⟨?_, ?_⟩
      · exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.lt_def.mpr (by simp))
      · exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.lt_def.mpr (by simp; omega))
    refine ⟨i.val, by omega, ?_⟩
    have e1 : (⟨i.val, by omega⟩ : Fin S.card) = i := Fin.ext rfl
    have e2 : (⟨i.val + 1, by omega⟩ : Fin S.card) = j := Fin.ext hj.symm
    rw [e1, e2]
    exact hP

end SVaiterLib
