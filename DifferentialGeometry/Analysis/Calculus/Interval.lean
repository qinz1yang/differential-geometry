module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem signed_interval_parameter_eq_iff {rho : ℝ → ℝ}
    (hinj : Function.Injective rho) (hzero : rho (1 / 4) = 0)
    (hbound : MapsTo rho (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (s t : Bool) (r r' : Icc (1 / 4 : ℝ) 1) :
    (1 + (if s then rho r.val else -rho r.val)) / 2 =
        (1 + (if t then rho r'.val else -rho r'.val)) / 2 ↔
      (s = t ∧ r = r') ∨ (r.val = 1 / 4 ∧ r'.val = 1 / 4) := by
  have hnonneg : ∀ x : Icc (1 / 4 : ℝ) 1, 0 ≤ rho x.val :=
    fun x => (hbound x.property).1
  have hleft : ∀ x : Icc (1 / 4 : ℝ) 1, rho x.val = 0 →
      x = (⟨1 / 4, by norm_num⟩ : Icc (1 / 4 : ℝ) 1) := by
    intro x hx
    apply Subtype.ext
    exact hinj (by rw [hx, hzero])
  constructor
  · intro h
    have h' : (if s then rho r.val else -rho r.val) =
        (if t then rho r'.val else -rho r'.val) := by linarith
    by_cases hst : s = t
    · left
      refine ⟨hst, ?_⟩
      subst t
      cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h' ⊢
      · apply Subtype.ext
        exact hinj (by linarith)
      · apply Subtype.ext
        exact hinj (by linarith)
    · right
      have hs : rho r.val = 0 ∧ rho r'.val = 0 := by
        cases s <;> cases t <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at h' ⊢
        · exact False.elim (hst rfl)
        · constructor <;> linarith [hnonneg r, hnonneg r']
        · constructor <;> linarith [hnonneg r, hnonneg r']
        · exact False.elim (hst rfl)
      constructor
      · simpa using congrArg Subtype.val (hleft r hs.1)
      · simpa using congrArg Subtype.val (hleft r' hs.2)
  · rintro (⟨rfl, rfl⟩ | ⟨hr, hr'⟩)
    · rfl
    · rw [hr, hr', hzero]
      simp only [neg_zero, ite_self]

theorem forall_on_Icc_of_forall_Ioc {tstar d : ℝ} (hd : 0 < d) {P : ℝ → Prop}
    (h : ∀ t, tstar < t → t ≤ tstar + d → P t) :
    ∀ t ∈ Icc (tstar + d / 2) (tstar + d), P t := by
  intro t ht
  exact h t (by linarith [ht.1, hd]) (by linarith [ht.2])

theorem forall_of_forall_on_Icc {tstar d : ℝ} {P : ℝ → Prop}
    (h : ∀ t ∈ Icc (tstar + d / 2) (tstar + d), P t) :
    ∀ t, tstar + d / 2 ≤ t → t ≤ tstar + d → P t :=
  fun t h₁ h₂ => h t ⟨h₁, h₂⟩

theorem not_le_zero_and_zero_mem_Ioo {a b : ℝ} :
    ¬ (b ≤ 0 ∧ (0 : ℝ) ∈ Ioo a b) := by
  rintro ⟨hb, h0⟩
  exact absurd h0.2 (not_lt.mpr hb)

theorem not_exists_pastWindow_containing_zero :
    ¬ ∃ a b : ℝ, b ≤ 0 ∧ (0 : ℝ) ∈ Ioo a b := by
  rintro ⟨a, b, hb, h0⟩
  exact absurd h0.2 (not_lt.mpr hb)

end DifferentialGeometry.Analysis

namespace Set

theorem Icc_subset_iff_Ico_subset_and_mem {α : Type*} [LinearOrder α]
    {s : Set α} {a b : α} (hab : a ≤ b) :
    Icc a b ⊆ s ↔ Ico a b ⊆ s ∧ b ∈ s := by
  constructor
  · intro h
    exact ⟨fun x hx => h ⟨hx.1, hx.2.le⟩, h (right_mem_Icc.mpr hab)⟩
  · rintro ⟨h₁, h₂⟩ x hx
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · simpa only [hxb] using h₂
    · exact h₁ ⟨hx.1, hxb⟩

end Set
