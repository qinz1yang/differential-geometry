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

end DifferentialGeometry.Analysis
