module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem prop_of_step_of_le_add_nat_mul {P : ℝ → Prop} {a b delta : ℝ} (hdelta : 0 < delta)
    (ha : P a)
    (hstep : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t - s ≤ delta → P s → P t) :
    ∀ N : ℕ, ∀ t ∈ Icc a b, t ≤ a + (N : ℝ) * delta → P t := by
  intro N
  induction N with
  | zero =>
      intro t ht hta
      have hta' : t = a := le_antisymm (by simpa using hta) ht.1
      subst t
      exact ha
  | succ n ih =>
      intro t ht htn
      let s : ℝ := max a (t - delta)
      have hsA : a ≤ s := le_max_left _ _
      have hst : s ≤ t := by
        apply max_le ht.1
        linarith [hdelta.le]
      have hsB : s ≤ b := hst.trans ht.2
      have hsn : s ≤ a + (n : ℝ) * delta := by
        apply max_le
        · have hn0 : 0 ≤ (n : ℝ) * delta :=
            mul_nonneg (Nat.cast_nonneg n) hdelta.le
          linarith
        · norm_num [Nat.cast_succ] at htn ⊢
          linarith
      have hgap : t - s ≤ delta := by
        have hsLower : t - delta ≤ s := le_max_right _ _
        linarith
      exact hstep s ⟨hsA, hsB⟩ t ht hst hgap (ih s ⟨hsA, hsB⟩ hsn)

end DifferentialGeometry.Analysis
