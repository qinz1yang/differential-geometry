module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_int_mul_sub_int_mul_eq_of_coprime {P : ℕ} {q a b : ℤ} (hP : P ≠ 0)
    (hb : (P : ℤ) * b - a * q = 1) (m : ℤ) :
    ∃ j : ℕ, ∃ t : ℤ, (t : ℝ) * P - j * q = -m := by
  refine ⟨((-m) * a + |(-m) * a| * P).toNat, (-m) * b + |(-m) * a| * q, ?_⟩
  have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hP
  have hj0 : 0 ≤ (-m) * a + |(-m) * a| * P := by
    nlinarith [neg_abs_le ((-m) * a), abs_nonneg ((-m) * a)]
  have hjz : ((((-m) * a + |(-m) * a| * P).toNat : ℕ) : ℤ) = (-m) * a + |(-m) * a| * P :=
    Int.toNat_of_nonneg hj0
  have h : ((-m) * b + |(-m) * a| * q) * (P : ℤ) -
      ((((-m) * a + |(-m) * a| * P).toNat : ℕ) : ℤ) * q = -m := by
    rw [hjz]
    linear_combination (-m) * hb
  exact_mod_cast h

end DifferentialGeometry.Analysis
