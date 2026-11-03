module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem inner_pow_eq_inner_pow_sub_mul_pow {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →ₗ[ℝ] H)
    (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    {a r : ℕ} (hr : r ≤ a) (x y : H) :
    inner ℝ ((T ^ a) x) y = inner ℝ ((T ^ (a - r)) x) ((T ^ r) y) := by
  have hpow : ∀ n (z w : H), inner ℝ ((T ^ n) z) w = inner ℝ z ((T ^ n) w) := by
    intro n
    induction n with
    | zero =>
        intro z w
        simp
    | succ k ih =>
        intro z w
        nth_rewrite 1 [pow_succ']
        rw [Module.End.mul_apply, hT, ih, pow_succ, Module.End.mul_apply]
  rw [hpow a x y, hpow (a - r) x ((T ^ r) y)]
  congr 1
  rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hr]

end DifferentialGeometry.Analysis.InnerProductSpace
