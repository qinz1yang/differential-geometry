module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem ofReal_mul_div_add_le_half
    {r L : Real} {V P : ENNReal}
    (hL : 0 < L)
    (harea :
      ((⌊r / L⌋₊ : Nat) : ENNReal) * V ≤ P) :
    ENNReal.ofReal (r / 2) * V / (V + P) ≤
      ENNReal.ofReal (L / 2) := by
  let N : Nat := ⌊r / L⌋₊
  have hupper : r / L < (N : Real) + 1 := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (r / L)
  have hrN : r < ((N : Real) + 1) * L :=
    (div_lt_iff₀ hL).mp hupper
  have hrhalf : r / 2 ≤ ((N : Real) + 1) * (L / 2) := by
    nlinarith
  have hscale :
      ENNReal.ofReal (r / 2) ≤
        ((N : ENNReal) + 1) * ENNReal.ofReal (L / 2) := by
    have hscale' := ENNReal.ofReal_le_ofReal hrhalf
    simpa only [
      ENNReal.ofReal_mul (by positivity : 0 ≤ (N : Real) + 1),
      ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] using hscale'
  have hareaN : (N : ENNReal) * V ≤ P := by
    simpa only [N] using harea
  apply ENNReal.div_le_of_le_mul'
  calc
    ENNReal.ofReal (r / 2) * V ≤
        (((N : ENNReal) + 1) * ENNReal.ofReal (L / 2)) * V :=
      by gcongr
    _ = ENNReal.ofReal (L / 2) * ((N : ENNReal) * V + V) := by
      ring
    _ ≤ ENNReal.ofReal (L / 2) * (P + V) := by
      gcongr
    _ = (V + P) * ENNReal.ofReal (L / 2) := by
      rw [add_comm P V, mul_comm]

end DifferentialGeometry.Analysis
