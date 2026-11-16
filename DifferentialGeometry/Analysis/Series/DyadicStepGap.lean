module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem six_fifths_mul_step_sum_lt_gap {x d : ℕ → ℝ} (hmono : StrictMono x)
    (hpos : ∀ n, 0 < d n) (hspacing : ∀ n, d n ≤ 2 * d (n + 1) ∧ d (n + 1) ≤ 2 * d n)
    (hstep : ∀ n, x (n + 1) = x n + d n) {i j : ℕ} (hij : i + 1 < j) :
    6 / 5 * (d i + d j) < x (j + 1) - x i := by
  by_cases hj : j = i + 2
  · subst j
    have hh := (hspacing (i + 1)).2
    have hj' : i + 1 + 1 = i + 2 := by omega
    rw [hj'] at hh
    linarith only [hh, hpos i, hpos (i + 2), (hspacing i).1,
      hstep i, hstep (i + 1), hstep (i + 2)]
  · have hjpos : 1 ≤ j := by omega
    have hprev : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
    have hc := (hspacing (j - 1)).2
    rw [hprev] at hc
    have hjstep := hstep (j - 1)
    rw [hprev] at hjstep
    have hmiddle := hmono.monotone (show i + 1 + 1 ≤ j - 1 by omega)
    linarith only [hc, hjstep, hmiddle, hpos i, hpos j, (hspacing i).1,
      hstep i, hstep (i + 1), hstep j]

end DifferentialGeometry.Analysis
