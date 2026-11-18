module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Real

theorem convex_comb_pos {t p q : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    0 < (1 - t) * p + t * q := by
  rcases lt_or_eq_of_le h1 with h | h
  · have : 0 < (1 - t) * p := mul_pos (by linarith) hp
    nlinarith
  · subst h
    simpa using hq

end DifferentialGeometry.Analysis.Real
