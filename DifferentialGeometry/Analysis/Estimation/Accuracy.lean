module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem accuracy_lt_of_diagonal_smallness {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (htime : ∀ A, 0 < A → AntitoneOn (α A) (Ici 0))
    (hradius : ∀ t, 0 ≤ t → AntitoneOn (fun A => α A t) (Ioi 0))
    (hdiag : ∀ t, 0 < t → δ t < α (2 * t) (2 * t))
    {A t : ℝ} (hA : 0 < A) (ht : A ≤ t) :
    ∀ s ∈ Icc (t / 2) t, δ s < α A s := by
  intro s hs
  have htpos : 0 < t := hA.trans_le ht
  have hspos : 0 < s := lt_of_lt_of_le (by linarith : 0 < t / 2) hs.1
  have hAs : A ≤ 2 * s := by linarith [hs.1]
  have h2s : 0 < 2 * s := by linarith
  exact (hdiag s hspos).trans_le
    ((hradius (2 * s) h2s.le hA h2s hAs).trans
      (htime A hA hspos.le h2s.le (by linarith)))

end DifferentialGeometry.Analysis
