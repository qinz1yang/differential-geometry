module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Calculus

theorem lt_twelve_mul_max_one_of_quarterLag
    {δ : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < δ t)
    (hanti : AntitoneOn δ (Ici (0 : ℝ)))
    (hlag : ∀ s, 0 ≤ s → δ (3 * max 1 s) ≤ δ s / 4)
    {A s : ℝ} (hs : 0 ≤ s) (hsmall : δ s < 2 * δ (max 0 (A / 4))) :
    A < 12 * max 1 s := by
  by_contra hcon
  have hlarge : 12 * max 1 s ≤ A := le_of_not_gt hcon
  have hm1 : 1 ≤ max 1 s := le_max_left 1 s
  have harg : 3 * max 1 s ≤ max 0 (A / 4) := by
    have hmax := le_max_right 0 (A / 4)
    linarith
  have hmono := hanti (mem_Ici.2 (by linarith : (0 : ℝ) ≤ 3 * max 1 s))
    (mem_Ici.2 (le_max_left 0 (A / 4))) harg
  have hlag' := hlag s hs
  have hpos' := hpos s hs
  linarith

end DifferentialGeometry.Analysis.Calculus
