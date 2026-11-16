module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

theorem reference_radius_ge_of_scale_chain {ρp σx σu ρq R : ℝ}
    (hx : 3 / 5 * ρp ≤ σx) (hu : 3 / 5 * σx ≤ σu) (hq : 3 / 5 * σu ≤ ρq) (hR : 4 / 5 * ρq ≤ R) :
    108 / 625 * ρp ≤ R := by
  linarith

theorem two_mul_lt_reference_radius {ρp R r : ℝ} (hR : 108 / 625 * ρp ≤ R) (hρ : 20 * r < ρp)
    (hr : 0 ≤ r) : 2 * r < R := by
  linarith

variable {K : Type*} [NormedAddCommGroup K]

theorem norm_sub_lt_of_isolation {a A : K} {ρp r c₃ : ℝ} (hc₃ : 0 < c₃) (hr : 0 < r)
    (hzero : 20 * r < ρp → a = 0 ∧ A = 0) (herr : ‖a - A‖ < c₃ * ρp) :
    ‖a - A‖ < 20 * c₃ * r := by
  by_cases hρ : 20 * r < ρp
  · obtain ⟨ha, hA⟩ := hzero hρ
    rw [ha, hA, sub_self, norm_zero]
    positivity
  · have h := mul_le_mul_of_nonneg_left (le_of_not_gt hρ) hc₃.le
    linarith

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
