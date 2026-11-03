module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.RowConsequences
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegister

@[expose] public section

set_option autoImplicit false
open Set Metric

namespace DifferentialGeometry.Geometry.Collapse.BoundaryRegister

open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Collapse.BoundaryCloud

variable {D : BoundaryEarlyData} {T : BoundaryThresholds D}

theorem subsingleton_supports_meeting_reference_ball (R : BoundaryRegister D T)
    {X ι : Type*} [PseudoMetricSpace X] (S : ι → Set X)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, 1 ≤ dist x y) {p : X} {C Ra : ℝ}
    (hC : C ≤ 95 / 100 * closedLongLength R.later.excl) (hRa0 : 0 ≤ Ra)
    (hRa : Ra < 2 * R.physicalScale) :
    {i | (S i ∩ ball p (C * Ra)).Nonempty}.Subsingleton := by
  have hL : 0 < closedLongLength R.later.excl := by
    unfold closedLongLength
    exact mul_pos (by norm_num) R.later.Δ_pos
  exact BoundaryCloud.subsingleton_supports_meeting_reference_ball S hsep hC hL hRa0 hRa
    ((lt_div_iff₀ (mul_pos (by norm_num) hL)).mp R.physicalScale_lt_long)

theorem boundary_marker_eq_one_of_near_band_point (R : BoundaryRegister D T) {s t : ℝ}
    (ht : t ∈ Icc (32 : ℝ) 78) (hnear : ‖boundaryBlock s - boundaryBlock t‖ < R.physicalScale) :
    s ∈ Ioo (31 : ℝ) 79 ∧ boundaryProfile s = 1 := by
  have h := R.physicalScale_lt_small
  exact BoundaryCloud.boundary_marker_eq_one_of_near_band_point ht hnear
    (by norm_num at h ⊢; exact h)

theorem block_error_lt (R : BoundaryRegister D T) {K : Type*} [NormedAddCommGroup K] {a A : K}
    {ρp : ℝ} (hzero : 20 * R.physicalScale < ρp → a = 0 ∧ A = 0)
    (herr : ‖a - A‖ < R.stage.c 2 * ρp) : ‖a - A‖ < 1 / 1000000 := by
  have h := norm_sub_lt_of_isolation (R.stage.c_pos 2) R.physicalScale_pos hzero herr
  have h2 := R.twenty_c₃_mul_lt
  norm_num at h2 ⊢
  first | exact h.trans h2 | linarith

theorem abs_height_sub_forty_lt_thousandth (R : BoundaryRegister D T) {u v η ζ : ℝ}
    (hu : |u - η * ζ| < 20 * R.stage.c 2 * R.physicalScale)
    (hv : |v - ζ| < 20 * R.stage.c 2 * R.physicalScale) (hv9 : 9 / 10 ≤ v) (heq : u = 40 * v) :
    |η - 40| < 1 / 1000 := by
  have h := R.twenty_c₃_mul_lt
  exact BoundaryCloud.abs_height_sub_forty_lt_thousandth hu hv hv9
    (by norm_num at h ⊢; first | exact h | linarith) heq

end DifferentialGeometry.Geometry.Collapse.BoundaryRegister
