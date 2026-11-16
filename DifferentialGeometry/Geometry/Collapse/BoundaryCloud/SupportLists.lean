module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

variable {X : Type*} [PseudoMetricSpace X]

theorem dist_lt_of_mem_reference_ball {p x y : X} {C R L r : ℝ} (hC : C ≤ 95 / 100 * L)
    (hL : 0 < L) (hR0 : 0 ≤ R) (hR : R < 2 * r) (hr : r * (1000 * L) < 1)
    (hx : dist x p < C * R) (hy : dist y p < C * R) : dist x y < 1 / 250 := by
  have htri := dist_triangle_right x y p
  have h1 : C * R ≤ 95 / 100 * L * R := mul_le_mul_of_nonneg_right hC hR0
  have h2 : L * R < L * (2 * r) := mul_lt_mul_of_pos_left hR hL
  nlinarith

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
