module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Interval.Set.Infinite
public import DifferentialGeometry.Topology.Order.FiniteIntervalCover

@[expose] public section

set_option autoImplicit false
open Set Metric

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

variable {X : Type*} [PseudoMetricSpace X]

theorem two_thirds_mul_infDist_lt (A : Set X) {p q : X} {Δ R ρq : ℝ} (hΔ : 0 ≤ Δ)
    (hqp : dist q p < 5 * Δ * R) (hR : R < 2 * ρq) (hbuf : 10 * Δ * ρq < infDist q A / 3) :
    2 / 3 * infDist q A < infDist p A := by
  have htri := infDist_le_infDist_add_dist (x := q) (y := p) (s := A)
  have h1 : 5 * Δ * R ≤ 5 * Δ * (2 * ρq) := mul_le_mul_of_nonneg_left hR.le (by positivity)
  linarith

theorem twenty_lt_infDist (A : Set X) {p q : X} {Δ R ρq : ℝ} (hΔ : 0 ≤ Δ)
    (hqp : dist q p < 5 * Δ * R) (hR : R < 2 * ρq) (hbuf : 10 * Δ * ρq < infDist q A / 3)
    (hq : 35 ≤ infDist q A) : 20 < infDist p A := by
  have := two_thirds_mul_infDist_lt A hΔ hqp hR hbuf
  linarith

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
