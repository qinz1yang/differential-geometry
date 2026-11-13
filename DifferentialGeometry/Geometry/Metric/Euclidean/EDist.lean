module

public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ENNReal

namespace DifferentialGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem riemannianEDistOf_euclid (x y : E3) :
    riemannianEDistOf (euclideanMetric (E := E3)) x y = ENNReal.ofReal ‖x - y‖ := by
  have h := Geometry.riemannianEDistOf_standardEuclideanMetric x y
  rw [edist_dist, dist_eq_norm] at h
  exact h

end DifferentialGeometry
