module

public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeCenterSplittingExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe v

theorem plane_origin_not_isEdgePoint {Δ b s : ℝ} (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) :
    ¬ isEdgePoint.{0, v} (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) Δ b s := fun h =>
  not_hasEuclideanSplitting_two_of_isEdgePoint.{0, v, 0} h hb hs
    (by norm_num : (1 / 2000000 : ℝ) < 1 / 1000000)
    (hasEuclideanSplitting_two_of_plane_approximation
      ((IsometryEquiv.refl (WithLp 2 (ℝ × ℝ))).toKleinerLottApprox rfl
        (by norm_num : (0 : ℝ) < 1 / 2000000) (by norm_num)))

end DifferentialGeometry.MetricGeometry
