module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric
public import DifferentialGeometry.Geometry.Metric.PolarCoordinates
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Neck

namespace Polar
abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
end Polar

theorem standardCapMetric_polar_pullback (q : Polar.Sphere2 × ℝ) (hq : 0 < q.2)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q) :
    DifferentialGeometry.Geometry.Neck.metric.inner (euclideanPolarMap q)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) euclideanPolarMap q v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) euclideanPolarMap q w) =
      warpingFunction q.2 ^ 2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner q.1 v.1 w.1 +
        v.2 * w.2 := by
  exact DifferentialGeometry.Geometry.Metric.metric_polar_pullback DifferentialGeometry.Geometry.Neck.metric warpingFunction
    (fun x hx v w => DifferentialGeometry.Geometry.Neck.metric_inner_of_ne_zero hx v w) q hq v w

theorem metric_polar_pullback_cylindrical (q : Polar.Sphere2 × ℝ)
    (hq : transitionEnd ≤ q.2) (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q) :
    DifferentialGeometry.Geometry.Neck.metric.inner (euclideanPolarMap q)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) euclideanPolarMap q v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) euclideanPolarMap q w) =
      (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner q v w := by
  rw [DifferentialGeometry.Geometry.Metric.metric_polar_pullback DifferentialGeometry.Geometry.Neck.metric warpingFunction
      (fun x hx v w => DifferentialGeometry.Geometry.Neck.metric_inner_of_ne_zero hx v w) q
      (transitionEnd_pos.trans_le hq),
    warpingFunction_eq_sqrt_two hq, Real.sq_sqrt (by norm_num),
    roundCylinderMetric_inner]
  exact congrArg (fun t : ℝ => 2 * t + v.2 * w.2) (roundMetric_inner q.1 v.1 w.1)

end DifferentialGeometry.Geometry.Metric
