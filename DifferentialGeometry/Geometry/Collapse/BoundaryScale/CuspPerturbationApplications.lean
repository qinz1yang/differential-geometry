module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.AnalyticData
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.NegativePlane
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CurvatureScaleGeometry
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspMetricEquivalence
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingAttainment
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleInterior
public import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalPerturbationUpper
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Topology.ThreeManifold Bundle
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem NearlyCuspidalBoundary.abs_height_deriv_le {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) (i : Fin B.count)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v : TangentSpace halfCollarModel p) :
    |v.2 0| ≤ 1.01 * Real.sqrt (g.inner ((B.collar i).toFun p)
      (mfderiv halfCollarModel W.model (B.collar i).toFun p v)
      (mfderiv halfCollarModel W.model (B.collar i).toFun p v)) :=
  (B.collar i).abs_height_deriv_le_of_le_hundredth hδ hp v

theorem ballVolume_firstVolumeScale_eq_of_distanceToBoundary_pos (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w)
    (hwc : w < euclideanThreeUnitBallVolume) :
    DifferentialGeometry.Geometry.Measure.ballVolume g p (Comparison.Volume.firstVolumeScale g p w) = ENNReal.ofReal (w * Comparison.Volume.firstVolumeScale g p w ^ 3) :=
  Comparison.Volume.ballVolume_firstVolumeScale_eq_of_pos g p hw
    (firstVolumeScale_pos_of_distanceToBoundary_pos W g p hd hw hwc)

end DifferentialGeometry.Geometry.Collapse
