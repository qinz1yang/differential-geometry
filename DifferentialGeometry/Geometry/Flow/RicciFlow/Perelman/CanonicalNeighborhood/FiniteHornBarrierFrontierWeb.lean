module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EndChartTipSideDiameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting

public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted
  RealizedFiniteHorn.smooth RealizedFiniteHorn.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialPosition_of_hornRadialOuterPosition {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (houter : HornRadialOuterPosition g H ray d) : HornRadialPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mpr houter

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialOuterPosition_of_hornRadialExitPositionAtEndChart
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hexit : HornRadialExitPositionAtEndChart g H ray d) :
    HornRadialOuterPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mp
    (hornRadialPosition_of_hornRadialExitPositionAtEndChart g H ray d hd hzero hlarge hexit)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialOuterPosition_of_endChartTipSideDiameterBound
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hdiam : EndChartTipSideDiameterBound g H ray d) : HornRadialOuterPosition g H ray d :=
  hornRadialOuterPosition_of_hornRadialExitPositionAtEndChart H ray d hd hzero hlarge
    (hornRadialExitPositionAtEndChart_of_endChartTipSideDiameterBound g H ray d hd hlarge hdiam)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialOuterPosition_of_neckEndScaleWindow {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScaleWindow g H ray d) : HornRadialOuterPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mp
    (hornRadialPosition_of_neckEndScaleWindow g H ray d hd hzero hlarge hscale)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialOuterPosition_of_neckEndScale {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScale g H ray d) : HornRadialOuterPosition g H ray d :=
  hornRadialOuterPosition_of_neckEndScaleWindow H ray d hd hzero hlarge
    (neckEndScaleWindow_of_neckEndScale g H ray d hscale)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
