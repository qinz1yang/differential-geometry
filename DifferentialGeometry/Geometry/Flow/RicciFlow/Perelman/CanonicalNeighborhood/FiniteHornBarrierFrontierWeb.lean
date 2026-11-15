module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EndChartTipSideDiameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted
  RealizedFiniteHorn.smooth RealizedFiniteHorn.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialPosition_of_hornRadialOuterPosition {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (houter : HornRadialOuterPosition g H ray d) : HornRadialPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mpr houter

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialOuterPosition_of_hornRadialExitPositionAtEndChart
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hexit : HornRadialExitPositionAtEndChart g H ray d) :
    HornRadialOuterPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mp
    (hornRadialPosition_of_hornRadialExitPositionAtEndChart g H ray d hd hzero hlarge hexit)

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialOuterPosition_of_endChartTipSideDiameterBound
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hdiam : EndChartTipSideDiameterBound g H ray d) : HornRadialOuterPosition g H ray d :=
  hornRadialOuterPosition_of_hornRadialExitPositionAtEndChart H ray d hd hzero hlarge
    (hornRadialExitPositionAtEndChart_of_endChartTipSideDiameterBound g H ray d hd hlarge hdiam)

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialOuterPosition_of_neckEndScaleWindow {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScaleWindow g H ray d) : HornRadialOuterPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mp
    (hornRadialPosition_of_neckEndScaleWindow g H ray d hd hzero hlarge hscale)

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialOuterPosition_of_neckEndScale {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScale g H ray d) : HornRadialOuterPosition g H ray d :=
  hornRadialOuterPosition_of_neckEndScaleWindow H ray d hd hzero hlarge
    (neckEndScaleWindow_of_neckEndScale g H ray d hscale)

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.nonempty_hornBarriers_of_hornRadialExitPositionAtEndChart
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hexit : HornRadialExitPositionAtEndChart g H ray d) : Nonempty (Geometry.Neck.FiniteHorn.HornBarriers H ray d) :=
  nonempty_hornBarriers_of_hornRadialPosition g H ray d hd hzero
    (hornRadialPosition_of_hornRadialExitPositionAtEndChart g H ray d hd hzero hlarge hexit)

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.nonempty_hornBarriers_of_endChartTipSideDiameterBound
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hdiam : EndChartTipSideDiameterBound g H ray d) : Nonempty (Geometry.Neck.FiniteHorn.HornBarriers H ray d) :=
  nonempty_hornBarriers_of_hornRadialPosition g H ray d hd hzero
    (hornRadialPosition_of_hornRadialExitPositionAtEndChart g H ray d hd hzero hlarge
      (hornRadialExitPositionAtEndChart_of_endChartTipSideDiameterBound g H ray d hd hlarge
        hdiam))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
