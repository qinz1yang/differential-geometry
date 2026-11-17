module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] Geometry.Neck.FiniteHorn.ambientMetric
attribute [local instance] Geometry.Neck.FiniteHorn.EndAngles.metric

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialExitPositionAtEndChart_of_hornRadialOuterPosition
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hout : HornRadialOuterPosition g H ray d) :
    HornRadialExitPositionAtEndChart g H ray d := by
  intro e he he10
  filter_upwards [hout e he he10] with i hi hx x hxfar
  have htube : neckTube g H ray d i = (endChart g H (ray.point (d i)) hx).cross.tube := by
    rw [neckTube, dite_eq_left hx]
  rw [htube] at hi
  exact hi x hxfar

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialExitPositionAtEndChart_iff_hornRadialOuterPosition
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) :
    HornRadialExitPositionAtEndChart g H ray d ↔ HornRadialOuterPosition g H ray d := by
  refine ⟨?_, fun hout =>
    hornRadialExitPositionAtEndChart_of_hornRadialOuterPosition H ray d hout⟩
  intro hexit e he he10
  filter_upwards [hexit e he he10, eventually_mem_tail g H ray d hd hzero] with i hi hgood
  intro x hxfar
  have htube : neckTube g H ray d i = (endChart g H (ray.point (d i)) hgood).cross.tube := by
    rw [neckTube, dite_eq_left hgood]
  rw [htube]
  exact hi hgood x hxfar

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialPosition_iff_hornRadialExitPositionAtEndChart
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop) :
    HornRadialPosition g H ray d ↔ HornRadialExitPositionAtEndChart g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).trans
    (hornRadialExitPositionAtEndChart_iff_hornRadialOuterPosition H ray d hd hzero).symm

theorem _root_.DifferentialGeometry.Geometry.Neck.finite_horn_barriers_iff_without_endGeometry (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) :
    (∀ (H : Geometry.Neck.FiniteHorn g) (_endData : Geometry.Neck.FiniteHorn.EndGeometry H) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
          Filter.atTop Filter.atTop →
        Nonempty (Geometry.Neck.FiniteHorn.HornBarriers H ray d)) ↔
      (∀ (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
          Filter.atTop Filter.atTop →
        Nonempty (Geometry.Neck.FiniteHorn.HornBarriers H ray d)) := by
  constructor
  · intro h H ray d hd hzero hlarge
    exact h H (Classical.choice (finite_horn_end_rays H)) ray d hd hzero hlarge
  · intro h H _endData ray d hd hzero hlarge
    exact h H ray d hd hzero hlarge

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
