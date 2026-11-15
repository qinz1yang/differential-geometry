module

public import DifferentialGeometry.Geometry.Neck.ComparisonVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactDomainTransport
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder
public import DifferentialGeometry.Geometry.Metric.OpenRestrictionVolume
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Metric.Gluing

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

variable {P : Type v} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P]

theorem CompactDomain.map_volume_reserve
    (Dom : CompactDomain P) {k : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P}
    {gt : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} (F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (hDsrc : Dom.carrier ⊆ F.source)
    {U : Set P} {times : Set ℝ} {order : ℕ} {eps Q : ℝ} (hQ : 0 < Q)
    (C : Metric.Comparison.MetricComparisonOn (fun _ => k) (fun _ => scaleMetric Q hQ gt)
      (F : P → M) U times order eps)
    {s : ℝ} (hs : s ∈ times) (heps : 0 ≤ eps) (heps1 : eps < 1)
    {V : Set P} (hV : IsOpen V) (hVU : V ⊆ U) (hVsrc : V ⊆ F.source)
    (hDV : Dom.carrier ⊆ V) {R Cm : ℝ}
    (hmodel : ENNReal.ofReal (Cm⁻¹ / (R * Real.sqrt R)) ≤
      riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel P k Dom.carrier) :
    ENNReal.ofReal
        ((Cm * (R * Real.sqrt R) / Real.sqrt ((1 - eps) ^ 3))⁻¹ / (Q * Real.sqrt Q)) ≤
      riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M gt (Dom.map F hDsrc).carrier := by
  rw [CompactDomain.map_carrier]
  exact volume_reserve_image_of_scaled_comparison F hQ C hs heps heps1 hV hVU hVsrc
    Dom.compact hDV hmodel

end DifferentialGeometry.Geometry.Neck

end
