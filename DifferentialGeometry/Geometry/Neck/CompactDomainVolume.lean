module

public import DifferentialGeometry.Geometry.Neck.ComparisonVolume
public import DifferentialGeometry.Geometry.Neck.CompactDomainTransport
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder
public import DifferentialGeometry.Geometry.Metric.OpenRestrictionVolume
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Metric.Gluing

public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

variable {P : Type v} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P]

theorem CompactDomain.map_volume_reserve
    (Dom : CompactDomain P) {k : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    {gt : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (hDsrc : Dom.carrier ⊆ F.source)
    {U : Set P} {times : Set ℝ} {order : ℕ} {eps Q : ℝ} (hQ : 0 < Q)
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => k) (fun _ => scaleMetric Q hQ gt)
      (F : P → M) U times order eps)
    {s : ℝ} (hs : s ∈ times) (heps : 0 ≤ eps) (heps1 : eps < 1)
    {V : Set P} (hV : IsOpen V) (hVU : V ⊆ U) (hVsrc : V ⊆ F.source)
    (hDV : Dom.carrier ⊆ V) {R Cm : ℝ}
    (hmodel : ENNReal.ofReal (Cm⁻¹ / (R * Real.sqrt R)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P k Dom.carrier) :
    ENNReal.ofReal
        ((Cm * (R * Real.sqrt R) / Real.sqrt ((1 - eps) ^ 3))⁻¹ / (Q * Real.sqrt Q)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gt (Dom.map F hDsrc).carrier := by
  rw [CompactDomain.map_carrier]
  exact volume_reserve_image_of_scaled_comparison F hQ C hs heps heps1 hV hVU hVsrc
    Dom.compact hDV hmodel

end DifferentialGeometry.Geometry.Neck

end
