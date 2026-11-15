module

public import DifferentialGeometry.Geometry.Metric.Comparison.Naturality
public import DifferentialGeometry.Geometry.Neck.CylinderReference

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.toGeneralMetricComparison
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric Geometry.Neck.CylinderModel Geometry.Neck.Cylinder}
    {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {F : Geometry.Neck.Cylinder → M}
    {U : Set Geometry.Neck.Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : Geometry.Metric.Comparison.MetricComparisonOn h g F U times order eps) :
    DifferentialGeometry.MetricComparison h g F U times order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.ofGeneralMetricComparison
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric Geometry.Neck.CylinderModel Geometry.Neck.Cylinder}
    {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {F : Geometry.Neck.Cylinder → M}
    {U : Set Geometry.Neck.Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : DifferentialGeometry.MetricComparison h g F U times order eps) :
    Geometry.Metric.Comparison.MetricComparisonOn h g F U times order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
