module

public import DifferentialGeometry.Geometry.Metric.Comparison.Naturality
public import DifferentialGeometry.Geometry.Neck.CylinderReference

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness

noncomputable def toGeneralMetricComparison
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M} {F : Cylinder → M}
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps) :
    DifferentialGeometry.MetricComparison h g F U times order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

noncomputable def ofGeneralMetricComparison
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeSpaceModel ∞ M]
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M} {F : Cylinder → M}
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : DifferentialGeometry.MetricComparison h g F U times order eps) :
    MetricComparisonOn h g F U times order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
