module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Curvature.ConformalScalar
public import DifferentialGeometry.Geometry.Metric.ConformalCylinder
public import DifferentialGeometry.Geometry.Operator.Cylinder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornEndFrontier.Defs
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksFlip
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapTrim

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Neck.FiniteHorn
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]

theorem _root_.DifferentialGeometry.Geometry.Neck.not_scalarBoundedAbove_conformalCylinderMetric {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : delta ^ 2 < 1 / 2) : ¬ ScalarBoundedAbove (conformalCylinderMetric delta) := by
  rintro ⟨C, hC⟩
  obtain ⟨x, hx⟩ := DifferentialGeometry.Geometry.Neck.exists_metricScalarAt_conformalCylinderMetric_gt hdelta hsmall C
  exact absurd (hC x) (not_le.mpr hx)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
