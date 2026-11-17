module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Metric.Collar.CollarDiameter

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Collar
open DifferentialGeometry.RicciFlow.Surgery.Topology


end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
