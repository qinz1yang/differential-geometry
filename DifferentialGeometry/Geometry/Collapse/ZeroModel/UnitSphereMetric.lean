module

public import DifferentialGeometry.Analysis.Analytic.CompactlySupportedLaplaceTransform
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.PrescribedVelocityHomotopy
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.VectorBundle.RankOneQuotient.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Module Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.VectorBundle.RankOneQuotient

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

end DifferentialGeometry.Geometry.Collapse.ZeroModel
