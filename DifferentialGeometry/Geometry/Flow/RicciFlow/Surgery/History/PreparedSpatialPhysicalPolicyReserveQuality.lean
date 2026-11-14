module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence

@[expose] public section

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def preparedSpatialCofinalRequest
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ :=
  fun Aact E rTerm qDeriv ρ =>
    (min (request Aact E rTerm qDeriv ρ).1 (E + 1)⁻¹,
      max (request Aact E rTerm qDeriv ρ).2.1 E,
      max (request Aact E rTerm qDeriv ρ).2.2.1 ⌈E⌉₊,
      (request Aact E rTerm qDeriv ρ).2.2.2)

end DifferentialGeometry.RicciFlow.Surgery
