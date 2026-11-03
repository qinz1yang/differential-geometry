module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeModelCore
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem le_of_le_edgeModelCore {Z : Type*} {F : Z → ℝ} {x : Z} {c : ℝ} (hc : 2 < c)
    (hx : c ≤ edgeModelCore F x) : c ≤ F x := by
  by_cases hF : F x ≤ 2
  · have h2 := edgeSublevelProfile_le_two hF
    change c ≤ edgeSublevelProfile (F x) at hx
    linarith
  · push Not at hF
    have h1 := edgeSublevelProfile_eq_self hF.le
    change c ≤ edgeSublevelProfile (F x) at hx
    linarith

end DifferentialGeometry.Geometry.Collapse
