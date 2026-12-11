module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.UniformSpace.Periodic

public section


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem lt_of_sqrt_budget {ε τ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 100) (hτ : 0 ≤ τ)
    (hθ : 140 * Real.sqrt τ < ε ^ 2 / 20) : τ < 1 / 10000 := by
  have hs0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hε2 : ε ^ 2 < 1 / 10000 := by nlinarith
  have hs : Real.sqrt τ < 1 / 100 := by nlinarith
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ
  nlinarith

end DifferentialGeometry.Geometry.Collapse
