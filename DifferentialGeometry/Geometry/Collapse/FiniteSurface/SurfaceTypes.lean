module

public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

theorem two_le_coe_add_one_of_three_le {r : ℕ∞} (hr : 3 ≤ r) : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
  have h1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (le_trans (by norm_num) hr : (1 : ℕ∞) ≤ r)
  calc (2 : ℕ∞ω) = 1 + 1 := one_add_one_eq_two.symm
    _ ≤ (r : ℕ∞ω) + 1 := add_le_add_left h1 1

end DifferentialGeometry.Geometry.Collapse
