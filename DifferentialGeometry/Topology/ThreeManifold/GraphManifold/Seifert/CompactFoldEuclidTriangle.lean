module

public import DifferentialGeometry.Geometry.Euclidean.EuclidShapeFold
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean
open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable (σ : EuclidShape)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.norm_rotOne (z : ℂ) : ‖σ.rotOne z‖ = ‖z - σ.vertexOne‖ := by
  rw [rotOne, norm_neg, norm_mul,
    show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.norm_rotTwo (z : ℂ) : ‖σ.rotTwo z‖ = ‖z - σ.vertexTwo‖ := by
  rw [rotTwo, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end DifferentialGeometry.Geometry.Euclidean.EuclidShape

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert
