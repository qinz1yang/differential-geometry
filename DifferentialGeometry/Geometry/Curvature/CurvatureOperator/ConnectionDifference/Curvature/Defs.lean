module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open _root_.VectorField

section GeneralBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle 1 F V I]

def diffSec (cov₀ cov₁ : CovariantDerivative I F V)
    (X : Π b : M, TangentSpace I b) (Z : Π b : M, V b) : Π b : M, V b :=
  fun b => CovariantDerivative.difference cov₁ cov₀ b (Z b) (X b)

end GeneralBundle

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

variable (cov₀ cov₁ : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
  [CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞]

def covDerivDiff (X Y Z : Π b : M, TangentSpace I b) (x : M) : TangentSpace I x :=
  cov₀.toFun (diffSec cov₀ cov₁ Y Z) x (X x)
    - CovariantDerivative.difference cov₁ cov₀ x (Z x) (covApply cov₀ X Y x)
    - CovariantDerivative.difference cov₁ cov₀ x (covApply cov₀ X Z x) (Y x)

end Tangent

end Curvature
end Geometry
end DifferentialGeometry
