module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Reaction.PositiveRicciReaction
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.ReactionPreservation
public import DifferentialGeometry.Analysis.InnerProductSpace.PositiveSemidefinite

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def ricciUpperBoundReactAt
    (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor02At (I := I) (M := M) x) :
    Tensor02At (I := I) (M := M) x :=
  let trA := metricTracePair0SAt (I := I) g A
  let Ric := trA • metricTensorField (I := I) g x - A
  let sc := metricTracePair0SAt (I := I) g Ric
  inner0S (I := I) g x 2 Ric Ric • metricTensorField (I := I) g x -
    sc • Ric - Analysis.Parabolic.ricciReaction3At (I := I) (M := M) g Ric

end DifferentialGeometry.Analysis.Parabolic
