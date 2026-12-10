module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u

namespace DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci


open _root_.Bundle
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Topology.ThreeManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

def hamiltonRescaledBall
    {g0 : SmoothRiemannianMetric I M}
    (P : DimensionThree.PositiveRicci.HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : DimensionThree.PositiveRicci.HamiltonBlowup M) (hsel : DimensionThree.PositiveRicci.hamiltonBlowupPointSelection (I := I) P Q)
    (i : Nat) (r : Real) (hr : 0 < r) :
    Noncollapsing.FlowMetricBall (DimensionThree.PositiveRicci.hamiltonRescaledSolution (I := I) P Q hsel i)
      (DimensionThree.PositiveRicci.hamiltonRescaledInitialTime (I := I) P Q hsel i) where
  center := Q.point i
  radius := r
  radius_pos := hr


end DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci
