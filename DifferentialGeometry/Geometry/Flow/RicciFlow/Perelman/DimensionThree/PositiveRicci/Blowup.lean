import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Extinction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Estimate.Pinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.ThreeManifold

set_option autoImplicit false

noncomputable section

universe u

namespace DifferentialGeometry.RicciFlow
namespace HamiltonPositiveRicci

open _root_.Bundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

def hamiltonRescaledBall
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (i : Nat) (r : Real) (hr : 0 < r) :
    Perelman.FlowMetricBall (hamiltonRescaledSolution (I := I) P Q hsel i)
      (hamiltonRescaledInitialTime (I := I) P Q hsel i) where
  center := Q.point i
  radius := r
  radius_pos := hr

end HamiltonPositiveRicci
end DifferentialGeometry.RicciFlow
