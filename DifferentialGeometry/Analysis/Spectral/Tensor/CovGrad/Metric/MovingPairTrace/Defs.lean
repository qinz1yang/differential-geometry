module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Retag
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def slotExtendTwo (g : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g 0 4) : SmoothCcTensor g 2 6 :=
  slotExtend (I := I) (M := M) g 1 5
    (slotExtend (I := I) (M := M) g 0 4 X)

def movingMetricDoubleTraceField (g gm : SmoothRiemannianMetric I M) (s : ℕ) :
    SmoothCcTensor g (s + 2) s :=
  SmoothCcTensor.retagEquiv gm g (s + 2) s
    (cometricDoubleTraceField (I := I) gm s)

def movingMetricPairTraceOperator (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 6 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 6 4 2
    (movingMetricDoubleTraceField (I := I) (M := M) g gm 2)
    (movingMetricDoubleTraceField (I := I) (M := M) g gm 4)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
