module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Exponential.Inverse.Branch




section ChartDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def modelMFDerivAt (f : E → M) (u : E) : E →L[Real] E :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) (f u)).toContinuousLinearMap.comp
    ((mfderiv 𝓘(Real, E) I f u).comp
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) u).symm.toContinuousLinearMap)

end ChartDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [Module.Finite Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

structure ExponentialInverseBranch
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) where
  hom : PartialDiffeomorph 𝓘(Real, E) I E M ∞
  hom_eq :
    EqOn
      (fun u : E =>
        Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
          ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm u))
      hom
      hom.source

namespace ExponentialInverseBranch

def inv
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : ExponentialInverseBranch (I := I) g hEnorm p) : M → E :=
  B.hom.symm

def dom
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : ExponentialInverseBranch (I := I) g hEnorm p) : Set M :=
  B.hom.target

end ExponentialInverseBranch




end DifferentialGeometry.Geometry.Exponential.Inverse.Branch
