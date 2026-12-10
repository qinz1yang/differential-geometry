module

public import Mathlib.LinearAlgebra.Trace
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

@[expose] public section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric


noncomputable section

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

def adjointRS
    {g : SmoothRiemannianMetric I M} {x : M}
    (r s : Nat) (A : TensorField.TensorRSSpace r s I x) :
    TensorField.Tensor0SSpace s I x →ₗ[Real] TensorField.Tensor0SSpace r I x :=
  MetricFiberData.adjoint
    (tensor0SMetricData (I := I) g x r)
    (tensor0SMetricData (I := I) g x s)
    A.toLinearMap

theorem adjointRS_inner
    {g : SmoothRiemannianMetric I M} {x : M}
    (r s : Nat) (A : TensorField.TensorRSSpace r s I x)
    (Y : TensorField.Tensor0SSpace s I x) (X : TensorField.Tensor0SSpace r I x) :
    inner0S (I := I) g x r (adjointRS (I := I) (g := g) (x := x) r s A Y) X =
      inner0S (I := I) g x s Y (A X) := by
  change (tensor0SMetricData (I := I) g x r).flat
      (((tensor0SMetricData (I := I) g x r).adjoint
        (tensor0SMetricData (I := I) g x s) A.toLinearMap) Y) X =
    (tensor0SMetricData (I := I) g x s).flat Y (A.toLinearMap X)
  exact MetricFiberData.adjoint_inner
    (tensor0SMetricData (I := I) g x r)
    (tensor0SMetricData (I := I) g x s)
    A.toLinearMap Y X

def innerRS
    {g : SmoothRiemannianMetric I M} {x : M}
    (r s : Nat) (A B : TensorField.TensorRSSpace r s I x) : Real :=
  LinearMap.trace Real (TensorField.Tensor0SSpace r I x)
    ((adjointRS (I := I) (g := g) (x := x) r s A).comp B.toLinearMap)

@[simp] theorem innerRS_eq_trace
    {g : SmoothRiemannianMetric I M} {x : M}
    (r s : Nat) (A B : TensorField.TensorRSSpace r s I x) :
    innerRS (I := I) (g := g) (x := x) r s A B =
      LinearMap.trace Real (TensorField.Tensor0SSpace r I x)
        ((adjointRS (I := I) (g := g) (x := x) r s A).comp B.toLinearMap) := by
  rfl

def normSqRS
    {g : SmoothRiemannianMetric I M} {x : M}
    (r s : Nat) (A : TensorField.TensorRSSpace r s I x) : Real :=
  innerRS (I := I) (g := g) (x := x) r s A A

@[simp] theorem normSqRS_eq_inner
    {g : SmoothRiemannianMetric I M} {x : M}
    (r s : Nat) (A : TensorField.TensorRSSpace r s I x) :
    normSqRS (I := I) (g := g) (x := x) r s A =
      innerRS (I := I) (g := g) (x := x) r s A A := by
  rfl

abbrev TensorRSTimeField
    (I : ModelWithCorners Real E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (Time : Type*) (r s : Nat) :=
  Time -> (x : M) -> TensorField.TensorRSSpace r s I x

def tensorNormSqRS
    (g : Time -> SmoothRiemannianMetric I M)
    {r s : Nat}
    (A : TensorRSTimeField I M Time r s) :
    Time -> M -> Real :=
  fun t x => normSqRS (I := I) (g := g t) (x := x) r s (A t x)

end


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
