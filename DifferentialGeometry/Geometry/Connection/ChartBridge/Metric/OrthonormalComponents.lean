module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm

public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

theorem inner0S_orthoBasis_eq_compContract
    [Module.Finite Real E]
    (g : SmoothRiemannianMetric I M) {x : M} {s : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A B : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    inner0S (I := I) g x s A B =
      ∑ m : Fin s → Idx,
        tensor0SComponent (I := I) A (fun i => basis i) m *
          tensor0SComponent (I := I) B (fun i => basis i) m := by
  classical
  rw [inner0S_eq_coord (I := I) g x s basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth) A B]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.coordInner0S_identity_eq_sum (I := I) (x := x) s A B basis]

theorem compNormSqMulti_orthoBasis_eq_normSq0S
    [FiniteDimensional Real E]
    (g : SmoothRiemannianMetric I M) {x : M} {s : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    TensorField.Coordinates.compNormSqMulti (fun idx : Fin s → Idx => A (fun p => basis (idx p))) =
      normSq0S (I := I) g x s A := by
  classical
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth) A]
  unfold TensorField.Coordinates.compNormSqMulti
  refine Finset.sum_congr rfl fun idx _ => ?_
  rfl

end DifferentialGeometry.Geometry.Connection
