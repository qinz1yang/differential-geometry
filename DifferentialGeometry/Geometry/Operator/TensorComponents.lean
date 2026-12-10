module

public import DifferentialGeometry.Geometry.TensorField.Coordinates.Components
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Geometry.Connection.MetricTrace
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_tensor0SFieldProduct {s q : ℕ}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) q)
    {n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (slots : Fin (s + q) → Fin n) :
    TensorField.Coordinates.component0S (I := I) basis (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) slots =
      TensorField.Coordinates.component0S (I := I) basis (A x) (fun a => slots (Fin.castAdd q a)) *
        TensorField.Coordinates.component0S (I := I) basis (B x) (fun a => slots (Fin.natAdd s a)) := by
  rw [TensorField.Coordinates.component0S_apply, Connection.TensorNabla.Tensor0S.Algebra.tensor0SField_product_apply]
  simp only [Function.comp_def]
  rw [← TensorField.Coordinates.component0S_apply (I := I) (A := A x) basis (fun a => slots (Fin.castAdd q a)),
    ← TensorField.Coordinates.component0S_apply (I := I) (A := B x) basis (fun a => slots (Fin.natAdd s a))]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_metricTraceFirstTwoField {s : ℕ}
    (g : SmoothRiemannianMetric I M) {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (slots : Fin s → Fin n) :
    TensorField.Coordinates.component0S (I := I) basis (metricTraceFirstTwoField (I := I) (M := M) g A x) slots =
      ∑ i : Fin n, ∑ j : Fin n,
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g x basis i j *
          TensorField.Coordinates.component0S (I := I) basis (A x) (Fin.cons i (Fin.cons j slots)) := by
  rw [TensorField.Coordinates.component0S_apply, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g x basis) (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) g x basis) _
    (fun q => basis (slots q))]
  simp only [metricTrace0S2InBasis]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have harg : metricTraceInput (I := I) (basis i) (basis j) (fun q => basis (slots q))
      = (fun a : Fin (s + 2) =>
          basis ((Fin.cons i (Fin.cons j slots) : Fin (s + 2) → Fin n) a)) := by
    funext a
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
        cases a using Fin.cases with
        | zero => rfl
        | succ a => rfl
  rw [harg, ← TensorField.Coordinates.component0S_apply]


end DifferentialGeometry.Geometry.Operator
