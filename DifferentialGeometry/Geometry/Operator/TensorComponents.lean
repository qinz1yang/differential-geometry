module

public import DifferentialGeometry.Geometry.TensorField.Coordinates.Components
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Tensor0SBundle

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_tensor0SFieldProduct {s q : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (B : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) q)
    {n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (slots : Fin (s + q) → Fin n) :
    component0S (I := I) basis (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) slots =
      component0S (I := I) basis (A x) (fun a => slots (Fin.castAdd q a)) *
        component0S (I := I) basis (B x) (fun a => slots (Fin.natAdd s a)) := by
  rw [component0S_apply, tensor0SField_product_apply]
  simp only [Function.comp_def]
  rw [← component0S_apply (I := I) (A := A x) basis (fun a => slots (Fin.castAdd q a)),
    ← component0S_apply (I := I) (A := B x) basis (fun a => slots (Fin.natAdd s a))]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_metricTraceFirstTwoField {s : ℕ}
    (g : SmoothRiemannianMetric I M) {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (slots : Fin s → Fin n) :
    component0S (I := I) basis (metricTraceFirstTwoField (I := I) (M := M) g A x) slots =
      ∑ i : Fin n, ∑ j : Fin n,
        basisInvMetric (I := I) g x basis i j *
          component0S (I := I) basis (A x) (Fin.cons i (Fin.cons j slots)) := by
  rw [component0S_apply, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
    (basisInvMetric (I := I) g x basis) (basisInvMetric_isInverse (I := I) g x basis) _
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
  rw [harg, ← component0S_apply]

end Tensor0SBundle
end DifferentialGeometry
