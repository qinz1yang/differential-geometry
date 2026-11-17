module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.Metric.CovariantTimeNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Components
public import DifferentialGeometry.Geometry.TensorField.Coordinates.CoordinateBasis

@[expose] public section

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric

private theorem trace_ricStar {ι : Type*} [Fintype ι] {s : ℕ}
    (R : ι → ι → ℝ) (hR : ∀ i j, R i j = R j i)
    (A : (Fin (s + 2) → ι) → ℝ) (m : Fin s → ι) :
    (∑ i : ι, covariantEndomorphismActionArray R A (Fin.cons i (Fin.cons i m))) =
      covariantEndomorphismActionArray R (fun n => ∑ i : ι, A (Fin.cons i (Fin.cons i n))) m +
        2 * ∑ i : ι, ∑ j : ι, R i j * A (Fin.cons i (Fin.cons j m)) := by
  classical
  have he (i : ι) : covariantEndomorphismActionArray R A (Fin.cons i (Fin.cons i m)) =
      (∑ j : ι, R i j * A (Fin.cons j (Fin.cons i m))) +
        ((∑ j : ι, R i j * A (Fin.cons i (Fin.cons j m))) +
          ∑ q : Fin s, ∑ j : ι, R (m q) j * A (Fin.cons i (Fin.cons i (Function.update m q j)))) := by
    simp only [covariantEndomorphismActionArray, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update]
  have hswap : (∑ i : ι, ∑ j : ι, R i j * A (Fin.cons j (Fin.cons i m))) =
      ∑ i : ι, ∑ j : ι, R i j * A (Fin.cons i (Fin.cons j m)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hR j i]
  have htail : (∑ i : ι, ∑ q : Fin s, ∑ j : ι,
      R (m q) j * A (Fin.cons i (Fin.cons i (Function.update m q j)))) =
        covariantEndomorphismActionArray R (fun n => ∑ i : ι, A (Fin.cons i (Fin.cons i n))) m := by
    rw [Finset.sum_comm]
    unfold covariantEndomorphismActionArray
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [he, Finset.sum_add_distrib]
  rw [hswap, htail]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem trace_eq_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} {x : M}
    (g : SmoothRiemannianMetric I M) (basis : Module.Basis ι ℝ (TangentSpace I x))
    (B : ι → ι → ℝ) (hB : MetricInverseInBasis g x basis B) (T : Tensor0SSpace (s + 2) I x) :
    metricTraceFirstTwo0STensor g T = metricTrace0S2TensorInBasis basis B T := by
  apply tensor0SSpace_ext s x
  intro v
  rw [metricTraceFirstTwo0STensor_apply, metricTrace0S2TensorInBasis_apply]
  exact metricTraceFirstTwo0SAt_eq_sum_basis g basis B hB T v

omit [FiniteDimensional ℝ E] in
private theorem trace_basis_component {ι : Type*} [Fintype ι] {s : ℕ} {x : M}
    (basis : Module.Basis ι ℝ (TangentSpace I x)) (B : ι → ι → ℝ)
    (T : Tensor0SSpace (s + 2) I x) (m : Fin s → ι) :
    component0S basis (metricTrace0S2TensorInBasis basis B T) m =
      ∑ i : ι, ∑ j : ι, B i j * component0S basis T (Fin.cons i (Fin.cons j m)) := by
  rw [component0S_apply, metricTrace0S2TensorInBasis_apply]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [component0S_apply]
  apply congrArg T
  funext q
  refine Fin.cases ?_ (fun q1 => ?_) q
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) q1 <;> rfl

private theorem trace_component_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (T : Tensor0SSpace (s + 2) I x) (m : Fin s → ι) :
    component0S basis (metricTraceFirstTwo0STensor g T) m =
      ∑ i : ι, component0S basis T (Fin.cons i (Fin.cons i m)) := by
  rw [trace_eq_basis g basis identityInvMetric
    (metricInverseInBasis_identity_of_orthonormal g basis horth), trace_basis_component]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp

variable [T2Space M] [BoundarylessManifold I M]

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.RicciFlow.Evolution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

protected theorem metricTraceFirstTwo_ricciTimeCorrection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace (s + 2) I x)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    metricTraceFirstTwo0STensor g (ricciTimeCorrection g T) =
      ricciTimeCorrection g (metricTraceFirstTwo0STensor g T) +
        (2 : ℝ) • metricTrace0S2TensorInBasis basis
          (fun i j => ricciTensor g x (basis i) (basis j)) T := by
  apply ext0S_basis basis
  intro m
  rw [component0S_add, component0S_smul, DifferentialGeometry.Geometry.Metric.trace_basis_component,
    DifferentialGeometry.Geometry.Metric.trace_component_orthonormal g basis horth]
  have hc (r : ℕ) (V : Tensor0SSpace r I x) (n : Fin r → ι) :
      component0S basis (ricciTimeCorrection g V) n =
        covariantEndomorphismActionArray (fun i j => ricciTensor g x (basis i) (basis j))
          (fun v => component0S basis V v) n :=
    ricciTimeCorrection_component g V basis horth n
  simp only [hc]
  have he : (fun n => component0S basis (metricTraceFirstTwo0STensor g T) n) =
      (fun n => ∑ i : ι, component0S basis T (Fin.cons i (Fin.cons i n))) :=
    funext (DifferentialGeometry.Geometry.Metric.trace_component_orthonormal g basis horth T)
  rw [he]
  exact DifferentialGeometry.Geometry.Metric.trace_ricStar (fun i j => ricciTensor g x (basis i) (basis j))
    (fun i j => ricciTensor_symm g x (basis i) (basis j)) (component0S basis T) m

end DifferentialGeometry.RicciFlow.Evolution

end
