module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Analysis.InnerProductSpace.TensorTrace

public section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection.MetricTrace


open _root_.Bundle

open scoped Manifold ContDiff BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}

theorem component_le_sqrt
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {s : Nat} (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorField.Tensor0SSpace s I x) (slots : Fin s -> Idx) :
    |TensorField.Coordinates.component0S (I := I) basis A slots| <=
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s A) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv A]
  exact Finset.single_le_sum
    (fun slots' _ => sq_nonneg (TensorField.Coordinates.component0S (I := I) basis A slots'))
    (Finset.mem_univ slots)

theorem trace_normSq_le
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {s : Nat} (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (T : TensorField.Tensor0SSpace (s + 2) I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T) <=
      (Fintype.card (Fin s -> Idx) : Real) * (Fintype.card Idx : Real) ^ 2 *
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 2) T := by
  classical
  let D0 := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D0.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D0.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D0.toCore.toCore
  have hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    have h := (hinv i j).2
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h
  have horth : Orthonormal ℝ basis := by
    rw [orthonormal_iff_ite]
    intro i j
    change g.inner x (basis i) (basis j) = if i = j then 1 else 0
    exact hON i j
  let b := basis.toOrthonormalBasis horth
  have hb : b.toBasis = basis := Module.Basis.toBasis_toOrthonormalBasis basis horth
  have hb' : (b : Idx → TangentSpace I x) = basis := by
    rw [← OrthonormalBasis.coe_toBasis, hb]
  have hinput : ∀ (i : Idx) (tail : Fin s → TangentSpace I x),
      metricTraceInput (I := I) (basis i) (basis i) tail =
        (Fin.cons (basis i) (Fin.cons (basis i) tail) : Fin (s + 2) → TangentSpace I x) := by
    intro i tail
    funext a
    refine Fin.cases ?_ (fun a1 => ?_) a
    · rfl
    · refine Fin.cases ?_ (fun a2 => ?_) a1 <;> rfl
  have htraceComp : forall slots : Fin s -> Idx,
      TensorField.Coordinates.component0S (I := I) basis (metricTraceFirstTwo0STensor (I := I) g T) slots =
        ∑ i : Idx, T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (slots j)))) := by
    intro slots
    rw [TensorField.Coordinates.component0S_apply, metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) hinv]
    simp only [metricTrace0S2InBasis, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric,
      ite_mul, one_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
      rw [hinput i (fun j => basis (slots j))]
    · intro j _ hji
      simp only [ite_eq_right (Ne.symm hji)]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  have hnormTrace : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s
        (metricTraceFirstTwo0STensor (I := I) g T) =
      normSq b s (metricTraceFirstTwo b s (fun v : Fin (s + 2) → TangentSpace I x => T v)) := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
    simp only [normSq, metricTraceFirstTwo]
    apply Finset.sum_congr rfl
    intro slots _
    rw [htraceComp slots, hb']
  have hnormT : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 2) T =
      normSq b (s + 2) (fun v : Fin (s + 2) → TangentSpace I x => T v) := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x (s + 2) basis hinv]
    simp only [normSq, TensorField.Coordinates.component0S]
    rw [hb']
  rw [hnormTrace, hnormT]
  exact normSq_metricTraceFirstTwo_le_card b s
    (fun v : Fin (s + 2) → TangentSpace I x => T v)

theorem trace_normSq_rank_le
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {s : Nat} (T : TensorField.Tensor0SSpace (s + 2) I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T) <=
      (Module.finrank Real E : Real) ^ (s + 2) *
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 2) T := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let _ : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := ob.toBasis
  have hON : forall i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x)
      (ob.toBasis i) (ob.toBasis j)]
    change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
    rw [← hinner]
    exact ob.inner_eq_ite i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  have h := trace_normSq_le (I := I) g basis hinv T
  have hrank : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
  rw [hrank] at h
  simpa [basis, pow_add] using h


end DifferentialGeometry.Geometry.Connection.MetricTrace
