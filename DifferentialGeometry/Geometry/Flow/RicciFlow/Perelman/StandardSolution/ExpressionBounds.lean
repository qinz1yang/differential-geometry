module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.TimeExpression
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Neck.ExpressionBounds

public section

set_option autoImplicit false
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

private theorem order_gamma_le (k : ℕ) : (DifferentialGeometry.Geometry.Neck.CurvatureExpression.gamma k).maxOrder ≤ k + 1 := by
  simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.gamma, DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder]
  refine max_le (max_le ?_ ?_) ?_
  all_goals
    apply DifferentialGeometry.Geometry.Neck.order_sumFin_le
    intro q
    change max 1 k ≤ k + 1
    omega

private theorem order_comm_le (k : ℕ) : (DifferentialGeometry.Geometry.Neck.CurvatureExpression.comm k).maxOrder ≤ k + 1 := by
  simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.comm, DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder]
  refine max_le (max_le ?_ ?_) ?_
  · apply DifferentialGeometry.Geometry.Neck.order_sumFin_le
    intro q
    change max 1 k ≤ k + 1
    omega
  · apply DifferentialGeometry.Geometry.Neck.order_sumFin_le
    intro q
    change max 0 (k + 1) ≤ k + 1
    omega
  · apply DifferentialGeometry.Geometry.Neck.order_sumFin_le
    intro q
    split <;> change max (k + 1) 0 ≤ k + 1 <;> omega

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_residual_le (k : ℕ) : (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).maxOrder ≤ k := by
  induction k with
  | zero => change 0 ≤ 0; exact le_rfl
  | succ k ih =>
      have hs := DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_spatialDerivative_le (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k)
      have hc := order_comm_le k
      have hg := order_gamma_le k
      simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual, DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder]
      omega

private theorem order_timeLeaf_le (k : ℕ) : (DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeLeaf k).maxOrder ≤ k + 2 := by
  have hr := DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_residual_le k
  have ha := DifferentialGeometry.Geometry.Neck.order_action_le (DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature k)
  change max (max (k + 2) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).maxOrder)
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature k).ricciAction.maxOrder ≤ k + 2
  change (DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature k).ricciAction.maxOrder ≤ k at ha
  omega

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_timeDerivative_le {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s) :
    A.timeDerivative.maxOrder ≤ A.maxOrder + 2 := by
  induction A with
  | curvature k => exact order_timeLeaf_le k
  | zero s => exact Nat.zero_le _
  | add A B ihA ihB => simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeDerivative, DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder]; omega
  | smul c A ih => exact ih
  | product A B ihA ihB => simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeDerivative, DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder]; omega
  | perm e A ih => exact ih
  | trace A ih => exact ih

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_timeIter_le {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s) (b : ℕ) :
    (A.timeIter b).maxOrder ≤ A.maxOrder + 2 * b := by
  induction b with
  | zero => exact Nat.le_add_right _ _
  | succ b ih =>
      have ht := DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_timeDerivative_le (A.timeIter b)
      change (A.timeIter b).timeDerivative.maxOrder ≤ A.maxOrder + 2 * (b + 1)
      omega

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_norm_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) (C : ℝ) (hC : 0 ≤ C)
    {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s)
    (hbound : ∀ k ≤ A.maxOrder, Real.sqrt (nablaKRm04NormSqIntrinsic S k t x) ≤ C) :
    Real.sqrt (normSq0S (S.metric t) x s (A.eval S t x)) ≤
      A.normBound (Module.finrank ℝ E) C := by
  let g := S.metric t
  obtain ⟨n, frame, basis, _, horth⟩ := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.exists_orthonormal_basis_at S t x
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal g basis horth
  induction A with
  | curvature k => exact hbound k le_rfl
  | zero s =>
      have hz : normSq0S g x s (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x) = 0 := by
        simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] using
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul g (0 : ℝ) (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x)
      change Real.sqrt (normSq0S g x s (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x)) ≤ 0
      rw [hz, Real.sqrt_zero]
  | @add s A B ihA ihB =>
      have ha := ihA (fun k hk => hbound k (hk.trans (Nat.le_max_left _ _)))
      have hb := ihB (fun k hk => hbound k (hk.trans (Nat.le_max_right _ _)))
      exact (_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le g x s (A.eval S t x) (B.eval S t x)).trans
        (add_le_add ha hb)
  | @smul s c A ih =>
      change Real.sqrt (normSq0S g x s (c • A.eval S t x)) ≤ |c| * A.normBound _ C
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.sqrt_normSq0S_smul]
      exact mul_le_mul_of_nonneg_left (ih hbound) (abs_nonneg c)
  | @product s q A B ihA ihB =>
      have ha := ihA (fun k hk => hbound k (hk.trans (Nat.le_max_left _ _)))
      have hb := ihB (fun k hk => hbound k (hk.trans (Nat.le_max_right _ _)))
      have he := DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_product g x basis hinv (A.eval S t) (B.eval S t)
      change Real.sqrt (normSq0S g x (s + q) (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct ∞ (A.eval S t) (B.eval S t) x)) ≤
        A.normBound _ C * B.normBound _ C
      rw [he, Real.sqrt_mul (normSq0S_nonneg g x s (A.eval S t x))]
      exact mul_le_mul ha hb (Real.sqrt_nonneg _) (A.normBound_nonneg _ C hC)
  | @perm s s' e A ih =>
      change Real.sqrt (normSq0S g x s' ((A.eval S t x).domDomCongr e)) ≤ A.normBound _ C
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr g x basis hinv e (A.eval S t x)]
      exact ih hbound
  | @trace s A ih =>
      have hh := Real.sqrt_le_sqrt (DifferentialGeometry.Geometry.Connection.MetricTrace.trace_normSq_rank_le g (A.eval S t x))
      rw [Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (ih hbound) (Real.sqrt_nonneg _))

variable [CompleteSpace E] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem curvature_mixed_time_bound {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (a b : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k ≤ a + 2 * b, Real.sqrt (nablaKRm04NormSqIntrinsic S k (t : ℝ) x) ≤ C) :
    Real.sqrt (normSq0S (S.metric (t : ℝ)) x (4 + a)
      (DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin S.metric
        (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r a x) D.carrier b (t : ℝ))) ≤
      ((DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature a).timeIter b).normBound (Module.finrank ℝ E) C := by
  have he := DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_timeIter S hS (.curvature a) b t x
  have ho := DifferentialGeometry.Geometry.Neck.CurvatureExpression.maxOrder_timeIter_le (.curvature a) b
  have hb := DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_norm_le S (t : ℝ) x C hC
    ((DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature a).timeIter b) (fun k hk => hbound k (hk.trans ho))
  exact (congrArg (fun U : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + a) I x =>
    Real.sqrt (normSq0S (S.metric (t : ℝ)) x (4 + a) U)) he).trans_le hb
end DifferentialGeometry.RicciFlow
