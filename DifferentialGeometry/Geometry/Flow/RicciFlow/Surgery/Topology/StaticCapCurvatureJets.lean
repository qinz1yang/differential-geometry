module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardActionComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCurvatureComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapHistory
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
  (S : E.PresentedStaticCap fixed D m ε b)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.metricDerivNorm_window_lt {i : ℕ} (hi : i ≤ m) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)
    (hx : ‖x.val‖ < D) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i S.witness.windowMetric (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) x < ε := by
  have hclose := S.witness.window_closeness
  rw [DifferentialGeometry.Geometry.Neck.standardCapMetric_eq_metric] at hclose
  obtain ⟨C, -, hC⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_bddOn (DifferentialGeometry.Geometry.Neck.isCompact_standardCapWindow_norm_le D) m
    S.witness.windowMetric (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
  have hbdd : BddAbove {r : ℝ | ∃ a' : ℕ, a' ≤ m ∧ ∃ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D,
      y ∈ {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖y.val‖ < D} ∧
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a' S.witness.windowMetric
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) y = r} := by
    refine ⟨C, ?_⟩
    rintro r ⟨a', ha', y, hy, rfl⟩
    exact hC a' ha' y (show ‖y.val‖ ≤ D from le_of_lt hy)
  exact (le_csSup hbdd ⟨i, hi, x, hx, rfl⟩).trans_lt hclose

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.window_isLocalDiffeomorph : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ S.window :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv S.window
    S.window_smooth.contMDiff
    (fun p => (S.window_smooth.isImmersion.isImmersionAt p).mfderiv_injective (by simp)) rfl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.curvDerivNormSq_output_window (i : ℕ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) :
    curvDerivNormSq i E.outputMetric (S.window x) =
      S.neck.scale ^ (i + 2) * curvDerivNormSq i S.witness.windowMetric x :=
  curvDerivNormSq_eq_of_scaled_local_isometry S.witness.windowMetric E.outputMetric S.window
    S.window_isLocalDiffeomorph S.neck.scale_pos S.window_inner i x

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.metricScalarAt_output_window (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) :
    metricScalarAt E.outputMetric (S.window x) =
      S.neck.scale * metricScalarAt S.witness.windowMetric x := by
  have hq := S.neck.scale_pos
  have hg : S.witness.windowMetric = localPullMetric (scaleMetric S.neck.scale hq E.outputMetric)
      S.window S.window_isLocalDiffeomorph := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, scaleMetric_inner]
    exact S.window_inner y v w
  rw [hg, metricScalarAt_localPullMetric_scaleMetric, ← mul_assoc, mul_inv_cancel₀ hq.ne',
    one_mul]

end MetricCutCapEvent.PresentedStaticCap

theorem exists_presentedStaticCap_window_curvature_bounds :
    ∃ ε₀ c B : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 ≤ B ∧
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
        {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m ε b), ε ≤ ε₀ → 4 ≤ m →
      ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖x.val‖ < D →
        c * S.neck.scale ≤ metricScalarAt E.outputMetric (S.window x) ∧
        ∀ i ≤ 2, curvDerivNormSq i E.outputMetric (S.window x) ≤ B * S.neck.scale ^ (i + 2) := by
  obtain ⟨S₀⟩ := standard_solution_nonempty
  obtain ⟨ε₀, A₀, hε₀, hA₀, hjet₀⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      0 le_rfl zero_lt_one 0
  obtain ⟨ε₁, A₁, hε₁, hA₁, hjet₁⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      0 le_rfl zero_lt_one 1
  obtain ⟨ε₂, A₂, hε₂, hA₂, hjet₂⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      0 le_rfl zero_lt_one 2
  obtain ⟨eta, heta, hlower⟩ :=
    exists_uniform_standard_metric_scalar_lower_comparison 0 le_rfl zero_lt_one
  obtain ⟨c₀, hc₀, hscalar₀⟩ := exists_standard_scalar_lower_bound
  set B : ℝ := A₀ + A₁ + A₂ with hBdef
  set δ : ℝ := min (min ε₀ ε₁) (min ε₂ eta) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ heta)
  refine ⟨δ, c₀ / 2, B, hδ, by positivity, by positivity, ?_⟩
  intro P Q a s E fixed D ε m b S hε hm x hx
  have h0 : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl, le_rfl⟩
  have hsmall : ∀ i ≤ 4, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i S.witness.windowMetric
      ((S₀.val.metric 0).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) x ≤ δ := by
    intro i hi
    rw [S₀.val.initial]
    exact ((S.metricDerivNorm_window_lt (hi.trans hm) x hx).trans_le hε).le
  have hjS : ∀ i ≤ 2, curvDerivNormSq i S.witness.windowMetric x ≤ B := by
    intro i hi
    interval_cases i
    · have h := hjet₀ _ S.witness.windowMetric S₀ 0 h0 x fun i hi =>
        (hsmall i (by omega)).trans ((min_le_left _ _).trans (min_le_left _ _))
      linarith only [h, hBdef, hA₁, hA₂]
    · have h := hjet₁ _ S.witness.windowMetric S₀ 0 h0 x fun i hi =>
        (hsmall i (by omega)).trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith only [h, hBdef, hA₀, hA₂]
    · have h := hjet₂ _ S.witness.windowMetric S₀ 0 h0 x fun i hi =>
        (hsmall i (by omega)).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [h, hBdef, hA₀, hA₁]
  have hRS : c₀ / 2 ≤ metricScalarAt S.witness.windowMetric x := by
    have h := (hlower S₀ (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) S.witness.windowMetric 0 h0 x fun i hi =>
      (hsmall i (by omega)).trans ((min_le_right _ _).trans (min_le_right _ _))).2
    rw [RicciRestriction.metricScalarAt_restrictOpen] at h
    have hQ := hscalar₀ S₀ x.val 0 ⟨le_rfl, zero_lt_one⟩
    rw [sub_zero, div_one] at hQ
    linarith only [h, hQ]
  have hq := S.neck.scale_pos
  refine ⟨?_, fun i hi => ?_⟩
  · rw [S.metricScalarAt_output_window x, mul_comm (c₀ / 2)]
    exact mul_le_mul_of_nonneg_left hRS hq.le
  · rw [S.curvDerivNormSq_output_window i x, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hjS i hi) (pow_nonneg hq.le _)

end DifferentialGeometry.RicciFlow.Surgery.Topology
