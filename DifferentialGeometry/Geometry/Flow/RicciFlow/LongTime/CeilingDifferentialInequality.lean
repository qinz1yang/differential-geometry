module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarControl.TimeLocal
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace BackwardPointTrace

theorem scalar_le_two_mul_ceiling_trace
    {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {y : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) y)
    {Ctime : ℝ≥0} {qsel M : ℝ} (hM : 0 < M) (hqM : qsel ≤ M)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      H.time (H.activeStage v) < (v : ℝ) → (v : ℝ) < H.horizon →
      qsel < metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (H.stageMetric (H.activeStage v) s)
        (A.point (H.activeStage v) (H.activeStage_mono hav)
          (H.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ^ 2)
    (hscalar : metricScalarAt (H.stageMetric (H.activeStage t) t) y ≤ M)
    (htime : Ctime * M * ((t : ℝ) - a) ≤ 1 / 2) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        2 * M :=
  BackwardPointTrace.scalar_le_two_mul_of_time_local_derivative_control hat A hM
    (fun v hav hvt h1 h2 hR => hbound v hav hvt h1 h2 (hqM.trans_lt hR)) hscalar htime

theorem scalar_le_two_mul_ceiling_trace_scaled
    {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {y : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) y)
    {Ctime : ℝ≥0} {Rs Cg Cball Qb T : ℝ} (hRs : 0 < Rs) (hQb : max (max Cball Cg) 1 ≤ Qb)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      H.time (H.activeStage v) < (v : ℝ) → (v : ℝ) < H.horizon →
      Cg * Rs < metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (H.stageMetric (H.activeStage v) s)
        (A.point (H.activeStage v) (H.activeStage_mono hav)
          (H.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ^ 2)
    (hscalar : metricScalarAt (H.stageMetric (H.activeStage t) t) y ≤ Cball * Rs)
    (hdepth : (t : ℝ) - a ≤ T / Rs) (hstep : 2 * Ctime * Qb * T ≤ 1) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        2 * (Qb * Rs) := by
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  have hCg : Cg ≤ Qb := ((le_max_right _ _).trans (le_max_left _ _)).trans hQb
  have hCb : Cball ≤ Qb := ((le_max_left _ _).trans (le_max_left _ _)).trans hQb
  refine scalar_le_two_mul_ceiling_trace hat A (mul_pos (by linarith) hRs)
    (mul_le_mul_of_nonneg_right hCg hRs.le) hbound
    (hscalar.trans (mul_le_mul_of_nonneg_right hCb hRs.le)) ?_
  have hCQ : 0 ≤ (Ctime : ℝ) * (Qb * Rs) := mul_nonneg Ctime.coe_nonneg (by nlinarith)
  have h1 : (Ctime : ℝ) * (Qb * Rs) * ((t : ℝ) - a) ≤ Ctime * (Qb * Rs) * (T / Rs) :=
    mul_le_mul_of_nonneg_left hdepth hCQ
  have h2 : (Ctime : ℝ) * (Qb * Rs) * (T / Rs) = (2 * Ctime * Qb * T) / 2 := by
    field_simp
  linarith

end BackwardPointTrace

end DifferentialGeometry.RicciFlow.Surgery.Topology
