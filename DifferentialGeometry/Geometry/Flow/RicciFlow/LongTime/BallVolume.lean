module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedNormalization

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem le_ballVolume_castRescale_iff {H : RetainedCoreHistory.{u}}
    {c : ℝ} (hc : 0 < c) {v : Icc (0 : ℝ) H.toHistory.horizon}
    {p : (H.toHistory.stageAt v).Carrier} {κ r : ℝ} :
    ENNReal.ofReal (κ * (r / Real.sqrt c) ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((H.rescale c hc).toHistory.stageMetric
          ((H.rescale c hc).toHistory.activeStage (H.rescaleTime hc v))
          (H.rescaleTime hc v)) (H.castRescale hc v p) (r / Real.sqrt c) ↔
      ENNReal.ofReal (κ * r ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (H.toHistory.stageMetric (H.toHistory.activeStage v) v) p r := by
  have hmetric := (H.rescale_stage_metric c hc
    ((H.rescale c hc).toHistory.activeStage (H.rescaleTime hc v))
    (H.rescaleTime hc v)).trans
    (congrArg (fun t => scaleMetric c⁻¹ (inv_pos.mpr hc)
      (H.toHistory.stageMetric
        ((H.rescale c hc).toHistory.activeStage (H.rescaleTime hc v)) t))
      (H.mul_rescaleTime hc v))
  rw [hmetric]
  have hradius : r / Real.sqrt c = Real.sqrt c⁻¹ * r := by
    rw [Real.sqrt_inv, div_eq_mul_inv, mul_comm]
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [hradius]
  refine (DifferentialGeometry.Geometry.Metric.Scaling.le_ballVolume_scaleMetric_iff hdim c⁻¹ (inv_pos.mpr hc)
    (g := H.toHistory.stageMetric
      ((H.rescale c hc).toHistory.activeStage (H.rescaleTime hc v)) v)
    (p := H.castRescale hc v p) (w := κ) (t := r)).trans ?_
  exact LongTime.carrier_transfer (S := H.stage)
    (Pr := fun j z => ENNReal.ofReal (κ * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.toHistory.stageMetric j v) z r)
    (H.activeStage_rescaleTime hc v) (H.heq_castRescale hc v p)

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
