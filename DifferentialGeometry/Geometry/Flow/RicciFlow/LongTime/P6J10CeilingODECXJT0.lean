import DifferentialGeometry.Analysis.Calculus.Derivative.ClippedReciprocal
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Geometry.Curvature.EmbeddingIsometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.PolynomialField
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurveShortTime
import DifferentialGeometry.Analysis.Calculus.CalculusBackground
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TimePolynomialField
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FixedRegionMargin
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarControl.TimeLocal
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Order.Interval.Set.IsoIoo
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCoreCapCoverFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PuncturedCoreComponent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBackwardScalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreExtinctionTimeBound
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialCompleteness
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivative
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.FirstVariation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConductivityStream
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.RegularizedMetric
import DifferentialGeometry.Geometry.Neck.Naturality
import DifferentialGeometry.Geometry.Neck.Recentering
import DifferentialGeometry.Tensor.RSTensor.Coordinates.Derivative
import DifferentialGeometry.Topology.Covering.SmoothLift
import DifferentialGeometry.Topology.Homology.RayComplementCoverEvaluation
import DifferentialGeometry.Topology.LoopSpace.FamilySphere
import DifferentialGeometry.Topology.LoopSpace.RegularBounds
import DifferentialGeometry.Topology.LoopSpace.RegularTopology
import DifferentialGeometry.Topology.Manifold.RelativeCollar
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingInterior
import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation
import DifferentialGeometry.Topology.VectorField.DiffeomorphLinearization
import DifferentialGeometry.Topology.VectorField.Linearization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCorePuncturedFrontier

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem le_div_one_sub_of_ceilingODE_CXJT0 {f f' : ℝ → ℝ} {a t₀ qsel B : ℝ} {C : ℝ≥0}
    (hB : 0 < B) (hqB : qsel ≤ B) (hc : ContinuousOn f (Icc a t₀))
    (hd : ∀ s ∈ Ioo a t₀, qsel < f s → HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Ioo a t₀, qsel < f s → |f' s| ≤ C * f s ^ 2) (hat : a ≤ t₀)
    (hend : f t₀ ≤ B) :
    ∀ s ∈ Icc a t₀, C * B * (t₀ - s) < 1 → f s ≤ B / (1 - C * B * (t₀ - s)) := by
  intro s hs hlt
  have hlip := DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
    (r' := f') hB hc (fun t ht h => hd t ht (hqB.trans_lt h))
    (fun t ht h => hb t ht (hqB.trans_lt h))
  have hdist := hlip.dist_le_mul s hs t₀ ⟨hat, le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm s t₀, abs_of_nonneg (sub_nonneg.mpr hs.2),
    max_eq_left hend] at hdist
  have hlow := (abs_le.mp hdist).1
  have hpos : 0 < 1 - C * B * (t₀ - s) := by linarith
  have hmpos : 0 < max B (f s) := hB.trans_le (le_max_left _ _)
  have hinv : (1 - C * B * (t₀ - s)) / B ≤ (max B (f s))⁻¹ := by
    have he : (1 - C * B * (t₀ - s)) / B = B⁻¹ - C * (t₀ - s) := by
      field_simp
    rw [he]
    linarith
  have hle : max B (f s) ≤ B / (1 - C * B * (t₀ - s)) := by
    rw [le_div_iff₀ hpos]
    have h1 := mul_le_mul_of_nonneg_left hinv hmpos.le
    rw [mul_inv_cancel₀ hmpos.ne'] at h1
    rw [mul_div_assoc', div_le_iff₀ hB, one_mul] at h1
    linarith
  exact (le_max_right _ _).trans hle

theorem le_two_mul_of_ceilingODE_CXJT0 {f f' : ℝ → ℝ} {a t₀ qsel B : ℝ} {C : ℝ≥0}
    (hB : 0 < B) (hqB : qsel ≤ B) (hc : ContinuousOn f (Icc a t₀))
    (hd : ∀ s ∈ Ioo a t₀, qsel < f s → HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Ioo a t₀, qsel < f s → |f' s| ≤ C * f s ^ 2) (hat : a ≤ t₀)
    (hend : f t₀ ≤ B) (htime : C * B * (t₀ - a) ≤ 1 / 2) :
    ∀ s ∈ Icc a t₀, f s ≤ 2 * B := by
  intro s hs
  have hCB : 0 ≤ (C : ℝ) * B := mul_nonneg C.coe_nonneg hB.le
  have hx : C * B * (t₀ - s) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hCB).trans htime
  have h := le_div_one_sub_of_ceilingODE_CXJT0 hB hqB hc hd hb hat hend s hs (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem le_two_mul_of_ceilingODE_scaled_CXJT0 {f f' : ℝ → ℝ} {a t₀ Rs Cg Cball Qb T : ℝ}
    {C : ℝ≥0} (hRs : 0 < Rs) (hQb : max (max Cball Cg) 1 ≤ Qb) (hc : ContinuousOn f (Icc a t₀))
    (hd : ∀ s ∈ Ioo a t₀, Cg * Rs < f s → HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Ioo a t₀, Cg * Rs < f s → |f' s| ≤ C * f s ^ 2) (hat : a ≤ t₀)
    (hend : f t₀ ≤ Cball * Rs) (hdepth : t₀ - a ≤ T / Rs) (hstep : 2 * C * Qb * T ≤ 1) :
    ∀ s ∈ Icc a t₀, f s ≤ 2 * (Qb * Rs) := by
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  have hCg : Cg ≤ Qb := ((le_max_right _ _).trans (le_max_left _ _)).trans hQb
  have hCb : Cball ≤ Qb := ((le_max_left _ _).trans (le_max_left _ _)).trans hQb
  refine le_two_mul_of_ceilingODE_CXJT0 (mul_pos (by linarith) hRs)
    (mul_le_mul_of_nonneg_right hCg hRs.le) hc hd hb hat
    (hend.trans (mul_le_mul_of_nonneg_right hCb hRs.le)) ?_
  have hCQ : 0 ≤ (C : ℝ) * (Qb * Rs) := mul_nonneg C.coe_nonneg (by nlinarith)
  have h1 : (C : ℝ) * (Qb * Rs) * (t₀ - a) ≤ C * (Qb * Rs) * (T / Rs) :=
    mul_le_mul_of_nonneg_left hdepth hCQ
  have h2 : (C : ℝ) * (Qb * Rs) * (T / Rs) = (2 * C * Qb * T) / 2 := by
    field_simp
  linarith

theorem le_two_mul_of_ceilingODE_scaled_doubled_CXJT0 {f f' : ℝ → ℝ}
    {a t₀ Rs Cg Cball Qb T : ℝ} {C : ℝ≥0} (hRs : 0 < Rs) (hQb : max (max Cball Cg) 1 ≤ Qb)
    (hc : ContinuousOn f (Icc a t₀))
    (hd : ∀ s ∈ Ioo a t₀, Cg * Rs < f s → HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Ioo a t₀, Cg * Rs < f s → |f' s| ≤ (2 * C : ℝ≥0) * f s ^ 2) (hat : a ≤ t₀)
    (hend : f t₀ ≤ Cball * Rs) (hdepth : t₀ - a ≤ T / Rs) (hstep : 4 * C * Qb * T ≤ 1) :
    ∀ s ∈ Icc a t₀, f s ≤ 2 * (Qb * Rs) :=
  le_two_mul_of_ceilingODE_scaled_CXJT0 hRs hQb hc hd hb hat hend hdepth (by
    push_cast
    linarith)

namespace BackwardPointTrace

theorem scalar_le_two_mul_ceiling_trace_CXJT0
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

theorem scalar_le_two_mul_ceiling_trace_scaled_CXJT0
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
  refine scalar_le_two_mul_ceiling_trace_CXJT0 hat A (mul_pos (by linarith) hRs)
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
