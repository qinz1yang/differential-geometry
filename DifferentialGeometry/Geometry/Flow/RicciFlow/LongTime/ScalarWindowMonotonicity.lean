module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Collapse.Parameters
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Collapse
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem window_claim_mono (H : ObservedHistory.{u}) (top a : Icc (0 : ℝ) H.horizon)
    (hat : a ≤ top) {x0 : (H.stageAt top).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
      (H.activeStage_mono hat) x0)
    {r0 C₀ B₀ : ℝ} (hB₀ : 0 ≤ B₀) {s s' : ℝ} (hss : s ≤ s')
    (hs : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top), s < (v : ℝ) →
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (3 * r0 / 8),
        metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤
          C₀ * (r0 ^ 2)⁻¹ + B₀ * ((v : ℝ) - s)⁻¹) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top), s' < (v : ℝ) →
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (3 * r0 / 8),
        metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤
          C₀ * (r0 ^ 2)⁻¹ + B₀ * ((v : ℝ) - s')⁻¹ := by
  intro v hav hvt hv q hq
  have h1 := hs v hav hvt (lt_of_le_of_lt hss hv) q hq
  have h2 : ((v : ℝ) - s)⁻¹ ≤ ((v : ℝ) - s')⁻¹ :=
    inv_anti₀ (sub_pos.mpr hv) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hB₀
  linarith

end DifferentialGeometry.RicciFlow.LongTime
