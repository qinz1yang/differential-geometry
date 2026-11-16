module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalCurvatureBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u

variable {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
  {x : (H.stageAt t).Carrier}

theorem isRmBoundedBy_of_scalar_and_hamiltonIvey
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) x)
    {a₀ Q c : ℝ} (ha₀ : 0 ≤ a₀) (hQ : 0 < Q) (hc : 0 ≤ c)
    (hQa : 1 ≤ Q * (a : ℝ))
    (hHI : ∀ (v : Icc (0 : ℝ) H.horizon) (z : (H.stageAt v).Carrier),
      InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage v) v) (a₀ + v) z)
    (hscalar : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.stageMetric (H.activeStage v) v)
        (B.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
          c * Q) :
    B.isRmBoundedBy (hat := hat)
      (2 * Real.sqrt 3 * (c / 2 + max c (2 * Real.exp 4)) * Q) := by
  apply B.isRmBoundedBy_of_active_time
  intro v hav hvt
  have hQv : 1 ≤ Q * (v : ℝ) :=
    hQa.trans (mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ v from hav) hQ.le)
  have hv : 0 < (v : ℝ) := by
    by_contra hn
    have hnprod := mul_nonpos_of_nonneg_of_nonpos hQ.le (le_of_not_gt hn)
    linarith
  have hb := ObservedHistory.sqrt_rmNormSq_le_of_hamiltonIvey_scalar
    (H.stageMetric (H.activeStage v) v)
    (B.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
    ha₀ hv hQ hQv hc (hHI v _) (hscalar v hav hvt)
  exact (Real.sqrt_le_iff.mp hb).2

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

end
