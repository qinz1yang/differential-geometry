import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HamiltonIveySmallScaleBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardParabolicSeedBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroLowPoint
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlicePinching

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Curvature.DimensionThree
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem traced_family_mono {H : ObservedHistory.{u}}
    {a b top : Icc (0 : ℝ) H.horizon} {hat : a ≤ top}
    {x : (H.stageAt top).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
      (H.activeStage_mono hat) x)
    {ρ τ K ρ' τ' K' : ℝ}
    (hfamily : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
      H.isTracedRegion v (X.point (H.activeStage v) (H.activeStage_mono hav)
        (H.activeStage_mono hvt)) ρ τ K)
    (hab : a ≤ b) (hbt : b ≤ top) (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ)
    (hτ' : 0 < τ') (hτ : τ' ≤ τ) (hK : 0 ≤ K) (hKK' : K ≤ K') :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hbv : b ≤ v) (hvt : v ≤ top),
      H.isTracedRegion v
        ((X.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt)).point
          (H.activeStage v) (H.activeStage_mono hbv) (H.activeStage_mono hvt)) ρ' τ' K' := by
  intro v hbv hvt
  exact (hfamily v (hab.trans hbv) hvt).mono hρ' hρ hτ' hτ hK hKK'

theorem traced_region_center_trace {H : ObservedHistory.{u}}
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {ρ τ K : ℝ}
    (h : H.isTracedRegion t p ρ τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
      (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
        (H.activeStage_mono hat) p),
      (a : ℝ) = t - τ ∧ X.isRmBoundedBy (hat := hat) K := by
  obtain ⟨hρ, _, a, hat, ha, htrace⟩ := h
  obtain ⟨X, hX⟩ := htrace p (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ p hρ)
  exact ⟨a, hat, X, ha, hX⟩

end DifferentialGeometry.RicciFlow.LongTime
