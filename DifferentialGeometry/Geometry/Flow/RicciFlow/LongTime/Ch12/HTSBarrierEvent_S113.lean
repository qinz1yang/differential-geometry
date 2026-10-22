import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.BarrierFromWindows_S95
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HAbs_S105

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem barrier_event_S113 {H : ObservedHistory.{u}} {pp : CutoffParameters} {j : Fin H.eventCount}
    (R : GeometricCutoffRecord H j pp) {Dc r K τ c₀ θ age : ℝ} {c : (H.stage j.succ).Carrier}
    (hFront : ∀ y ∈ frontier (range (H.event j).oldOutput),
      ∃ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
        (R.static b).window x = y ∧ ‖x.val‖ < Dc + 1)
    (hr : 0 < r) (hτ : 0 < τ) (hc₀ : 0 < c₀) (hτK : 9 * K * τ ≤ c₀ * θ)
    (hD : Dc + 2 ≤ pp.modelRadius) (hacc : pp.modelAccuracy ≤ 3 / 4)
    (hscale : ∀ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      ‖x.val‖ < Dc + 1 → c₀ * (R.static b).neck.scale ≤
        metricScalarAt (H.event j).outputMetric ((R.static b).window x))
    (hshift : ∀ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      ‖x.val‖ < Dc + 1 →
      (R.static b).window x ∈ riemannianBallOf (H.event j).outputMetric c (20 * r) →
      metricScalarAt (H.event j).outputMetric ((R.static b).window x) ≤ 9 * K / r ^ 2 →
      40 * r * Real.sqrt (R.static b).neck.scale ≤ 1)
    (hage : age < τ * r ^ 2)
    (hnoCap : ¬ ∃ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      ‖x.val‖ < Dc + 2 ∧ (R.static b).window x = c ∧ age ≤ θ * ((R.static b).neck.scale)⁻¹)
    {U : Set (H.stage j.succ).Carrier}
    (hUb : U ⊆ riemannianBallOf (H.event j).outputMetric c (20 * r)) (hU : IsPreconnected U)
    (hs : ∀ y ∈ U, metricScalarAt (H.event j).outputMetric y ≤ 9 * K / r ^ 2)
    {x : (H.event j).incoming.terminalRegularOpen} {y : (H.stage j.succ).Carrier}
    (hy : y ∈ U) (hcross : (H.event j).RegularCrossing x.val y) :
    U ⊆ interior (range (H.event j).oldOutput) := by
  refine barrier_of_frontier_windows_S95 R hFront hU ?_ hy hcross
  intro b w hw hmem
  obtain ⟨w', hw', he, hag⟩ := cap_of_lowscalar_S105 (R.static b) hacc hr hτ hc₀ hD (hscale b)
    (hshift b w hw (hUb hmem) (hs _ hmem)) hage hτK hUb hs hw hmem
  exact hnoCap ⟨b, w', hw', he, hag⟩

end DifferentialGeometry.RicciFlow.LongTime
