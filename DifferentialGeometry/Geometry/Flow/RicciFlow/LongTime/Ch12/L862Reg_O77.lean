import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventProtectedBalls
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceConcat
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceLocalChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def RegEvent_O77 {P Q : OrientedThreeStage.{u}} {s₀ s₁ : ℝ} (E : MetricCutCapEvent P Q s₀ s₁)
    (p : P.Carrier) (q : Q.Carrier) (r : ℝ) : Prop :=
  ∃ p' : E.incoming.terminalRegularOpen, p'.val = p ∧
    riemannianBallOf E.outputMetric q r ⊆ interior (range E.oldOutput) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      (∀ z ∈ riemannianBallOf E.terminal.metric p' ρ,
        z.val ∈ interior (Subtype.val '' E.old) ∧
          ∃ y ∈ riemannianBallOf E.outputMetric q ρ, E.RegularCrossing z.val y) ∧
      (∀ y ∈ riemannianBallOf E.outputMetric q ρ,
        ∃ z ∈ riemannianBallOf E.terminal.metric p' ρ, E.RegularCrossing z.val y)) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < r → IsCompact (riemannianClosedBallOf E.terminal.metric p' ρ))

def Reg_O77 (N : ObservedHistory.{u}) {a u : Icc (0 : ℝ) N.horizon} (hau : a ≤ u)
    {x : (N.stageAt u).Carrier}
    (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x)
    (r : ℝ) : Prop :=
  (∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
    ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
        (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
      SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) ∧
  (∃ K : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
    ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
        (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
      metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ K) ∧
  ∀ (i : Fin N.eventCount) (hf : N.activeStage a ≤ i.castSucc) (hl : i.succ ≤ N.activeStage u),
    RegEvent_O77 (N.event i)
      (X.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))
      (X.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) r

theorem reg_top_O77 (N : ObservedHistory.{u}) (u : Icc (0 : ℝ) N.horizon)
    (x : (N.stageAt u).Carrier) {r : ℝ}
    (hsec0 : ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage u) u) x r,
      SectionalBoundedBelowAt (N.stageMetric (N.activeStage u) u) q (-(r ^ 2)⁻¹)) :
    Reg_O77 N (le_refl u) (BackwardPointTrace.singleton N (N.activeStage u) x) r := by
  obtain ⟨K, hK⟩ := (isCompact_univ.image
    (metricScalar_smooth (N.stageMetric (N.activeStage u) u)).continuous).bddAbove
  refine ⟨fun v hav hvu q hq => ?_, ⟨K, fun v hav hvu q _ => ?_⟩, fun i hf hl => ?_⟩
  · obtain rfl : v = u := le_antisymm hvu hav
    exact hsec0 q hq
  · obtain rfl : v = u := le_antisymm hvu hav
    exact hK ⟨q, mem_univ _, rfl⟩
  · exact absurd (hl.trans hf) (not_le_of_gt (Fin.castSucc_lt_succ (i := i)))

end DifferentialGeometry.RicciFlow.LongTime
