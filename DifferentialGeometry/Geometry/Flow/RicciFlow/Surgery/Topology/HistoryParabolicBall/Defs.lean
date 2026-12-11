module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace BackwardPointTrace

variable {H : EventData.ObservedHistory.{u}}
    {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
    {p : (H.stageAt t).Carrier}

@[expose] def isRmControlled (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
    (H.activeStage_mono hat) p) (r : ℝ) : Prop :=
  (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t),
    r ^ 4 * normSq0S (H.stageMetric (H.activeStage s) s)
      (A.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hst)) 4
      (metricRm04At (H.stageMetric (H.activeStage s) s)
        (A.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hst))) ≤ 1) ∧
  ∀ (i : Fin H.eventCount) (hf : H.activeStage a ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
    let x : (H.event i).incoming.terminalRegularOpen :=
      ⟨A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl),
        (A.crossing i hf hl).mem_terminalRegularRegion (H.event i)⟩
    r ^ 4 * normSq0S (H.event i).terminal.metric x 4
      (metricRm04At (H.event i).terminal.metric x) ≤ 1

end BackwardPointTrace

namespace ObservedHistory

variable (H : EventData.ObservedHistory.{u})

@[expose] def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isParabolicallyRmControlledBall (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
    (a : ℝ) = (t : ℝ) - r ^ 2 ∧
      ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r,
        ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) x,
          A.isRmControlled (hat := hat) r

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
