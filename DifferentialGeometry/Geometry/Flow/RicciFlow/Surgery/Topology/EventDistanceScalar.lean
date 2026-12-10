module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreMetricEvent
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.HasUniformDistanceScalar
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) (C : ℝ≥0) : Prop :=
  ∀ (p : E.incoming.terminalRegularOpen) (N : ℝ≥0),
    ∃ G : Q.Carrier → ℝ,
      (∀ z : E.old, G (E.oldOutput z) =
        (min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) p)
          (N : ℝ≥0∞)).toReal) ∧
      ∀ y z : Q.Carrier,
        edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z

private theorem distanceScalar_toRetainedCoreEvent
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {C : ℝ≥0}
    (E : EventData.MetricCutCapEvent P Q a s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hscalar : E.HasUniformDistanceScalar C) :
    (E.toRetainedCoreEvent hOld).toMetricCutCapEvent.HasUniformDistanceScalar C := by
  intro p N
  obtain ⟨G, hG, hLip⟩ := hscalar p N
  refine ⟨G, ?_, hLip⟩
  intro z
  exact hG (E.retainedOldDiffeomorph hOld z)

private theorem distanceScalar_of_retainedEvent_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ} {C : ℝ≥0}
    (E : EventData.MetricCutCapEvent P Q a s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (E' : RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s)
    (hE : HEq E' (E.toRetainedCoreEvent hOld))
    (hscalar : E.HasUniformDistanceScalar C) :
    E'.toMetricCutCapEvent.HasUniformDistanceScalar C := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact distanceScalar_toRetainedCoreEvent E hOld hscalar

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.HasUniformDistanceScalar.of_coreEvent_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : RetainedCoreHistory.{u}} {i : Fin H.eventCount}
    {a s : ℝ} {C : ℝ≥0} (E : EventData.MetricCutCapEvent P Q a s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hP : H.stage i.castSucc = P) (hQ : H.stage i.succ = Q)
    (ha : H.time i.castSucc = a) (hs : H.time i.succ = s)
    (hE : HEq (H.coreEvent i) (E.toRetainedCoreEvent hOld))
    (hscalar : E.HasUniformDistanceScalar C) :
    (H.toHistory.event i).HasUniformDistanceScalar C :=
  distanceScalar_of_retainedEvent_heq E hOld (H.coreEvent i) hP hQ ha hs hE hscalar

end DifferentialGeometry.RicciFlow.Surgery.Topology
