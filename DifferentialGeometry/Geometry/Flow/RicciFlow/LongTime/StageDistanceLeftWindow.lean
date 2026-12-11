module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalDistanceUpperLimit
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_stage_left_window
    (H : ObservedHistory.{u}) (v : Icc (0 : ℝ) H.horizon)
    (hage : H.time (H.activeStage v) < (v : ℝ))
    (p q : (H.stageAt v).Carrier) {X : ℝ≥0∞}
    (hX : riemannianEDistOf (H.stageMetric (H.activeStage v) v) p q < X) :
    ∃ d ∈ Ico (H.time (H.activeStage v)) (v : ℝ), ∀ u ∈ Ioo d (v : ℝ),
      riemannianEDistOf (H.stageMetric (H.activeStage v) u) p q < X := by
  let A := H.closedPrefixAt v hage
  let G := A.restrictIncoming le_rfl A.lt le_rfl
  let L := A.endpointTerminalLimitMetric (H.stageAt v)
  have hmem (x : (H.stageAt v).Carrier) : x ∈ G.terminalRegularOpen := by
    change x ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
    rw [A.terminalRegularRegion_eq_univ (H.stageAt v)]
    exact mem_univ x
  let p' : G.terminalRegularOpen := ⟨p, hmem p⟩
  let q' : G.terminalRegularOpen := ⟨q, hmem q⟩
  have hclosedMetric (u : ℝ) :
      A.flow.metric u = H.stageMetric (H.activeStage v) u :=
    H.closedPrefixAt_metric v hage u
  have hmetric (u : ℝ) :
      G.flow.metric u = H.stageMetric (H.activeStage v) u := by
    change A.flow.metric u = _
    exact hclosedMetric u
  have hdist : riemannianEDistOf L.metric p' q' =
      riemannianEDistOf (H.stageMetric (H.activeStage v) v) p q := by
    change riemannianEDistOf (A.endpointTerminalLimitMetric (H.stageAt v)).metric p' q' = _
    rw [A.riemannianEDistOf_endpointTerminalLimitMetric, hclosedMetric]
  have hlimit : riemannianEDistOf L.metric p' q' < X := by rw [hdist]; exact hX
  obtain ⟨η, hη, hmargin⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hlimit
  have hηreal : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨d, hd, hnear⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.eventually_ambient_edist_le
      G L p' q' (ne_top_of_lt hlimit) (η : ℝ) hηreal
  refine ⟨d, hd, ?_⟩
  intro u hu
  have hbound := hnear u hu
  rw [hmetric] at hbound
  exact hbound.trans_lt (by simpa only [ENNReal.ofReal_coe_nnreal] using hmargin)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
