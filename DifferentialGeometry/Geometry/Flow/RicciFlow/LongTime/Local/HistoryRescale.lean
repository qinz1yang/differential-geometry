module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRescalingRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale.Defs
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}

theorem toMetricCutCapEvent_rescale (E : RetainedCoreEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).toMetricCutCapEvent = E.toMetricCutCapEvent.rescale r hr :=
  rfl

end RetainedCoreEvent

namespace RetainedCoreHistory

theorem toHistory_rescale (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r) :
    (H.rescale r hr).toHistory = H.toHistory.rescale r hr :=
  rfl

@[simp] theorem rescale_time (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r)
    (j : Fin (H.eventCount + 1)) : (H.rescale r hr).time j = H.time j / r := rfl

@[simp] theorem rescale_horizon (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r) :
    (H.rescale r hr).horizon = H.horizon / r := rfl

theorem nonempty_trace_rescale_iff {H : RetainedCoreHistory.{u}} (r : ℝ) (hr : 0 < r)
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {x : (H.stage last).Carrier} :
    Nonempty (BackwardPointTrace (H.rescale r hr).toHistory first last hle x) ↔
      Nonempty (BackwardPointTrace H.toHistory first last hle x) :=
  ⟨fun ⟨A⟩ => ⟨H.traceOfRescale r hr A⟩, fun ⟨A⟩ => ⟨H.traceToRescale r hr A⟩⟩

theorem rescale_stage_metric (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r)
    (j : Fin (H.eventCount + 1)) (t : ℝ) :
    (H.rescale r hr).toHistory.stageMetric j t =
      scaleMetric r⁻¹ (inv_pos.mpr hr) (H.toHistory.stageMetric j (r * t)) :=
  H.toHistory.rescale_stageMetric r hr j t

theorem rescale_incoming_initial (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (G.rescale r hr).flow.metric ((H.rescale r hr).time
        (Fin.last (H.rescale r hr).eventCount)) =
      (H.rescale r hr).initialMetric (Fin.last (H.rescale r hr).eventCount) := by
  change (G.rescale r hr).flow.metric (H.time (Fin.last H.eventCount) / r) =
    scaleMetric r⁻¹ (inv_pos.mpr hr) (H.initialMetric (Fin.last H.eventCount))
  rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.rescale_metric, mul_div_cancel₀ _ hr.ne', hG]

theorem rescale_hend (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r)
    (hend : H.time (Fin.last H.eventCount) = H.horizon) :
    (H.rescale r hr).time (Fin.last (H.rescale r hr).eventCount) =
      (H.rescale r hr).horizon := by
  change H.time (Fin.last H.eventCount) / r = H.horizon / r
  rw [hend]

theorem rescale_scalar {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (x : P.Carrier) :
    (G.rescale r hr).flow.scalar t x = r * G.flow.scalar (r * t) x := by
  change DifferentialGeometry.Geometry.Curvature.metricScalarAt
      ((G.rescale r hr).flow.metric t) x = _
  rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.rescale_metric,
    DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric, inv_inv]
  rfl

theorem rescale_scalar_mul_time {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (r : ℝ) (hr : 0 < r) (t : ℝ) (x : P.Carrier) :
    (G.rescale r hr).flow.scalar (t / r) x * (t / r) = G.flow.scalar t x * t := by
  rw [rescale_scalar, mul_div_cancel₀ _ hr.ne']
  field_simp

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
