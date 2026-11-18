module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRescalingRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreEvent

variable {P Q : OrientedThreeStage.{u}} {a b : ℝ}

def rescale (E : RetainedCoreEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    RetainedCoreEvent P Q (a / r) (b / r) where
  discarded := E.discarded
  capped := E.capped
  transition := E.transition
  incoming := E.incoming.rescale r hr
  terminal := E.terminal.rescale r hr
  outputMetric := scaleMetric r⁻¹ (inv_pos.mpr hr) E.outputMetric
  oldTerminal := (E.incoming.rescale_terminalRegularOpen r hr).symm ▸ E.oldTerminal
  oldTerminal_eq := by
    intro x
    exact (DifferentialGeometry.Manifold.cast_continuousMap_apply_val _ E.oldTerminal x).trans (E.oldTerminal_eq x)
  oldOutput := E.oldOutput
  oldOutput_eq := E.oldOutput_eq
  old_metric_eq := by
    let _ := E.transition.coreOpensCharts E.transition.retainedCoreOpens
    intro x v w
    let q (U : TopologicalSpace.Opens P.Carrier) (gbar : SmoothRiemannianMetric ThreeModel U) :=
      ∀ K : Set U, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ d ∈ Ico (a / r) (b / r), ∀ t ∈ Ioo d (b / r), ∀ y ∈ K,
          DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm j
            (((E.incoming.rescale r hr).flow.base.metric t).restrictOpen U) gbar gbar y < ε
    let old : {gbar : SmoothRiemannianMetric ThreeModel E.incoming.terminalRegularOpen //
        q E.incoming.terminalRegularOpen gbar} :=
      ⟨scaleMetric r⁻¹ (inv_pos.mpr hr) E.terminal.metric, E.terminal.rescale_converges r hr⟩
    have ht := MetricCutCapEvent.cast_metric_inner (E.incoming.rescale_terminalRegularOpen r hr).symm
      q old E.oldTerminal x v w
    apply ht.trans
    simpa only [old, scaleMetric_inner] using
      congrArg (fun z : ℝ => r⁻¹ * z) (E.old_metric_eq x v w)
  every_child_meets_old := E.every_child_meets_old

theorem toMetricCutCapEvent_rescale (E : RetainedCoreEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).toMetricCutCapEvent = E.toMetricCutCapEvent.rescale r hr :=
  rfl

end RetainedCoreEvent

namespace RetainedCoreHistory

def rescale (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r) : RetainedCoreHistory.{u} where
  horizon := H.horizon / r
  horizon_nonneg := div_nonneg H.horizon_nonneg hr.le
  eventCount := H.eventCount
  time := fun j => H.time j / r
  time_strictMono := fun _ _ hij => div_lt_div_of_pos_right (H.time_strictMono hij) hr
  time_zero := by rw [H.time_zero, zero_div]
  time_le_horizon := (div_le_div_iff_of_pos_right hr).mpr H.time_le_horizon
  stage := H.stage
  initialMetric := fun j => scaleMetric r⁻¹ (inv_pos.mpr hr) (H.initialMetric j)
  coreEvent := fun i => (H.coreEvent i).rescale r hr
  event_initial := (H.toHistory.rescale r hr).event_initial
  event_output := (H.toHistory.rescale r hr).event_output
  finalSlab := fun h =>
    (H.finalSlab ((div_lt_div_iff_of_pos_right hr).mp h)).rescale r hr
  horizon_slab_initial_metric := (H.toHistory.rescale r hr).final_initial

theorem toHistory_rescale (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r) :
    (H.rescale r hr).toHistory = H.toHistory.rescale r hr :=
  rfl

@[simp] theorem rescale_time (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r)
    (j : Fin (H.eventCount + 1)) : (H.rescale r hr).time j = H.time j / r := rfl

@[simp] theorem rescale_horizon (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r) :
    (H.rescale r hr).horizon = H.horizon / r := rfl

def traceOfRescale (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r)
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {x : (H.stage last).Carrier}
    (A : BackwardPointTrace (H.rescale r hr).toHistory first last hle x) :
    BackwardPointTrace H.toHistory first last hle x :=
  ⟨A.point, A.endpoint_eq, A.crossing⟩

def traceToRescale (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r)
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {x : (H.stage last).Carrier}
    (A : BackwardPointTrace H.toHistory first last hle x) :
    BackwardPointTrace (H.rescale r hr).toHistory first last hle x :=
  ⟨A.point, A.endpoint_eq, A.crossing⟩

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
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (G.rescale r hr).flow.base.metric ((H.rescale r hr).time
        (Fin.last (H.rescale r hr).eventCount)) =
      (H.rescale r hr).initialMetric (Fin.last (H.rescale r hr).eventCount) := by
  change (G.rescale r hr).flow.base.metric (H.time (Fin.last H.eventCount) / r) =
    scaleMetric r⁻¹ (inv_pos.mpr hr) (H.initialMetric (Fin.last H.eventCount))
  rw [OrientedThreeStage.IncomingSlab.rescale_metric, mul_div_cancel₀ _ hr.ne', hG]

theorem rescale_hend (H : RetainedCoreHistory.{u}) (r : ℝ) (hr : 0 < r)
    (hend : H.time (Fin.last H.eventCount) = H.horizon) :
    (H.rescale r hr).time (Fin.last (H.rescale r hr).eventCount) =
      (H.rescale r hr).horizon := by
  change H.time (Fin.last H.eventCount) / r = H.horizon / r
  rw [hend]

theorem rescale_scalar {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (x : P.Carrier) :
    (G.rescale r hr).flow.scalar t x = r * G.flow.scalar (r * t) x := by
  change DifferentialGeometry.Geometry.Curvature.metricScalarAt
      ((G.rescale r hr).flow.base.metric t) x = _
  rw [OrientedThreeStage.IncomingSlab.rescale_metric,
    DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric, inv_inv]
  rfl

theorem rescale_scalar_mul_time {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (r : ℝ) (hr : 0 < r) (t : ℝ) (x : P.Carrier) :
    (G.rescale r hr).flow.scalar (t / r) x * (t / r) = G.flow.scalar t x * t := by
  rw [rescale_scalar, mul_div_cancel₀ _ hr.ne']
  field_simp

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
