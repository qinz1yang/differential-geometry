module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.WorldBridges

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private def sphereTwoPoint : Sphere 2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

theorem nonempty_source_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) : Nonempty P.Carrier :=
  E.transition.source_nonempty

theorem nontrivial_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) :
    Nonempty E.transition.trace.tubes.Index ∨ Nonempty E.discarded.Carrier :=
  E.transition.trace.nontrivial

theorem nonempty_cutCapTopology_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) :
    Nonempty (CutCapTopology P.Carrier Q.Carrier E.discarded.Carrier E.capped.Carrier) :=
  ⟨E.transition.trace⟩

theorem isEmpty_metricCutCapEvent_of_isEmpty_source {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (hP : IsEmpty P.Carrier) : IsEmpty (MetricCutCapEvent P Q a s) :=
  ⟨fun E => hP.false E.transition.source_nonempty.some⟩

private theorem isEmpty_cutCapTopology_pempty : IsEmpty (CutCapTopology PEmpty PEmpty PEmpty PEmpty) :=
  ⟨fun E => by
    rcases E.nontrivial with h | h
    · obtain ⟨a⟩ := h
      exact PEmpty.elim ((E.tubes.tube a) (sphereTwoPoint, ⟨0, by norm_num, by norm_num⟩))
    · exact PEmpty.elim h.some⟩

theorem nonempty_smoothCutCapTransition_of_metricCutCapEvent
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    Nonempty (SmoothCutCapTransition P Q E.discarded E.capped) :=
  ⟨E.transition⟩

theorem nonempty_incomingSlab_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) : Nonempty (P.IncomingSlab a s) :=
  ⟨E.incoming⟩

theorem nonempty_terminalLimitMetric_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}}
    {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    Nonempty E.incoming.TerminalLimitMetric :=
  ⟨E.terminal⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end
