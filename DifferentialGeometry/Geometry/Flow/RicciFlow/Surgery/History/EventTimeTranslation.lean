module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TerminalTimeTranslation
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem transfer_old_metric {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    (U V : TopologicalSpace.Opens P.Carrier) (hUV : U = V)
    (m : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U) (g : Q.Metric)
    (f : C((X.retainedCoreOpens : Type u), U))
    (o : C((X.retainedCoreOpens : Type u), Q.Carrier))
    (hf : ∀ x, (f x).1 = x.1.1)
    (heq : letI := X.coreOpensCharts X.retainedCoreOpens
      ∀ (x : X.retainedCoreOpens) (v w : TangentSpace (𝓡∂ 3) x),
        m.inner (f x) (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x v)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x w) =
        g.inner (o x) (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel o x v)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel o x w)) :
    ∃ f' : C((X.retainedCoreOpens : Type u), V), (∀ x, (f' x).1 = x.1.1) ∧
      (letI := X.coreOpensCharts X.retainedCoreOpens
      ∀ (x : X.retainedCoreOpens) (v w : TangentSpace (𝓡∂ 3) x),
        (hUV ▸ m).inner (f' x) (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f' x v)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f' x w) =
        g.inner (o x) (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel o x v)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel o x w)) := by
  cases hUV
  exact ⟨f,hf,heq⟩

def translateRetainedCoreEvent {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    RetainedCoreEvent P Q (a+c) (s+c) := by
  let data := transfer_old_metric E.transition E.incoming.terminalRegularOpen
    (E.incoming.timeTranslate c).terminalRegularOpen
    (translated_terminal_open E.incoming c).symm E.terminal.metric E.outputMetric
    E.oldTerminal E.oldOutput E.oldTerminal_eq E.old_metric_eq
  exact {
    discarded := E.discarded
    capped := E.capped
    transition := E.transition
    incoming := E.incoming.timeTranslate c
    terminal := translateTerminalLimitMetric E.terminal c
    outputMetric := E.outputMetric
    oldTerminal := Classical.choose data
    oldTerminal_eq := (Classical.choose_spec data).1
    oldOutput := E.oldOutput
    oldOutput_eq := E.oldOutput_eq
    old_metric_eq := (Classical.choose_spec data).2
    every_child_meets_old := E.every_child_meets_old }

theorem translated_terminal_metric_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    HEq (translateRetainedCoreEvent E c).terminal.metric E.terminal.metric := by
  have hcast : ∀ {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
      (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U), HEq (hUV ▸ g) g := by
    intro U V hUV g
    cases hUV
    exact HEq.rfl
  exact hcast (translated_terminal_open E.incoming c).symm E.terminal.metric

@[simp] theorem translated_event_transition {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translateRetainedCoreEvent E c).transition = E.transition := rfl

@[simp] theorem translated_event_output {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translateRetainedCoreEvent E c).outputMetric = E.outputMetric := rfl

theorem translated_event_initial {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translateRetainedCoreEvent E c).incoming.flow.metric (a+c) =
      E.incoming.flow.metric a :=
  E.incoming.timeTranslate_initial_metric c

theorem translated_event_singular {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translateRetainedCoreEvent E c).incoming.SingularEndpoint ↔ E.incoming.SingularEndpoint :=
  E.incoming.timeTranslate_singularEndpoint_iff c

theorem translated_event_geometry {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ)
    (hb : E.transition.boundaryFrameReversing)
    (hd : E.toMetricCutCapEvent.poincareStandardDiscarded) :
    DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (translateRetainedCoreEvent E c).toMetricCutCapEvent :=
  DifferentialGeometry.RicciFlow.Surgery.metric_event_geometry (translateRetainedCoreEvent E c).toMetricCutCapEvent hb hd

end DifferentialGeometry.RicciFlow.Surgery
