module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRadialCoordinates
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery (TerminalStaticPresentation TerminalStaticPresentation.ofPresented TerminalStaticPresentation.toPresented TerminalStaticPresentation.castOpen TerminalStaticPresentation.witness)
open DifferentialGeometry.RicciFlow.Surgery (metricCutCapEvent_heq_of_retainedCoreEvent_heq)

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ}
  {b : E.RetainedBoundaryIndex}

end MetricCutCapEvent.PresentedStaticCap

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
  {D ε : ℝ} {m : ℕ}

end GeometricCutoffRecord

theorem radial_of_record_static_heq {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {p p' : CutoffParameters} (R : GeometricCutoffRecord H i p) (R' : GeometricCutoffRecord H i p')
    (hf : p'.fixed = p.fixed) (hD : p'.modelRadius = p.modelRadius)
    (hm : p'.modelOrder = p.modelOrder) (hε : p'.modelAccuracy = p.modelAccuracy)
    (hS : HEq R'.static R.static) (h : ∀ b, (R.static b).witness.HasRadialCoordinates) :
    ∀ b, (R'.static b).witness.HasRadialCoordinates :=
  MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
    rfl rfl rfl rfl HEq.rfl hf hD hm hε R.static R'.static hS h

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe v

end DifferentialGeometry.RicciFlow.Surgery

end
