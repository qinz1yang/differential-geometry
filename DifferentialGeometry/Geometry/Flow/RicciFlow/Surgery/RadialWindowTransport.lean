module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRadialCoordinates
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation

public section

open DifferentialGeometry.RicciFlow.Surgery (TerminalStaticPresentation TerminalStaticPresentation.ofPresented TerminalStaticPresentation.toPresented TerminalStaticPresentation.castOpen TerminalStaticPresentation.witness)
open DifferentialGeometry.RicciFlow.Surgery (metricCutCapEvent_heq_of_retainedCoreEvent_heq)

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ}
  {b : E.RetainedBoundaryIndex}

end MetricCutCapEvent.PresentedStaticCap

namespace Topology.GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
  {D ε : ℝ} {m : ℕ}

end Topology.GeometricCutoffRecord

theorem radial_of_record_static_heq {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p p' : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p) (R' : Surgery.Topology.GeometricCutoffRecord H i p')
    (hf : p'.fixed = p.fixed) (hD : p'.modelRadius = p.modelRadius)
    (hm : p'.modelOrder = p.modelOrder) (hε : p'.modelAccuracy = p.modelAccuracy)
    (hS : HEq R'.static R.static) (h : ∀ b, (R.static b).witness.HasRadialCoordinates) :
    ∀ b, (R'.static b).witness.HasRadialCoordinates :=
  EventData.MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
    rfl rfl rfl rfl HEq.rfl hf hD hm hε R.static R'.static hS h

end DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe v

end DifferentialGeometry.RicciFlow.Surgery

end
