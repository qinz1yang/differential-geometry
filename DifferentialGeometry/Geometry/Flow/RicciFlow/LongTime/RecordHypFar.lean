import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowDeep
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapCoordinates

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def RadialWindows (H : RetainedCoreHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) : Prop :=
  ∀ (i : Fin H.eventCount) (b : (H.toHistory.event i).RetainedBoundaryIndex),
    ((records i).static b).witness.HasRadialCoordinates

def RecordHypFar (θ : ℝ) (H : RetainedCoreHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) : Prop :=
  (∀ (i : Fin H.eventCount) (α : (H.toHistory.event i).transition.trace.tubes.Index),
    Nonempty (IncomingBackwardNeckDeep H.toHistory i ((records i).neck α)
      ((records i).nominalRadius ⟨α⟩) θ)) ∧
  RadialWindows H records

theorem RecordHypFar.radial {θ : ℝ} {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (h : RecordHypFar θ H records) : RadialWindows H records :=
  h.2

theorem RecordHypFar.deep {θ : ℝ} {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (h : RecordHypFar θ H records) (i : Fin H.eventCount)
    (α : (H.toHistory.event i).transition.trace.tubes.Index) :
    Nonempty (IncomingBackwardNeckDeep H.toHistory i ((records i).neck α)
      ((records i).nominalRadius ⟨α⟩) θ) :=
  h.1 i α

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
