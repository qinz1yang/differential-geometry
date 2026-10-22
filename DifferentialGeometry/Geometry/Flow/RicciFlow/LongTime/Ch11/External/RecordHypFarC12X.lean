import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongWindowDeepC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapCoordinates

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def RadialWindows_C12X (H : RetainedCoreHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) : Prop :=
  ∀ (i : Fin H.eventCount) (b : (H.toHistory.event i).RetainedBoundaryIndex),
    ((records i).static b).witness.HasRadialCoordinates

def RecordHypFar_C12X (θ : ℝ) (H : RetainedCoreHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) : Prop :=
  (∀ (i : Fin H.eventCount) (α : (H.toHistory.event i).transition.trace.tubes.Index),
    Nonempty (IncomingBackwardNeckDeep_C12X H.toHistory i ((records i).neck α)
      ((records i).nominalRadius ⟨α⟩) θ)) ∧
  RadialWindows_C12X H records

theorem RecordHypFar_C12X.radial {θ : ℝ} {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (h : RecordHypFar_C12X θ H records) : RadialWindows_C12X H records :=
  h.2

theorem RecordHypFar_C12X.deep {θ : ℝ} {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (h : RecordHypFar_C12X θ H records) (i : Fin H.eventCount)
    (α : (H.toHistory.event i).transition.trace.tubes.Index) :
    Nonempty (IncomingBackwardNeckDeep_C12X H.toHistory i ((records i).neck α)
      ((records i).nominalRadius ⟨α⟩) θ) :=
  h.1 i α

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
