module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongWindowDeep

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def DeepBackwardNecks (θ : ℝ) : RecordHyp.{u} :=
  fun H _ records => ∀ (i : Fin H.eventCount)
    (α : (H.toHistory.event i).transition.trace.tubes.Index),
    Nonempty (IncomingBackwardNeckDeep H.toHistory i ((records i).neck α)
      ((records i).nominalRadius ⟨α⟩) θ)

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
