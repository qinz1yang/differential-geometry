module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

def CrossesAtEveryPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F M : Set E) : Prop :=
  ∀ x ∈ F ∩ M, HasPLCrossingAt F M x

end DifferentialGeometry.Topology.PiecewiseLinear
