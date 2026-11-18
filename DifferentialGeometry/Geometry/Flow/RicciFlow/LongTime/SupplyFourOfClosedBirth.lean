module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SuppliesOfAstra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem canonicalConstantsSupply_of_closedBirthConstants
    (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    CanonicalConstantsSupply C.epsilon (max C.C1s C.Cbirth)
      (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) :=
  canonicalConstantsSupply_of_closedBirth (Cgrad := (C.Cgrad : ℝ))
    C.epsilon_pos C.epsilon_small C.C1spatial_ge_one C.C2spatial_ge_one

theorem canonicalConstantsSupply_cone_of_closedBirthConstants
    (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    CanonicalConstantsSupply C.epsilon (max C.C1s C.Cbirth)
      (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) ∧ C.epsilon ≤ coneAccuracy :=
  ⟨canonicalConstantsSupply_of_closedBirthConstants C, C.epsilon_cone⟩

end DifferentialGeometry.RicciFlow.LongTime
