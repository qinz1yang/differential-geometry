import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SuppliesOfAstraC11A
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePortC11P

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem canonicalConstantsSupply_of_closedBirthConstants_C11A
    (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    CanonicalConstantsSupply_C11S C.epsilon (max C.C1s C.Cbirth)
      (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) :=
  supply4_of_astra_C11A (C.Cgrad : ℝ) C.epsilon_pos C.epsilon_small C.C1s_ge_one C.C2s_ge_one

theorem canonicalConstantsSupply_cone_of_closedBirthConstants_C11A
    (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    CanonicalConstantsSupply_C11S C.epsilon (max C.C1s C.Cbirth)
      (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) ∧ C.epsilon ≤ coneAccuracy :=
  ⟨canonicalConstantsSupply_of_closedBirthConstants_C11A C, C.epsilon_cone⟩

end DifferentialGeometry.RicciFlow.LongTime
