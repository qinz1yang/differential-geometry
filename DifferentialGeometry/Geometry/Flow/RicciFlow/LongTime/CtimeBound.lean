import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ctime_le_p6Ctime_of_fine {Γf Γ : ClosedBirthConstants}
    (hfine : FineOf.{u} Γf Γ) : Γf.Ctime ≤ p6Ctime.{u} Γ :=
  le_max_of_le_left hfine.2.2.2

end DifferentialGeometry.RicciFlow.LongTime
