import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6Gamma2ContractC11G2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6OuterTwoLevelC11G7B

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ctime_le_p6Ctime_of_fine_V11 {Γf Γ : ClosedBirthConstants}
    (hfine : FineOf_C11G2.{u} Γf Γ) : Γf.Ctime ≤ p6Ctime_C11G7B.{u} Γ :=
  hfine.2.2.2.trans (Ctime_le_p6Ctime_C11G7B.{u} Γ)

end DifferentialGeometry.RicciFlow.LongTime
