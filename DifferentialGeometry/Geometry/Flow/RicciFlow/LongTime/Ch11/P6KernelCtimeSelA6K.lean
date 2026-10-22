import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6OuterTwoLevelC11G7B

set_option autoImplicit false

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.Surgery

theorem fine_Ctime_le_p6Ctime_A6K {Γf Γ : ClosedBirthConstants} (h : FineOf_C11G2.{u} Γf Γ) :
    Γf.Ctime ≤ p6Ctime_C11G7B.{u} Γ :=
  h.2.2.2.trans (Ctime_le_p6Ctime_C11G7B.{u} Γ)

end DifferentialGeometry.RicciFlow.LongTime
