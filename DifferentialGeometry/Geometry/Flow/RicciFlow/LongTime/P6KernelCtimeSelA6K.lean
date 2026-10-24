import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

set_option autoImplicit false

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.Surgery

theorem fine_Ctime_le_p6Ctime {Γf Γ : ClosedBirthConstants} (h : FineOf.{u} Γf Γ) :
    Γf.Ctime ≤ p6Ctime.{u} Γ :=
  h.2.2.2.trans (Ctime_le_p6Ctime.{u} Γ)

end DifferentialGeometry.RicciFlow.LongTime
