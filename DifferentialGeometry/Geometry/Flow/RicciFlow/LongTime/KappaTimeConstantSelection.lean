module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false

open DifferentialGeometry.RicciFlow
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.Surgery

theorem fine_Ctime_le_p6Ctime {Γf Γ : ClosedBirthConstants} (h : FineOf.{u} Γf Γ) :
    Γf.Ctime ≤ p6Ctime.{u} Γ :=
  le_max_of_le_left h.2.2.2

end DifferentialGeometry.RicciFlow.LongTime
