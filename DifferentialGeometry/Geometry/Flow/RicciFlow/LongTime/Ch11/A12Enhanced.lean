import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12EnhancedC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileFullC11F
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6A12V11Fin0FS

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_surgery_with_decaying_accuracy_enhanced (P : OrientedThreeStage.{u}) (g : P.Metric) :
    LongTime.A12EnhancedFullConclusion_C11F P g :=
  ObservedHistory.a12EnhancedFull_v11fin0_FS.{u} P g

end DifferentialGeometry.RicciFlow.LongTime

end
