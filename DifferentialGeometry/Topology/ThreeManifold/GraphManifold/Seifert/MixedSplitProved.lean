import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSideDataProved
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSplitMain

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

theorem mixedSplit : MixedSplit.{u} :=
  mixedSplit_of_sideData existsMixedSideData_proved

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization
