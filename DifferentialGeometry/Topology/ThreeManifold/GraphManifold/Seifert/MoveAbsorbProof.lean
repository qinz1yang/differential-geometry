import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MergedSolidTorus
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CollarGermAdapter

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem moveAbsorb : MoveAbsorb.{u} :=
  moveAbsorb_of_contractionRecollar contractionRecollar

end DifferentialGeometry.Topology.ThreeManifold.Seifert
