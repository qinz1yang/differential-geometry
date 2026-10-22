import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CollarGermAdapter
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MergedSolidTorus

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem moveAbsorb : MoveAbsorb.{u} :=
  moveAbsorb_of_contractionRecollar contractionRecollar

end DifferentialGeometry.Topology.ThreeManifold.Seifert
