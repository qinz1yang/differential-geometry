import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeWiringMobiusProducer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SyncedMobiusPiece

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.Wiring

theorem elementarizeOnSubCollar : ElementarizeOnSubCollar.{u} :=
  elementarizeOnSubCollar_of_mobiusPiece exists_syncedMobiusPiece

end DifferentialGeometry.Topology.ThreeManifold.Seifert.Wiring
