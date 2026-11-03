module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBranchElementarization
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SyncedMobiusPiece

@[expose] public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.Wiring

theorem elementarizeOnSubCollar : ElementarizeOnSubCollar.{u} :=
  elementarizeOnSubCollar_of_mobiusPiece exists_syncedMobiusPiece

end DifferentialGeometry.Topology.ThreeManifold.Seifert.Wiring
