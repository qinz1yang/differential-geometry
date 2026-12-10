module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBranchElementarization
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SyncedMobiusPiece

public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem elementarizeOnSubCollar : ElementarizeOnSubCollar.{u} :=
  elementarizeOnSubCollar_of_mobiusPiece exists_syncedMobiusPiece

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
