module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBranch
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Expansion
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassApplications

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem seifertRefinement : SeifertRefinement.{u} :=
  seifertRefinement_of_elementarizeClosed_of_split_of_terminal
    (elementarizeClosed_of_elementarizeOnSubCollar Seifert.elementarizeOnSubCollar)
    (moveSplit_of_fibreFillingSphereSurgery (fibreFillingSphereSurgery_of_sideData
      fun _ E _ _ h hlin _ hT _ K a => E.exists_sideData h hlin hT K a))
    moveTerminal'

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
