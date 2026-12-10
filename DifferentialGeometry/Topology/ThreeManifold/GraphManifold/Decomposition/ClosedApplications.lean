module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCertificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Rim

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem extport_exists_adaptedEdgeRimData :
    Nonempty (AdaptedEdgeRimWithLocalCorners Models.extportPrepared Models.extportSafe) :=
  exists_adaptedEdgeRimData Models.extportPrepared Models.extportSafe

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
