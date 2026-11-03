module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCertificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Rim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort

theorem extport_exists_adaptedEdgeRimData :
    Nonempty (AdaptedEdgeRimWithLocalCorners extportPrepared extportSafe) :=
  exists_adaptedEdgeRimData extportPrepared extportSafe

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort
