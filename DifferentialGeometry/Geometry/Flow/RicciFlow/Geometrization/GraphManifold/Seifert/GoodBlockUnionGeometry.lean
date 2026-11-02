import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalence
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveAbsorbProof
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveMergeProof
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometryDispatch
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.UnionGeometryDispatch

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ElementaryPresentation

variable {W : CompactCarrier.{u}}

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

end ElementaryPresentation

namespace SeifertBlock

variable {W : CompactCarrier.{u}} {d : SeifertData}

end SeifertBlock

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

end BlockedPresentation

theorem goodBlockUnionGeometry_of_filledPantsBlock_and_closedTriangleBlock (hA : FilledPantsBlockGeometry.{u})
    (hC : ClosedTriangleBlockGeometry.{u}) : GoodBlockUnionGeometry.{u} :=
  goodBlockUnionGeometry torusMappingClassLinear_holds hA hC

end DifferentialGeometry.Topology.ThreeManifold.Seifert
