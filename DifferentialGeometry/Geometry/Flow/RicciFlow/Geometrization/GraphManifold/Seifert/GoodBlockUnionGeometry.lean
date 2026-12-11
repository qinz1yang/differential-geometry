module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.UnionGeometryDispatch

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

namespace ElementaryPresentation

variable {W : CompactCarrier.{u}}

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

end ElementaryPresentation

namespace SeifertBlock

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData}

end SeifertBlock

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

end BlockedPresentation

theorem goodBlockUnionGeometry_of_filledPantsBlock_and_closedTriangleBlock (hA : Seifert.FilledPantsBlockGeometry.{u})
    (hC : Seifert.ClosedTriangleBlockGeometry.{u}) : Seifert.GoodBlockUnionGeometry.{u} :=
  goodBlockUnionGeometry Seifert.torusMappingClassLinear_holds hA hC

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
