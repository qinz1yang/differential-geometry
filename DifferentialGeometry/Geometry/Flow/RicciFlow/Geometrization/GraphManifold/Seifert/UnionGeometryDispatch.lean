module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometryDispatch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.Interfaces

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

namespace SeifertData

end SeifertData

namespace SeifertBlock

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData}

end SeifertBlock

namespace BlockedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

end BlockedPresentation

namespace TorusPresentation

variable {W : CompactCarrier.{u}}

end TorusPresentation

namespace ElementaryPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}
  (E : Seifert.ElementaryPresentation (Geometrization.carrier Q))

end ElementaryPresentation

namespace SeifertBlock

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData}

end SeifertBlock
namespace SeifertBlock

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {d : Seifert.Data.SeifertData}

end SeifertBlock

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SeifertBlock.geometricDecomposition_of_closed_kind_one
    {Q : ConnectedClosedOrientedManifold.{u} 3} {d : Seifert.Data.SeifertData}
    (B : Seifert.SeifertBlock (Geometrization.carrier Q) d) (hp : d.ports = 0) (hk : d.k = 1) :
    Nonempty (GeometricDecomposition Q) :=
  geometricDecomposition_of_isStandardFactor (B.isStandardFactor_of_closed_kind_one hp hk)

namespace SeifertBlock

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {d : Seifert.Data.SeifertData}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.SeifertBlock.geometricDecomposition_of_closed_small (B : Seifert.SeifertBlock (Geometrization.carrier Q) d)
    (hp : d.ports = 0) (hc : d.cones.length ≤ 2) (hT : Seifert.TorusMappingClassLinear) :
    Nonempty (GeometricDecomposition Q) :=
  geometricDecomposition_of_isStandardFactor (B.isStandardFactor_of_closed_small hp hc hT)

end SeifertBlock

theorem goodBlockUnionGeometry (hT : Seifert.TorusMappingClassLinear)
    (hA : Seifert.FilledPantsBlockGeometry.{u}) (hC : Seifert.ClosedTriangleBlockGeometry.{u}) :
    Seifert.GoodBlockUnionGeometry.{u} := by
  intro Q hQ
  rcases Seifert.goodBlockUnionGeometry_or_closedSmallBlock_of_torusMappingClassLinear hT hA hC Q hQ with hG | ⟨d, hp, hc, B⟩
  · exact hG
  · exact B.some.geometricDecomposition_of_closed_small hp hc hT

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
