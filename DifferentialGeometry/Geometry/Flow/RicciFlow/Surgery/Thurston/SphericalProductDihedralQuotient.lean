import DifferentialGeometry.Geometry.Thurston.SphericalProductCyclicQuotient
import DifferentialGeometry.Geometry.Thurston.SphericalProductDihedralQuotient
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Thurston.SphericalStructureStandard

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.SphericalProduct

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CM" => SpatialNeckCylinderModel

universe u

theorem geometrizes_of_sphericalProductStructure_of_universalCover_of_projectiveSum
    (hU : SphericalProductUniversalCover.{u})
    (hP : ProjectiveSumStandardDihedralPresentation.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .sphericalProduct) :
    DifferentialGeometry.Topology.ThreeManifold.Geometrizes P :=
  DifferentialGeometry.Topology.ThreeManifold.geometrizes_of_sphericalProductStructure
    (sphericalProductStandardConnectedSum_of_universalCover_of_projectiveSum hU hP) P g hg

end DifferentialGeometry.Geometry.SphericalProduct
