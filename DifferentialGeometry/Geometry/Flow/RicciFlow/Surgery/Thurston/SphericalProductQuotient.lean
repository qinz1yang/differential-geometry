import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
import DifferentialGeometry.Geometry.Thurston.SphericalProductDeckGroups
import DifferentialGeometry.Geometry.Thurston.SphericalStructureStandard
import DifferentialGeometry.Geometry.Thurston.SphericalProductQuotient
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Thurston.SphericalStructureStandard

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.SphericalProduct

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

universe u

namespace CylinderQuotientPresentation

variable {G : Subgroup CylinderIsometry} {Z : Type*} [TopologicalSpace Z] [ChartedSpace E3 Z]

end CylinderQuotientPresentation

theorem geometrizes_of_sphericalProductStructure_of_universalCover
    (hU : SphericalProductUniversalCover.{u})
    (hC : CyclicCylinderQuotientIsSphereTwoTimesCircle.{u})
    (hD : DihedralCylinderQuotientIsProjectiveSum.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .sphericalProduct) :
    DifferentialGeometry.Topology.ThreeManifold.Geometrizes P :=
  DifferentialGeometry.Topology.ThreeManifold.geometrizes_of_sphericalProductStructure
    (sphericalProductStandardConnectedSum_of_universalCover hU hC hD) P g hg

end DifferentialGeometry.Geometry.SphericalProduct
