import Mathlib.Topology.Homeomorph.Quotient
import DifferentialGeometry.Geometry.Thurston.SphericalProductQuotient
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
import DifferentialGeometry.Geometry.Thurston.SphericalProductCyclicQuotient
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Thurston.SphericalStructureStandard

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.SphericalProduct

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CM" => SpatialNeckCylinderModel

universe u

section Twist

variable (A : E3 ≃ₗᵢ[ℝ] E3) (D : SphereMappingTorusIsotopy)

variable {A D}

variable (A D)

variable {A D}

end Twist

theorem geometrizes_of_sphericalProductStructure_of_universalCover_of_dihedral
    (hU : SphericalProductUniversalCover.{u})
    (hD : DihedralCylinderQuotientIsProjectiveSum.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .sphericalProduct) :
    DifferentialGeometry.Topology.ThreeManifold.Geometrizes P :=
  DifferentialGeometry.Topology.ThreeManifold.geometrizes_of_sphericalProductStructure
    (sphericalProductStandardConnectedSum_of_universalCover_of_dihedral hU hD) P g hg

end DifferentialGeometry.Geometry.SphericalProduct
