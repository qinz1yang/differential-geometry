import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.StandardCertificates
import DifferentialGeometry.Geometry.Thurston.SphericalStructureStandard
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardCertificates

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem geometrizes_of_sphericalStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .spherical) :
    Geometrizes P :=
  geometrizes_of_isStandardFactor P (DifferentialGeometry.Geometry.isStandardFactor_of_sphericalStructure P g hg)

theorem geometrizes_of_sphericalProductStructure
    (hS : SphericalProductStandardConnectedSum.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .sphericalProduct) :
    Geometrizes P :=
  geometrizes_of_isPoincareStandard P (hS P g hg)

end DifferentialGeometry.Topology.ThreeManifold
