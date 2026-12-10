module

public import DifferentialGeometry.Geometry.Thurston.SphericalStructureStandard
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardCertificates

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston

universe u

theorem geometrizes_of_sphericalStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .spherical) :
    ThreeManifold.Geometrizes P :=
  geometrizes_of_isStandardFactor P (DifferentialGeometry.Geometry.isStandardFactor_of_sphericalStructure P g hg)

theorem geometrizes_of_sphericalProductStructure
    (hS : Thurston.SphericalProductStandardConnectedSum.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .sphericalProduct) :
    ThreeManifold.Geometrizes P :=
  geometrizes_of_isPoincareStandard P (hS P g hg)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston
