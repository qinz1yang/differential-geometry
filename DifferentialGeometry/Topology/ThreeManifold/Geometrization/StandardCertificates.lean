module

public import DifferentialGeometry.Geometry.Thurston.StandardFactorGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

def primeGeometricCertificate (P : ConnectedClosedOrientedManifold.{u} 3)
    (hp : IsPrime P) (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) :
    GeometrizationCertificate P where
  primeData := {
    factors := [P]
    factors_nonempty := by simp
    prime := by intro Q hQ; simpa only [List.mem_singleton.mp hQ] using hp
    reconstruction := ClosedOrientedManifold.OrientedDiffeomorph.refl _ }
  geometricFactors i := by simpa using NoCuts.geometricDecomposition P G

def elementaryGeometricStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (k : DifferentialGeometry.Geometry.ElementaryModel) (g : SmoothRiemannianMetric (𝓡 3) P.Carrier)
    (hg : DifferentialGeometry.Geometry.ElementaryGeometry g k) : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier := by
  cases k with
  | spherical => exact ⟨.spherical, g, hg.1, hg.2, by intro h; cases h⟩
  | euclidean => exact ⟨.euclidean, g, hg.1, hg.2, by intro h; cases h⟩
  | sphericalProduct => exact ⟨.sphericalProduct, g, hg.1, hg.2, by intro h; cases h⟩

end DifferentialGeometry.Topology.ThreeManifold
