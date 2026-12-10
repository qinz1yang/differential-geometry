module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct
public import DifferentialGeometry.Geometry.Thurston.StandardFactorGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Foundations

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Thurston

universe u

def FlatStructurePrime : Prop :=
  ∀ P : ConnectedClosedOrientedManifold.{u} 3,
    ∀ g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier, g.model = .euclidean → ThreeManifold.IsPrime P

theorem geometrizes_of_euclideanStructure (hF : FlatStructurePrime.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .euclidean) :
    ThreeManifold.Geometrizes P :=
  ⟨ThreeManifold.primeGeometricCertificate P (hF P g hg) g⟩

def ClosedNonnegativeClassification : Prop :=
  ∀ (W : ThreeManifold.CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier),
    W.model.boundary W.Carrier = ∅ → SectionalBoundedBelow g 0 →
      ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
        G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean

theorem exists_geometricStructure_of_nonnegative (hC : ClosedNonnegativeClassification.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3) (g : SmoothRiemannianMetric (𝓡 3) P.Carrier)
    (hsec : SectionalBoundedBelow g 0) :
    ∃ G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier,
      G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean :=
  hC (ThreeManifold.Geometrization.carrier P) g (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.closedCarrier_boundary_eq_empty P) hsec

def ClosedNonnegativeTrichotomy : Prop :=
  ∀ (P : ConnectedClosedOrientedManifold.{u} 3) (g : SmoothRiemannianMetric (𝓡 3) P.Carrier),
    SectionalBoundedBelow g 0 →
      (∃ G : SphericalSpaceFormGroup, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        P.toClosedOrientedManifold G.manifold.toClosedOrientedManifold)) ∨
      (∃ f : P.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle,
        f.preservesOrientation P.orientation sphereTwoTimesCircleOrientation ∨
          f.preservesOrientation P.orientation sphereTwoTimesCircleOrientation.opposite) ∨
      (∃ A B : ConnectedClosedOrientedManifold.{u} 3,
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph A.toClosedOrientedManifold
          SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph B.toClosedOrientedManifold
          SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.toClosedOrientedManifold
          (connectedSum A B).toClosedOrientedManifold)) ∨
      ∃ G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier, G.model = .euclidean

end DifferentialGeometry.Geometry.Thurston
