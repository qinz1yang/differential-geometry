import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationUnconditional

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry
universe u

theorem closed_nonnegative_sectional_classification
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hboundary : W.model.boundary W.Carrier = ∅)
    (hsec : DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g 0) :
    ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
      G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean :=
  DifferentialGeometry.Geometry.closed_nonnegative_sectional_classification_proved W g hboundary hsec

end DifferentialGeometry.Geometry
