import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceFormOrientationClosure

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem SphericalSpaceFormGroup.exists_orientedDiffeomorph_opposite
    (G : SphericalSpaceFormGroup) :
    ∃ G' : SphericalSpaceFormGroup,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        G.manifold.opposite.toClosedOrientedManifold G'.manifold.toClosedOrientedManifold) :=
  sphericalSpaceFormOrientationClosure_holds G

theorem isStandardFactor_opposite (X : ConnectedClosedOrientedManifold.{u} 3)
    (hX : isStandardFactor X) : isStandardFactor X.opposite :=
  factorOrientationClosure_holds X hX

end DifferentialGeometry.Topology
