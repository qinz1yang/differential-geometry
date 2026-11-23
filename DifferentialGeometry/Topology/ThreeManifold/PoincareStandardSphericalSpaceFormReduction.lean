module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeSumOrientation
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardFactorOrientation
public import DifferentialGeometry.Topology.Manifold.ProductOrientationCongruence
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleFactor

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem poincareStandardOrientationRefinement_of_factorOrientationClosure
    (hstd : factorOrientationClosure.{u}) : poincareStandardOrientationRefinement.{u} :=
  poincareStandardOrientationRefinement_of_connectedSumOpposite_and_factorOrientationClosure
    connectedSumOpposite_holds hstd

theorem poincareStandardSumClosed_of_factorOrientationClosure
    (hstd : factorOrientationClosure.{u}) : poincareStandardSumClosed.{u} :=
  poincareStandardSumClosed_of_orientationRefinement
    (poincareStandardOrientationRefinement_of_factorOrientationClosure hstd)

theorem factorOrientationClosure_of_sphericalSpaceFormOrientationClosure
    (hform : sphericalSpaceFormOrientationClosure) : factorOrientationClosure.{u} :=
  factorOrientationClosure_of_sphereTwoTimesCircle_and_sphericalSpaceForm
    sphereTwoTimesCircleOrientationClosure_holds hform

theorem poincareStandardOrientationRefinement_of_sphericalSpaceFormOrientationClosure
    (hform : sphericalSpaceFormOrientationClosure) : poincareStandardOrientationRefinement.{u} :=
  poincareStandardOrientationRefinement_of_factorOrientationClosure
    (factorOrientationClosure_of_sphericalSpaceFormOrientationClosure hform)

theorem poincareStandardSumClosed_of_sphericalSpaceFormOrientationClosure
    (hform : sphericalSpaceFormOrientationClosure) : poincareStandardSumClosed.{u} :=
  poincareStandardSumClosed_of_factorOrientationClosure
    (factorOrientationClosure_of_sphericalSpaceFormOrientationClosure hform)

end DifferentialGeometry.Topology
