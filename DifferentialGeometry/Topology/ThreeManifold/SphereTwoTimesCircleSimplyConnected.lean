import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import DifferentialGeometry.Topology.FundamentalGroup.Product
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

universe u

theorem not_simplyConnectedSpace_sphereTwoTimesCircle :
    ¬ SimplyConnectedSpace SphereTwoTimesCircle :=
  not_simplyConnectedSpace_prod_of_not_simplyConnectedSpace
    (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (not_simplyConnectedSpace_of_homeomorph_circle circleSphereOneHomeomorph.symm)

theorem not_simplyConnectedSpace_sphereTwoTimesCircleLift :
    ¬ SimplyConnectedSpace sphereTwoTimesCircleLift.Carrier := by
  intro h
  let H := sphereTwoTimesCircleModelCopy.equiv.toHomeomorph.toHomotopyEquiv
  exact not_simplyConnectedSpace_sphereTwoTimesCircle (H.simplyConnectedSpace_iff.mpr h)

theorem not_simplyConnectedSpace_sphereTwoTimesCircleLift_ulift :
    ¬ SimplyConnectedSpace (sphereTwoTimesCircleLift.ulift.{0, u}).Carrier := by
  intro h
  let H := (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
    sphereTwoTimesCircleLift.toClosedOrientedManifold).toHomeomorph.toHomotopyEquiv
  exact not_simplyConnectedSpace_sphereTwoTimesCircleLift (H.simplyConnectedSpace_iff.mpr h)

end DifferentialGeometry.Topology
