module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import Mathlib.Data.Int.Basic

@[expose] public section

section SphereTwoTimesCircleSimplyConnected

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

end

end SphereTwoTimesCircleSimplyConnected

section TorusFacts

namespace DifferentialGeometry.Topology

theorem nonempty_torus : Nonempty Torus := ⟨(1, 1)⟩

theorem infinite_fundamentalGroup_torus : Infinite (FundamentalGroup Torus (1, 1)) := by
  have : Infinite (Multiplicative ℤ × Multiplicative ℤ) :=
    Infinite.of_injective (fun n : ℤ => (Multiplicative.ofAdd n, (1 : Multiplicative ℤ)))
      fun a b h => Multiplicative.ofAdd.injective (congrArg Prod.fst h)
  exact Infinite.of_injective _ torusFundamentalGroup.symm.injective

end DifferentialGeometry.Topology

end TorusFacts
