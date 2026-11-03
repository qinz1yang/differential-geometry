module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
public import DifferentialGeometry.Topology.Homology.UniversalCoefficientsOneLinearEquiv
public import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import DifferentialGeometry.Topology.Homology.Product

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap Metric Module Set

universe u

namespace DifferentialGeometry.Topology

private instance sphereOnePathConnectedSpace :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  unitSphere_pathConnected_of_finrank (E := EuclideanSpace ℝ (Fin 2)) (by simp)

theorem not_subsingleton_integralSingularCohomology_one_sphereTwoTimesCircle :
    ¬ Subsingleton (integralSingularCohomology 1 SphereTwoTimesCircle) := by
  have hsphereOne : ¬ Subsingleton
      (integralSingularCohomology 1 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    intro hsub
    let d := integralSphereTopHomologyEquiv 0 (EuclideanSpace ℝ (Fin 2)) (by simp)
    let f : integralSingularHomology 1 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →ₗ[ℤ] ℤ :=
      d.toLinearMap
    have hhom : Subsingleton
        (integralSingularHomology 1 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →ₗ[ℤ] ℤ) :=
      @Function.Injective.subsingleton _ _
        (integralSingularCohomologyOneLinearEquiv
          (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).symm.toLinearMap
        (integralSingularCohomologyOneLinearEquiv
          (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).symm.injective hsub
    have hf : f = 0 := hhom.allEq f 0
    have hone : f (d.symm 1) = 1 := by
      change d (d.symm 1) = 1
      rw [LinearEquiv.apply_symm_apply]
    have hzero : f (d.symm 1) = 0 := by
      rw [hf]
      rfl
    exact one_ne_zero (hone.symm.trans hzero)
  exact not_subsingleton_integralSingularCohomology_prod_of_section
    (X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hXne := ⟨sphereTwoNorth⟩) hsphereOne

end DifferentialGeometry.Topology
