module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
public import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import DifferentialGeometry.Topology.Homology.Product

@[expose] public section

noncomputable section

open ContinuousMap Metric

namespace DifferentialGeometry.Topology

theorem not_subsingleton_integralSingularHomology_two_sphereTwoTimesCircle :
    ¬ Subsingleton (integralSingularHomology 2 SphereTwoTimesCircle) := by
  have hsphere : ¬ Subsingleton
      (integralSingularHomology 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    intro hsub
    let e := integralSphereTopHomologyEquiv 1 (EuclideanSpace ℝ (Fin 3)) (by simp)
    let c : integralSingularHomology 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := e.symm 1
    have hc : c ≠ 0 := by
      intro hc0
      have h2 : e c = e 0 := congrArg e hc0
      rw [map_zero] at h2
      simp only [c, LinearEquiv.apply_symm_apply] at h2
      exact one_ne_zero h2
    exact hc (hsub.allEq c 0)
  let pt : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    unitSpherePointOfFinrankPos (E := EuclideanSpace ℝ (Fin 2)) (by simp)
  exact not_subsingleton_integralSingularHomology_prod_of_section (hYne := ⟨pt⟩) hsphere

end DifferentialGeometry.Topology
