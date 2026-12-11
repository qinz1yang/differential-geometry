module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
public import DifferentialGeometry.Topology.Homology.UniversalCoefficientsOneLinearEquiv
public import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import DifferentialGeometry.Topology.Homology.Product
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section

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
end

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
end

noncomputable section

open Manifold Metric
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology

universe u

theorem exists_orientedDiffeomorph_standardThreeSphere_of_subsingleton_group
    (G : SphericalSpaceFormGroup) (h : Subsingleton G.group) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      G.manifold.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  classical
  have hbij : Function.Bijective G.projection := by
    refine ⟨fun x y hxy => ?_, G.projection_surjective⟩
    obtain ⟨γ, hγ⟩ := (G.projection_eq_iff x y).mp hxy
    have hsmul : (γ : G.group) • x = y := hγ
    have hγ1 : γ = 1 := h.elim γ 1
    rw [hγ1] at hsmul
    simpa using hsmul
  let d : Diffeomorph (𝓡 3) (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) G.Orbit ∞ :=
    G.projection_isLocalDiffeomorph.diffeomorphOfBijective hbij
  have hd : d.preservesOrientation (sphereOrientation 3 (by decide)) G.manifold.orientation :=
    fun x => G.projection_positive x
  refine ⟨?_, ?_⟩
  · exact d.symm.trans standardThreeSphereLiftDiffeomorph.{u}
  · exact Diffeomorph.preservesOrientation_trans (Diffeomorph.preservesOrientation_symm hd)
      standardThreeSphereLiftDiffeomorph_preservesOrientation

end DifferentialGeometry.Topology
end
