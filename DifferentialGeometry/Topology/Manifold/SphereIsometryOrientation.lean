module

public import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry

open DifferentialGeometry.Geometry

universe u


private theorem sphereOutwardDeterminant_eq_basisFunDet
    (y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (c : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)) :
    sphereOutwardDeterminant 3 y c =
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).det
        (fun j => Fin.cases (motive := fun _ => (EuclideanSpace ℝ (Fin 4))) (y : (EuclideanSpace ℝ (Fin 4)))
          (fun k => dIncl (n := 3) y (c k)) j) := by
  rw [Module.Basis.det_apply]
  rfl

theorem sphereOutwardDeterminant_sphereDiffeo
    (e : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4))) (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) :
    sphereOutwardDeterminant 3 (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e x)
        (b.map (((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e).mfderivToContinuousLinearEquiv
          (by simp) x).toLinearEquiv)) =
      LinearMap.det (e.toLinearEquiv : (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)))
        * sphereOutwardDeterminant 3 x b := by
  have hv : (fun j => Fin.cases (motive := fun _ => (EuclideanSpace ℝ (Fin 4)))
        ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : (EuclideanSpace ℝ (Fin 4)))
        (fun k => dIncl (n := 3) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e x)
          ((b.map (((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e).mfderivToContinuousLinearEquiv
            (by simp) x).toLinearEquiv)) k)) j) =
      (e.toLinearEquiv : (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 4))) ∘
        (fun j => Fin.cases (motive := fun _ => (EuclideanSpace ℝ (Fin 4))) (x : (EuclideanSpace ℝ (Fin 4)))
          (fun k => dIncl (n := 3) x (b k)) j) := by
    funext j
    induction j using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, Fin.cases_zero, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
      rfl
    | succ k =>
      simp only [Function.comp_apply, Fin.cases_succ, Module.Basis.map_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv]
      exact mfderiv_incl_sphereDiffeo (n := 3) e x (b k)
  rw [sphereOutwardDeterminant_eq_basisFunDet (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e x) _,
    sphereOutwardDeterminant_eq_basisFunDet x b, hv, Module.Basis.det_comp]

namespace Topology.Manifold

theorem sphereDiffeo_preservesOrientation_of_det_eq_one
    (e : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4)))
    (hdet : LinearMap.det (e.toLinearEquiv : (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 4))) = 1) :
    (SphereOrthogonalAction.sphereDiffeo (n := 3) e).preservesOrientation
      (sphereOrientation 3 (by decide)) (sphereOrientation 3 (by decide)) := by
  intro x
  let L : TangentSpace (𝓡 3) x ≃ₗ[ℝ]
      TangentSpace (𝓡 3) (SphereOrthogonalAction.sphereDiffeo (n := 3) e x) :=
    (((SphereOrthogonalAction.sphereDiffeo (n := 3) e).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv)
  let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hkey : b.orientation = (sphereOrientation 3 (by decide)).orientation x ↔
      (b.map L).orientation =
        (sphereOrientation 3 (by decide)).orientation (SphereOrthogonalAction.sphereDiffeo (n := 3) e x) := by
    rw [sphereOrientation_characterization 3 (by decide) x b,
      sphereOrientation_characterization 3 (by decide) _ (b.map L),
      sphereOutwardDeterminant_sphereDiffeo, hdet, one_mul]
  rcases b.orientation_eq_or_eq_neg
    ((sphereOrientation 3 (by decide)).orientation x) with hb | hb
  · have hmap : (b.map L).orientation =
        (sphereOrientation 3 (by decide)).orientation (SphereOrthogonalAction.sphereDiffeo (n := 3) e x) :=
      hkey.mp hb.symm
    change Orientation.map (Fin 3) L ((sphereOrientation 3 (by decide)).orientation x) =
      (sphereOrientation 3 (by decide)).orientation (SphereOrthogonalAction.sphereDiffeo (n := 3) e x)
    rw [hb, ← Module.Basis.orientation_map b L]
    exact hmap
  · have hne : b.orientation ≠ (sphereOrientation 3 (by decide)).orientation x := by
      intro h
      exact Module.Ray.ne_neg_self b.orientation (h.trans hb)
    change Orientation.map (Fin 3) L ((sphereOrientation 3 (by decide)).orientation x) =
      (sphereOrientation 3 (by decide)).orientation (SphereOrthogonalAction.sphereDiffeo (n := 3) e x)
    rw [hb, Orientation.map_neg, ← Module.Basis.orientation_map b L]
    rcases Module.Basis.orientation_eq_or_eq_neg (b.map L)
      ((sphereOrientation 3 (by decide)).orientation (SphereOrthogonalAction.sphereDiffeo (n := 3) e x)) with
      hcon | hcon
    · exact absurd (hkey.mpr hcon.symm) hne
    · exact hcon.symm

end Topology.Manifold
end DifferentialGeometry
