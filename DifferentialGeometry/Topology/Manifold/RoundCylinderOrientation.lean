module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Geometry.Metric.PolarCoordinates
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold

def positiveCylinderReparametrization : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ := Prod.map id Real.exp

theorem positiveCylinderReparametrization_contMDiff :
    ContMDiff DifferentialGeometry.Topology.Manifold.SphereCylinderModel DifferentialGeometry.Topology.Manifold.SphereCylinderModel ∞ positiveCylinderReparametrization :=
  contMDiff_id.prodMap Real.contDiff_exp.contMDiff

private theorem exp_mfderiv_bijective (t : ℝ) :
    Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) Real.exp t) := by
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))
  have h : mfderiv 𝓘(ℝ) 𝓘(ℝ) Real.exp t = (A : ℝ →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv, (Real.hasDerivAt_exp t).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change ℝ at v
    change v * Real.exp t = Real.exp t * v
    exact mul_comm _ _
  rw [h]
  exact A.bijective

theorem positiveCylinderReparametrization_mfderiv_bijective (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) :
    Bijective (mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel DifferentialGeometry.Topology.Manifold.SphereCylinderModel positiveCylinderReparametrization q) := by
  have hexp : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
  change Bijective (mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel DifferentialGeometry.Topology.Manifold.SphereCylinderModel (Prod.map (id : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) Real.exp) q)
  rw [mfderiv_prodMap mdifferentiableAt_id (hexp.mdifferentiableAt (by simp)), mfderiv_id]
  exact Function.bijective_id.prodMap (exp_mfderiv_bijective q.2)

def exponentialPolarMap (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) : (EuclideanSpace ℝ (Fin 3)) := euclideanPolarMap (positiveCylinderReparametrization q)

theorem exponentialPolarMap_contMDiff : ContMDiff DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) ∞ exponentialPolarMap :=
  (euclideanPolarMap_smooth (n := 2)).comp positiveCylinderReparametrization_contMDiff

theorem exponentialPolarMap_mfderiv_bijective (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) :
    Bijective (mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) exponentialPolarMap q) := by
  have hP : IsLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) ∞ euclideanPolarMap
      (positiveCylinderReparametrization q) :=
    PartialDiffeomorph.isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) ∞
      (euclideanPolarDiffeomorph (E := (EuclideanSpace ℝ (Fin 3))) (n := 2)) (Real.exp_pos q.2)
  have h := mfderiv_comp q (hP.contMDiffAt.mdifferentiableAt (by simp))
    (positiveCylinderReparametrization_contMDiff.mdifferentiableAt (by simp))
  change Bijective (mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) (euclideanPolarMap ∘ positiveCylinderReparametrization) q)
  rw [h]
  exact (hP.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (positiveCylinderReparametrization_mfderiv_bijective q)

def roundCylinderSmoothOrientation (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    SmoothOrientation DifferentialGeometry.Topology.Manifold.SphereCylinderModel ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) :=
  pullbackSmoothOrientation DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) exponentialPolarMap exponentialPolarMap_contMDiff
    exponentialPolarMap_mfderiv_bijective (euclideanSmoothOrientation (EuclideanSpace ℝ (Fin 3)) o)

theorem roundCylinderSmoothOrientation_pushforward
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) :
    tangentOrientationEquiv (differentialEquivOfBijective DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) exponentialPolarMap
      exponentialPolarMap_mfderiv_bijective q).toLinearEquiv ((roundCylinderSmoothOrientation o).val q) = o :=
  tangentOrientationEquiv_symm
    (differentialEquivOfBijective DifferentialGeometry.Topology.Manifold.SphereCylinderModel (𝓡 3) exponentialPolarMap
      exponentialPolarMap_mfderiv_bijective q).symm.toLinearEquiv o
end DifferentialGeometry.Topology.Manifold
