module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Geometry.Metric.PolarCoordinates
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
abbrev RoundCylinderOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev RoundCylinderOrientation.S2 := Metric.sphere (0 : RoundCylinderOrientation.E3) 1
abbrev RoundCylinderOrientation.IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ RoundCylinderOrientation.E3 = 2 + 1) := ⟨by simp⟩

def positiveCylinderReparametrization : RoundCylinderOrientation.S2 × ℝ → RoundCylinderOrientation.S2 × ℝ := Prod.map id Real.exp

theorem positiveCylinderReparametrization_contMDiff :
    ContMDiff RoundCylinderOrientation.IC RoundCylinderOrientation.IC ∞ positiveCylinderReparametrization :=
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

theorem positiveCylinderReparametrization_mfderiv_bijective (q : RoundCylinderOrientation.S2 × ℝ) :
    Bijective (mfderiv RoundCylinderOrientation.IC RoundCylinderOrientation.IC positiveCylinderReparametrization q) := by
  have hexp : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.exp := Real.contDiff_exp.contMDiff
  change Bijective (mfderiv RoundCylinderOrientation.IC RoundCylinderOrientation.IC (Prod.map (id : RoundCylinderOrientation.S2 → RoundCylinderOrientation.S2) Real.exp) q)
  rw [mfderiv_prodMap mdifferentiableAt_id (hexp.mdifferentiableAt (by simp)), mfderiv_id]
  exact Function.bijective_id.prodMap (exp_mfderiv_bijective q.2)

def exponentialPolarMap (q : RoundCylinderOrientation.S2 × ℝ) : RoundCylinderOrientation.E3 := euclideanPolarMap (positiveCylinderReparametrization q)

theorem exponentialPolarMap_contMDiff : ContMDiff RoundCylinderOrientation.IC (𝓡 3) ∞ exponentialPolarMap :=
  (euclideanPolarMap_smooth (n := 2)).comp positiveCylinderReparametrization_contMDiff

theorem exponentialPolarMap_mfderiv_bijective (q : RoundCylinderOrientation.S2 × ℝ) :
    Bijective (mfderiv RoundCylinderOrientation.IC (𝓡 3) exponentialPolarMap q) := by
  have hP : IsLocalDiffeomorphAt RoundCylinderOrientation.IC (𝓡 3) ∞ euclideanPolarMap
      (positiveCylinderReparametrization q) :=
    PartialDiffeomorph.isLocalDiffeomorphAt RoundCylinderOrientation.IC (𝓡 3) ∞
      (euclideanPolarDiffeomorph (E := RoundCylinderOrientation.E3) (n := 2)) (Real.exp_pos q.2)
  have h := mfderiv_comp q (hP.contMDiffAt.mdifferentiableAt (by simp))
    (positiveCylinderReparametrization_contMDiff.mdifferentiableAt (by simp))
  change Bijective (mfderiv RoundCylinderOrientation.IC (𝓡 3) (euclideanPolarMap ∘ positiveCylinderReparametrization) q)
  rw [h]
  exact (hP.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (positiveCylinderReparametrization_mfderiv_bijective q)

def roundCylinderSmoothOrientation (o : Orientation ℝ RoundCylinderOrientation.E3 (Fin (Module.finrank ℝ RoundCylinderOrientation.E3))) :
    SmoothOrientation RoundCylinderOrientation.IC (RoundCylinderOrientation.S2 × ℝ) :=
  pullbackSmoothOrientation RoundCylinderOrientation.IC (𝓡 3) exponentialPolarMap exponentialPolarMap_contMDiff
    exponentialPolarMap_mfderiv_bijective (euclideanSmoothOrientation RoundCylinderOrientation.E3 o)

theorem roundCylinderSmoothOrientation_pushforward
    (o : Orientation ℝ RoundCylinderOrientation.E3 (Fin (Module.finrank ℝ RoundCylinderOrientation.E3))) (q : RoundCylinderOrientation.S2 × ℝ) :
    tangentOrientationEquiv (differentialEquivOfBijective RoundCylinderOrientation.IC (𝓡 3) exponentialPolarMap
      exponentialPolarMap_mfderiv_bijective q).toLinearEquiv ((roundCylinderSmoothOrientation o).val q) = o :=
  tangentOrientationEquiv_symm
    (differentialEquivOfBijective RoundCylinderOrientation.IC (𝓡 3) exponentialPolarMap
      exponentialPolarMap_mfderiv_bijective q).symm.toLinearEquiv o
end DifferentialGeometry.Topology.Manifold
