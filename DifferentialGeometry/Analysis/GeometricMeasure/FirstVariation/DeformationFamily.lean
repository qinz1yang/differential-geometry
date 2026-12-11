/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.IntegralDerivative
public import DifferentialGeometry.Analysis.InnerProductSpace.NormDetSmooth
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace DifferentialGeometry.Analysis.GeometricMeasure

namespace Varifold
variable {N n : ℕ}
noncomputable section

def spatialDerivative (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ × EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))

def initialVelocity (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ F (0, x) (1, 0)

theorem spatialDerivative_eq_fderiv
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (hF : DifferentiableAt ℝ F (t, x)) :
    spatialDerivative F (t, x) = fderiv ℝ (fun y ↦ F (t, y)) x := by
  have hd := hF.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  exact hd.fderiv.symm

theorem initialVelocity_eq_deriv (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (hF : DifferentiableAt ℝ F (0, x)) :
    initialVelocity F x = deriv (fun t ↦ F (t, x)) 0 := by
  exact (hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))).deriv.symm

theorem hasDerivAt_spatialDerivative
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (hF : ContDiffAt ℝ 2 F (0, x)) :
    HasDerivAt (fun t ↦ spatialDerivative F (t, x))
      (fderiv ℝ (initialVelocity F) x) 0 := by
  let D := fderiv ℝ (fderiv ℝ F) (0, x)
  have hd : HasFDerivAt (fderiv ℝ F) D (0, x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hv : HasFDerivAt (initialVelocity F)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (1, (0 : EuclideanSpace ℝ (Fin N)))).comp
        (D.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))))) x := by
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
      (1, (0 : EuclideanSpace ℝ (Fin N)))).hasFDerivAt.comp x
      (hd.comp x ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)))
  have ht := hd.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
  have hc : HasDerivAt (fun t ↦ spatialDerivative F (t, x))
      ((D (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) 0 := by
    simpa [spatialDerivative] using
      ht.clm_comp (hasDerivAt_const 0 (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))))
  convert hc using 1
  rw [hv.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  exact (hF.isSymmSndFDerivAt (by norm_num)).eq (0, v) (1, 0)

def linearTangentialJacobian (S : Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  (A.toLinearMap.comp S.toSubmodule.subtype).normDet

theorem linearTangentialJacobian_fderiv
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) :
    linearTangentialJacobian S (fderiv ℝ f x) = tangentialJacobian f (x, S) :=
  rfl

theorem contDiffAt_linearTangentialJacobian_id (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) :
    ContDiffAt ℝ 1 (linearTangentialJacobian S)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) := by
  have h : ContDiffAt ℝ 1 (fun A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) =>
      (A.toLinearMap.comp S.toSubmodule.subtype).normDet)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) := by
    refine DifferentialGeometry.Analysis.InnerProductSpace.contDiffAt_normDet_comp_subtype
      S.toSubmodule (A₀ := ContinuousLinearMap.id ℝ _) ?_
    change LinearMap.ker S.toSubmodule.subtype = ⊥
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  exact h

theorem contDiffAt_initialVelocity
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (hF : ContDiffAt ℝ 2 F (0, x)) :
    ContDiffAt ℝ 1 (initialVelocity F) x := by
  exact ((hF.fderiv_right (m := 1) (by norm_num)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

theorem hasDerivAt_linearTangentialJacobian
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (hF : ContDiffAt ℝ 2 F (0, x))
    (hzero : spatialDerivative F (0, x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :
    HasDerivAt (fun t ↦ linearTangentialJacobian S (spatialDerivative F (t, x)))
      (tangentialDivergence (initialVelocity F) x S) 0 := by
  let A := fderiv ℝ (initialVelocity F) x
  let L := fderiv ℝ (linearTangentialJacobian S) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
  have hJ : HasFDerivAt (linearTangentialJacobian S) L
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :=
    ((contDiffAt_linearTangentialJacobian_id S).differentiableAt one_ne_zero).hasFDerivAt
  have haff : HasDerivAt
      (fun t : ℝ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • A) A 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ t • A) A 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const A
    exact h.const_add (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
  have hJacaff : HasDerivAt
      (fun t : ℝ ↦ linearTangentialJacobian S
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • A)) (L A) 0 := by
    exact hJ.comp_hasDerivAt_of_eq (f := fun t : ℝ ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • A) (0 : ℝ) haff
      (by
        ext v
        simp)
  have hX : DifferentiableAt ℝ (initialVelocity F) x :=
    (contDiffAt_initialVelocity F x hF).differentiableAt one_ne_zero
  have heq (t : ℝ) : linearTangentialJacobian S
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + t • A) =
      tangentialJacobian (fun y ↦ y + t • initialVelocity F y) (x, S) := by
    rw [← linearTangentialJacobian_fderiv]
    congr 1
    exact ((hasFDerivAt_id x).add (hX.hasFDerivAt.const_smul t)).fderiv.symm
  have hid : L A = tangentialDivergence (initialVelocity F) x S := by
    have hh := hasDerivAt_tangentialJacobian_id_add_smul (initialVelocity F) x S hX
    exact (hJacaff.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (heq t).symm)).unique hh
  rw [← hid]
  exact hJ.comp_hasDerivAt_of_eq 0 (hasDerivAt_spatialDerivative F x hF) hzero.symm

def deformationJacobian (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ × (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) : ℝ :=
  linearTangentialJacobian p.2.2 (spatialDerivative F (p.1, p.2.1))

theorem contDiffAt_deformationJacobian
    (F : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (hF : ContDiffAt ℝ 2 F (0, x))
    (hzero : spatialDerivative F (0, x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :
    ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
      deformationJacobian F (p.1, (p.2, S))) (0, x) := by
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
      spatialDerivative F (p.1, p.2)) (0, x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const)
  have hJ : ContDiffAt ℝ 1 (fun A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) =>
      linearTangentialJacobian S A) (spatialDerivative F (0, x)) := by
    rw [hzero]
    exact contDiffAt_linearTangentialJacobian_id S
  exact hJ.comp (0, x) hd

end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
