module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.MetricScalar

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace Manifold Topology

local notation "sphereMetric" => DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
open DifferentialGeometry.Geometry.Metric.Product

namespace DifferentialGeometry.Geometry.Metric.Cylinder

open _root_.Bundle _root_.Manifold
open DifferentialGeometry.Geometry
open scoped _root_.Manifold ContDiff _root_.Topology

def cylinderAxialScale (c : ℝ) (hc : c ≠ 0) :
    SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, SpatialNeckCylinderModel⟯
      SpatialNeckCylinder where
  toEquiv :=
    { toFun := fun x => (x.1, c * x.2)
      invFun := fun x => (x.1, c⁻¹ * x.2)
      left_inv := by
        intro x
        apply Prod.ext
        · rfl
        · change c⁻¹ * (c * x.2) = x.2
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      right_inv := by
        intro x
        apply Prod.ext
        · rfl
        · change c * (c⁻¹ * x.2) = x.2
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] }
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)

@[simp] theorem cylinderAxialScale_apply (c : ℝ) (hc : c ≠ 0)
    (x : SpatialNeckCylinder) : cylinderAxialScale c hc x = (x.1, c * x.2) := rfl

theorem cylinderAxialScale_symm (c : ℝ) (hc : c ≠ 0) :
    (cylinderAxialScale c hc).symm = cylinderAxialScale c⁻¹ (inv_ne_zero hc) := by
  apply _root_.Diffeomorph.ext
  intro x
  rfl

theorem cylinderAxialScale_central (c : ℝ) (hc : c ≠ 0)
    (y : SpatialNeckSphere) : cylinderAxialScale c hc (y, 0) = (y, 0) := by
  simp only [cylinderAxialScale_apply, mul_zero]

theorem cylinderAxialScale_mfderiv (c : ℝ) (hc : c ≠ 0)
    (x : SpatialNeckCylinder) (V : TangentSpace SpatialNeckCylinderModel x) :
    mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel
        (cylinderAxialScale c hc) x V = (V.1, c * V.2) := by
  have hd : HasFDerivAt (fun z : ℝ => c * z)
      (c • ContinuousLinearMap.id ℝ ℝ) x.2 :=
    (hasFDerivAt_id x.2).const_smul c
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => c * z) x.2 :=
    hd.differentiableAt.mdifferentiableAt
  have hfun : (cylinderAxialScale c hc : SpatialNeckCylinder → SpatialNeckCylinder) =
      Prod.map (id : SpatialNeckSphere → SpatialNeckSphere) (fun z : ℝ => c * z) := rfl
  rw [hfun, mfderiv_prodMap mdifferentiableAt_id hm, mfderiv_id]
  change (V.1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => c * z) x.2 V.2) = _
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

def doubleSphereCylinderMetric :
    SmoothRiemannianMetric SpatialNeckCylinderModel SpatialNeckCylinder :=
  DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
    (scaleMetric 2 (by norm_num) unitCylinderMetric)
    (cylinderAxialScale (Real.sqrt 2) (by positivity)).symm

theorem cylinderAxialScale_pullback_doubleSphereCylinderMetric :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric doubleSphereCylinderMetric
        (cylinderAxialScale (Real.sqrt 2) (by positivity)) =
      scaleMetric 2 (by norm_num) unitCylinderMetric := by
  rw [doubleSphereCylinderMetric, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_trans,
    _root_.Diffeomorph.self_trans_symm, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl]

end DifferentialGeometry.Geometry.Metric.Cylinder

namespace DifferentialGeometry.Geometry.Metric.Cylinder


open scoped _root_.Manifold ContDiff

theorem doubleSphereCylinderMetric_inner (y : SpatialNeckSphere) (s : ℝ)
    (v w : TangentSpace (𝓡 2) y) (a b : ℝ) :
    doubleSphereCylinderMetric.inner (y, s) (v, a) (w, b) =
      2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w + a * b := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsquare : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hcoefficient : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    calc
      (Real.sqrt 2) ^ 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) =
          (Real.sqrt 2 * (Real.sqrt 2)⁻¹) *
            (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hs]; norm_num
      _ = (Real.sqrt 2) ^ 2 * (1 / 2 : ℝ) := by rw [hsquare]; norm_num
  have hpull := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner
    (scaleMetric 2 (by norm_num) unitCylinderMetric)
    (cylinderAxialScale (Real.sqrt 2) (by positivity)).symm (y, s) (v, a) (w, b)
  have hdiff (V : TangentSpace SpatialNeckCylinderModel (y, s)) :
      mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel
        (cylinderAxialScale (Real.sqrt 2) hs).symm (y, s) V =
      (V.1, (Real.sqrt 2)⁻¹ * V.2) := by
    have heq := congrArg
      (fun Φ : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, SpatialNeckCylinderModel⟯
          SpatialNeckCylinder =>
        (mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel Φ (y, s) V :
          EuclideanSpace ℝ (Fin 2) × ℝ))
      (cylinderAxialScale_symm (Real.sqrt 2) hs)
    exact heq.trans (cylinderAxialScale_mfderiv (Real.sqrt 2)⁻¹ (inv_ne_zero hs) (y, s) V)
  have hinner := congrArg₂
    (fun V Z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      unitCylinderMetric.inner (y, (Real.sqrt 2)⁻¹ * s) V Z)
    (hdiff (v, a)) (hdiff (w, b))
  have hformula := hinner.trans
    (unitCylinderMetric_inner y ((Real.sqrt 2)⁻¹ * s) v w
      ((Real.sqrt 2)⁻¹ * a) ((Real.sqrt 2)⁻¹ * b))
  apply hpull.trans
  simp only [scaleMetric_inner]
  apply (congrArg (fun z : ℝ => 2 * z) hformula).trans
  calc
    2 * ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w +
        ((Real.sqrt 2)⁻¹ * a) * ((Real.sqrt 2)⁻¹ * b)) =
      2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w +
        2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (a * b) := by ring
    _ = _ := by rw [hcoefficient]; ring

end DifferentialGeometry.Geometry.Metric.Cylinder

namespace DifferentialGeometry.Geometry.Metric.Cylinder

theorem cylinderAxialScale_normalized_doubleSphereCylinderMetric :
    scaleMetric (1 / 2) (by norm_num)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric doubleSphereCylinderMetric
          (cylinderAxialScale (Real.sqrt 2) (by positivity))) = unitCylinderMetric := by
  rw [cylinderAxialScale_pullback_doubleSphereCylinderMetric, scaleMetric_scaleMetric]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner]
  norm_num

end DifferentialGeometry.Geometry.Metric.Cylinder

namespace DifferentialGeometry.Geometry.Metric.Cylinder

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Product
open scoped _root_.Manifold ContDiff

theorem metricScalarAt_roundCylinder_of_inner_eq
    (gP : SmoothRiemannianMetric SpatialNeckCylinderModel SpatialNeckCylinder) (c : ℝ) (hc : 0 < c)
    (hproduct : ∀ (x : SpatialNeckSphere) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      gP.inner (x, s) (v, a) (w, b) = c * (sphereMetric).inner x v w + a * b)
    (p : SpatialNeckCylinder) : metricScalarAt (I := SpatialNeckCylinderModel) gP p = 2 / c := by
  have hscaled : ∀ (x : SpatialNeckSphere) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      gP.inner (x, s) (v, a) (w, b) =
        (scaleMetric c hc sphereMetric).inner x v w + a * b := by
    intro x s v w a b
    rw [scaleMetric_inner]
    exact hproduct x s v w a b
  rw [DifferentialGeometry.Geometry.Metric.metricScalarAt_product_real_of_inner_eq
    (scaleMetric c hc sphereMetric) gP hscaled p.1 p.2,
    DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric,
    DifferentialGeometry.Geometry.roundSphereTwo_metricScalarAt]
  ring

theorem doubleSphereCylinderMetric_scalar (p : SpatialNeckCylinder) :
    metricScalarAt (I := SpatialNeckCylinderModel) Metric.Cylinder.doubleSphereCylinderMetric p = 1 := by
  have h := metricScalarAt_roundCylinder_of_inner_eq Metric.Cylinder.doubleSphereCylinderMetric 2
    (by norm_num) DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_inner p
  norm_num at h ⊢
  exact h

end DifferentialGeometry.Geometry.Metric.Cylinder

end
