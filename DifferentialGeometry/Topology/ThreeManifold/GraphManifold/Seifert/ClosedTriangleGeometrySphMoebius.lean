module

public import DifferentialGeometry.Geometry.Thurston.SphericalScrew
public import DifferentialGeometry.Geometry.Thurston.Spherical.HopfIsometries

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert





def cNorm (v : ℂ) : ℝ := (Real.sqrt (1 + normSq v))⁻¹

theorem cNorm_pos (v : ℂ) : 0 < cNorm v :=
  inv_pos.2 (Real.sqrt_pos.2 (by have := normSq_nonneg v; linarith))

theorem cNorm_sq (v : ℂ) : cNorm v ^ 2 * (1 + normSq v) = 1 := by
  have h : 0 < 1 + normSq v := by have := normSq_nonneg v; linarith
  rw [cNorm, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem normSq_recentre (v : ℂ) :
    normSq (cNorm v : ℂ) + normSq ((cNorm v : ℂ) * conj v) = 1 := by
  rw [normSq_mul, normSq_conj, normSq_ofReal, ← cNorm_sq v]
  ring

def recentreS3 (v : ℂ) : S3Lift :=
  suLift (cNorm v) ((cNorm v : ℂ) * conj v) (normSq_recentre v) 0

def recentreInvS3 (v : ℂ) : S3Lift :=
  suLift (cNorm v) (-((cNorm v : ℂ) * conj v)) (by rw [normSq_neg]; exact normSq_recentre v) 0

theorem recentreInvS3_mul_recentreS3 (v : ℂ) : recentreInvS3 v * recentreS3 v = 1 := by
  have h := cNorm_sq v
  apply Prod.ext
  · apply Subtype.ext
    change suQuat _ _ * suQuat _ _ = 1
    simp only [normSq_apply] at h
    ext <;> simp only [suQuat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, ofReal_re, ofReal_im, mul_re, mul_im,
      conj_re, conj_im, neg_re, neg_im] <;> first | ring1 | linear_combination h
  · apply Multiplicative.toAdd.injective
    simp [recentreS3, recentreInvS3, suLift]

theorem recentreS3_mul_recentreInvS3 (v : ℂ) : recentreS3 v * recentreInvS3 v = 1 := by
  have h := cNorm_sq v
  apply Prod.ext
  · apply Subtype.ext
    change suQuat _ _ * suQuat _ _ = 1
    simp only [normSq_apply] at h
    ext <;> simp only [suQuat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, ofReal_re, ofReal_im, mul_re, mul_im,
      conj_re, conj_im, neg_re, neg_im] <;> first | ring1 | linear_combination h
  · apply Multiplicative.toAdd.injective
    simp [recentreS3, recentreInvS3, suLift]

def centred (v : ℂ) (x : ModelCoordinates) : ModelCoordinates :=
  SolidTorus.ofPlane ((SolidTorus.planeOf x - v) / (1 + conj v * SolidTorus.planeOf x)) (x 2 + arg (1 + conj v * SolidTorus.planeOf x))

def uncentred (v : ℂ) (y : ModelCoordinates) : ModelCoordinates :=
  SolidTorus.ofPlane ((SolidTorus.planeOf y + v) / (1 - conj v * SolidTorus.planeOf y)) (y 2 + arg (1 - conj v * SolidTorus.planeOf y))

theorem s3Diffeo_recentreInvS3 (v : ℂ) (x : ModelCoordinates)
    (hx : 1 + conj v * SolidTorus.planeOf x ≠ 0) :
    s3Diffeo (recentreInvS3 v) (hopfParam x) = hopfParam (centred v x) := by
  have hc := cNorm_pos v
  have hq : (cNorm v : ℂ) - -((cNorm v : ℂ) * conj v) * SolidTorus.planeOf x =
      (cNorm v : ℂ) * (1 + conj v * SolidTorus.planeOf x) := by ring
  have hq0 : (cNorm v : ℂ) - -((cNorm v : ℂ) * conj v) * SolidTorus.planeOf x ≠ 0 := by
    rw [hq]
    exact mul_ne_zero (ofReal_ne_zero.2 hc.ne') hx
  have hn : conj (-((cNorm v : ℂ) * conj v)) + conj (cNorm v : ℂ) * SolidTorus.planeOf x =
      (cNorm v : ℂ) * (SolidTorus.planeOf x - v) := by
    rw [map_neg, map_mul, conj_conj, conj_ofReal]
    ring
  rw [recentreInvS3, s3Diffeo_suLift_hopfParam _ _ x hq0, hq, arg_real_mul _ hc, hn,
    mul_div_mul_left _ _ (ofReal_ne_zero.2 hc.ne'), add_zero]
  rfl

theorem s3Diffeo_recentreS3 (v : ℂ) (y : ModelCoordinates)
    (hy : 1 - conj v * SolidTorus.planeOf y ≠ 0) :
    s3Diffeo (recentreS3 v) (hopfParam y) = hopfParam (uncentred v y) := by
  have hc := cNorm_pos v
  have hq : (cNorm v : ℂ) - (cNorm v : ℂ) * conj v * SolidTorus.planeOf y =
      (cNorm v : ℂ) * (1 - conj v * SolidTorus.planeOf y) := by ring
  have hq0 : (cNorm v : ℂ) - (cNorm v : ℂ) * conj v * SolidTorus.planeOf y ≠ 0 := by
    rw [hq]
    exact mul_ne_zero (ofReal_ne_zero.2 hc.ne') hy
  have hn : conj ((cNorm v : ℂ) * conj v) + conj (cNorm v : ℂ) * SolidTorus.planeOf y =
      (cNorm v : ℂ) * (SolidTorus.planeOf y + v) := by
    rw [map_mul, conj_conj, conj_ofReal]
    ring
  rw [recentreS3, s3Diffeo_suLift_hopfParam _ _ y hq0, hq, arg_real_mul _ hc, hn,
    mul_div_mul_left _ _ (ofReal_ne_zero.2 hc.ne'), add_zero]
  rfl

theorem planeOf_screwDiffeomorph (θ s : ℝ) (x : ModelCoordinates) :
    SolidTorus.planeOf (screwDiffeomorph θ s x) = exp (θ * I) * SolidTorus.planeOf x := by
  rw [screwDiffeomorph_apply]
  apply Complex.ext
  · simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  · simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring

theorem screwDiffeomorph_two (θ s : ℝ) (x : ModelCoordinates) :
    screwDiffeomorph θ s x 2 = x 2 + s := by
  rw [screwDiffeomorph_apply]
  simp

def screwSph (v : ℂ) (θ s : ℝ) : S3Lift := recentreS3 v * screwLiftS3 0 θ s * recentreInvS3 v

def screwChart (v : ℂ) (θ s : ℝ) (x : ModelCoordinates) : ModelCoordinates :=
  uncentred v (screwDiffeomorph θ s (centred v x))

theorem s3Diffeo_screwSph {v : ℂ} {θ s : ℝ} {x : ModelCoordinates}
    (hx : 1 + conj v * SolidTorus.planeOf x ≠ 0)
    (hy : 1 - conj v * SolidTorus.planeOf (screwDiffeomorph θ s (centred v x)) ≠ 0) :
    s3Diffeo (screwSph v θ s) (hopfParam x) = hopfParam (screwChart v θ s x) := by
  rw [screwSph, s3Diffeo_mul_apply, s3Diffeo_mul_apply, s3Diffeo_recentreInvS3 v x hx]
  change s3Diffeo (recentreS3 v) (screwS3 0 θ s (hopfParam (centred v x))) = _
  rw [← hopfParam_screwDiffeomorph, s3Diffeo_recentreS3 v _ hy]
  rfl

theorem hopfParam_centred_screwChart {v : ℂ} {θ s : ℝ} {x : ModelCoordinates}
    (hx : 1 + conj v * SolidTorus.planeOf x ≠ 0)
    (hy : 1 - conj v * SolidTorus.planeOf (screwDiffeomorph θ s (centred v x)) ≠ 0)
    (hx' : 1 + conj v * SolidTorus.planeOf (screwChart v θ s x) ≠ 0) :
    hopfParam (centred v (screwChart v θ s x)) =
      hopfParam (screwDiffeomorph θ s (centred v x)) := by
  rw [← s3Diffeo_recentreInvS3 v _ hx', ← s3Diffeo_screwSph hx hy, ← s3Diffeo_mul_apply,
    screwSph, ← mul_assoc, ← mul_assoc, recentreInvS3_mul_recentreS3, one_mul,
    s3Diffeo_mul_apply, s3Diffeo_recentreInvS3 v x hx]
  exact (hopfParam_screwDiffeomorph θ s _).symm

theorem centred_screwChart {v : ℂ} {θ s : ℝ} {x : ModelCoordinates}
    (hx : 1 + conj v * SolidTorus.planeOf x ≠ 0)
    (hy : 1 - conj v * SolidTorus.planeOf (screwDiffeomorph θ s (centred v x)) ≠ 0)
    (hx' : 1 + conj v * SolidTorus.planeOf (screwChart v θ s x) ≠ 0) :
    SolidTorus.planeOf (centred v (screwChart v θ s x)) = exp (θ * I) * SolidTorus.planeOf (centred v x) ∧
      ∃ m : ℤ, centred v (screwChart v θ s x) 2 = centred v x 2 + s + 2 * Real.pi * m := by
  obtain ⟨h0, h1, m, hm⟩ := (hopfParam_eq_hopfParam_iff _ _).1
    (hopfParam_centred_screwChart hx hy hx').symm
  refine ⟨?_, m, ?_⟩
  · rw [← planeOf_screwDiffeomorph θ s]
    apply Complex.ext <;> simp [h0, h1]
  · rw [hm, screwDiffeomorph_two]





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
