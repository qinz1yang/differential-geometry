module

public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Thurston.QuaternionProjectiveHopf
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionProjective
open scoped Manifold ContDiff
open scoped EuclideanSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace DifferentialGeometry.Geometry.QuaternionAmbientHopf

def quaternionHopfBase (z : Quaternion ℝ) : E3 :=
  !₂[(z * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
      star z).imI,
    -(z * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
      star z).imJ,
    (z * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
      star z).imK]

theorem ambientHopf_s3Quat (z : Quaternion ℝ) :
    DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf (s3Quat.symm z) =
      quaternionHopfBase z := by
  change DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
      (!₂[z.re, -z.imK, z.imJ, -z.imI]) = quaternionHopfBase z
  ext i
  fin_cases i <;>
    simp [DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf,
      quaternionHopfBase,
      DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis] <;> ring

theorem quaternionHopfBase_right_normalizer (z r : Quaternion ℝ)
    (h : r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis ∨
      r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          -DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis) :
    quaternionHopfBase (z * r) = quaternionHopfBase z ∨
      quaternionHopfBase (z * r) = -quaternionHopfBase z := by
  have hfactor :
      (z * r) * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
          star (z * r) =
        z * (r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
          star r) * star z := by
    rw [star_mul]
    noncomm_ring
  rcases h with h | h
  · left
    unfold quaternionHopfBase
    rw [hfactor, h]
  · right
    unfold quaternionHopfBase
    rw [hfactor, h]
    ext i
    fin_cases i <;> simp

theorem quaternionEightAmbientHopf_invariant_or_neg (q : QuaternionGroup 2)
    (x : E4) :
    DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
        (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
          ((quaternionEightSpaceFormEquiv q).val x)) =
        DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
          (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient x) ∨
      DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
        (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
          ((quaternionEightSpaceFormEquiv q).val x)) =
        -DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
          (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient x) := by
  let qh : Quaternion ℝ := quaternionEightHom q
  let z : Quaternion ℝ := star (s3Quat x)
  let r : Quaternion ℝ := star qh
  have hγ : (quaternionEightSpaceFormEquiv q).val =
      quaternionLeftHom (quaternionEightHom q) := rfl
  have hconj :
      s3Quat (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
        ((quaternionEightSpaceFormEquiv q).val x)) =
      star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ) := by
    rw [DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient_quaternion,
      hγ, quaternionLeftHom_apply, star_mul]
  have hpoint :
      DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
          ((quaternionEightSpaceFormEquiv q).val x) =
        s3Quat.symm
          (star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact hconj
  have hx : DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient x =
      s3Quat.symm (star (s3Quat x)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient_quaternion x
  have haxis :=
    DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHom_star_normalizes_hopf_axis q
  have hnorm :
      r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis ∨
        r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          -DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis := by
    simpa [r, qh] using haxis
  rw [hpoint, hx, ambientHopf_s3Quat, ambientHopf_s3Quat]
  simpa [z, r, qh] using quaternionHopfBase_right_normalizer z r hnorm

theorem quaternionEightProjectedHopf_invariant (q : QuaternionGroup 2)
    (x : Metric.sphere (0 : E4) 1) :
    projectedHopf
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionEightSpaceFormEquiv q).val x) = projectedHopf x := by
  have hpoly := quaternionEightAmbientHopf_invariant_or_neg q (x : E4)
  change realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
            (quaternionEightSpaceFormEquiv q).val x)))).down =
    realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient x))).down
  apply realProjectivePlaneQuotientMap_eq_iff.mpr
  rcases hpoly with h | h
  · left
    apply Subtype.ext
    rw [hopfMap_lift_ambient, hopfMap_lift_ambient]
    simpa only [DifferentialGeometry.Geometry.sphereDiffeo_coe] using h
  · right
    rw [hopfMap_lift_ambient, hopfMap_lift_ambient]
    simpa only [DifferentialGeometry.Geometry.sphereDiffeo_coe] using h

noncomputable def quaternionEightProjectedHopf :
    quaternionEightSpaceForm.Orbit → RealProjectivePlane :=
  Quotient.lift projectedHopf (by
    intro x y hxy
    have hprojection : quaternionEightSpaceForm.projection x =
        quaternionEightSpaceForm.projection y := Quotient.sound hxy
    obtain ⟨γ, hγ⟩ :=
      (quaternionEightSpaceForm.projection_eq_iff x y).mp hprojection
    obtain ⟨q, hq⟩ := quaternionEightSpaceFormEquiv.surjective γ
    rw [← hγ, ← hq]
    exact (quaternionEightProjectedHopf_invariant q x).symm)

theorem quaternionEightProjectedHopf_projection
    (x : Metric.sphere (0 : E4) 1) :
    quaternionEightProjectedHopf (quaternionEightSpaceForm.projection x) =
      projectedHopf x := rfl

theorem quaternionEightProjectedHopf_smooth :
    ContMDiff (𝓡 3) (𝓡 2) ∞ quaternionEightProjectedHopf := by
  apply IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
    quaternionEightSpaceForm.projection_isLocalDiffeomorph
    quaternionEightSpaceForm.projection_surjective
    ?_
  have hfactor :
      quaternionEightProjectedHopf ∘ quaternionEightSpaceForm.projection =
        projectedHopf := by
    funext x
    exact quaternionEightProjectedHopf_projection x
  rw [hfactor]
  exact projectedHopf_smooth

theorem quaternionEightProjectedHopf_surjective :
    Function.Surjective quaternionEightProjectedHopf := by
  intro y
  obtain ⟨x, hx⟩ := projectedHopf_surjective y
  exact ⟨quaternionEightSpaceForm.projection x,
    (quaternionEightProjectedHopf_projection x).trans hx⟩

end DifferentialGeometry.Geometry.QuaternionAmbientHopf
