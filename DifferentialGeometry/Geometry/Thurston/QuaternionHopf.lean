module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Thurston.QuaternionSphereActions
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionProjective
open DifferentialGeometry.Geometry.QuaternionAmbientHopf
open scoped Manifold ContDiff
open scoped EuclideanSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace DifferentialGeometry.Geometry.QuaternionHopfBaseSign

def quaternionHopfAxisStabilizer : Set (QuaternionGroup 2) :=
  {q | star (quaternionEightHom q : Quaternion ℝ) * quaternionEightHopfAxis *
    (quaternionEightHom q : Quaternion ℝ) = quaternionEightHopfAxis}

theorem quaternionEightHom_axisKernel_iff {q : QuaternionGroup 2} :
    q ∈ quaternionHopfAxisStabilizer ↔
      q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2 ∨
        q = QuaternionGroup.xa 1 ∨ q = QuaternionGroup.xa 3 := by
  rcases q with i | i
  · fin_cases i <;>
      norm_num [quaternionHopfAxisStabilizer,
        quaternionEightHom_a_value, quaternionEightHopfAxis,
        QuaternionGroup.one_def, Quaternion.ext_iff] <;> decide
  · fin_cases i <;>
      norm_num [quaternionHopfAxisStabilizer,
        quaternionEightHom_xa_value, quaternionEightHopfAxis,
        QuaternionGroup.one_def, Quaternion.ext_iff] <;> decide

theorem quaternionEightAmbientHopf_axisSign (q : QuaternionGroup 2) (x : E4) :
    (q ∈ quaternionHopfAxisStabilizer ∧
        ambientHopf (conjugateAmbient ((quaternionEightSpaceFormEquiv q).val x)) =
          ambientHopf (conjugateAmbient x)) ∨
      (q ∉ quaternionHopfAxisStabilizer ∧
        ambientHopf (conjugateAmbient ((quaternionEightSpaceFormEquiv q).val x)) =
          -ambientHopf (conjugateAmbient x)) := by
  classical
  by_cases hq : q ∈ quaternionHopfAxisStabilizer
  · refine Or.inl ⟨hq, ?_⟩
    let qh : Quaternion ℝ := quaternionEightHom q
    let z : Quaternion ℝ := star (s3Quat x)
    let r : Quaternion ℝ := star qh
    have hγ : (quaternionEightSpaceFormEquiv q).val =
        quaternionLeftHom (quaternionEightHom q) := rfl
    have hconj :
        s3Quat (conjugateAmbient ((quaternionEightSpaceFormEquiv q).val x)) =
          star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ) := by
      rw [conjugateAmbient_quaternion, hγ, quaternionLeftHom_apply, star_mul]
    have hpoint : conjugateAmbient ((quaternionEightSpaceFormEquiv q).val x) =
        s3Quat.symm (star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ)) := by
      apply s3Quat.injective
      rw [s3Quat.apply_symm_apply]
      exact hconj
    have hx : conjugateAmbient x = s3Quat.symm (star (s3Quat x)) := by
      apply s3Quat.injective
      rw [s3Quat.apply_symm_apply, conjugateAmbient_quaternion]
    have hnorm :
        r * quaternionEightHopfAxis * star r = quaternionEightHopfAxis := by
      simpa [quaternionHopfAxisStabilizer, r, qh] using hq
    have hfactor :
        (z * r) * quaternionEightHopfAxis * star (z * r) =
          z * (r * quaternionEightHopfAxis * star r) * star z := by
      rw [star_mul]
      noncomm_ring
    rw [hpoint, hx, ambientHopf_s3Quat, ambientHopf_s3Quat]
    change quaternionHopfBase (z * r) = quaternionHopfBase z
    unfold quaternionHopfBase
    rw [hfactor, hnorm]
  · refine Or.inr ⟨hq, ?_⟩
    let qh : Quaternion ℝ := quaternionEightHom q
    let z : Quaternion ℝ := star (s3Quat x)
    let r : Quaternion ℝ := star qh
    have hγ : (quaternionEightSpaceFormEquiv q).val =
        quaternionLeftHom (quaternionEightHom q) := rfl
    have hconj :
        s3Quat (conjugateAmbient ((quaternionEightSpaceFormEquiv q).val x)) =
          star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ) := by
      rw [conjugateAmbient_quaternion, hγ, quaternionLeftHom_apply, star_mul]
    have hpoint : conjugateAmbient ((quaternionEightSpaceFormEquiv q).val x) =
        s3Quat.symm (star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ)) := by
      apply s3Quat.injective
      rw [s3Quat.apply_symm_apply]
      exact hconj
    have hx : conjugateAmbient x = s3Quat.symm (star (s3Quat x)) := by
      apply s3Quat.injective
      rw [s3Quat.apply_symm_apply, conjugateAmbient_quaternion]
    have haxis := quaternionEightHom_star_normalizes_hopf_axis q
    have hnot :
        star (quaternionEightHom q : Quaternion ℝ) * quaternionEightHopfAxis *
            (quaternionEightHom q : Quaternion ℝ) ≠ quaternionEightHopfAxis := by
      intro h
      exact hq (by simpa [quaternionHopfAxisStabilizer] using h)
    have hnorm :
        r * quaternionEightHopfAxis * star r = -quaternionEightHopfAxis := by
      rcases haxis with hplus | hminus
      · exact (hnot (by simpa [r, qh] using hplus)).elim
      · simpa [r, qh] using hminus
    have hfactor :
        (z * r) * quaternionEightHopfAxis * star (z * r) =
          z * (r * quaternionEightHopfAxis * star r) * star z := by
      rw [star_mul]
      noncomm_ring
    rw [hpoint, hx, ambientHopf_s3Quat, ambientHopf_s3Quat]
    change quaternionHopfBase (z * r) = -quaternionHopfBase z
    unfold quaternionHopfBase
    rw [hfactor, hnorm]
    ext i
    fin_cases i <;> simp

end DifferentialGeometry.Geometry.QuaternionHopfBaseSign

namespace DifferentialGeometry.Geometry.QuaternionHopfFibre

def ambientHopfToHopfS3Reflection (v : E3) : E3 := !₂[v 0, -v 1, v 2]

theorem ambientHopf_hopfS3_reflection (x : E4) :
    ambientHopf x = ambientHopfToHopfS3Reflection (hopfS3 x) := by
  have hbase : quaternionHopfBase (s3Quat x) =
      ambientHopfToHopfS3Reflection (hopfS3 x) := by
    rfl
  have h := ambientHopf_s3Quat (s3Quat x)
  have hx : s3Quat.symm (s3Quat x) = x := s3Quat.symm_apply_apply x
  rw [hx] at h
  exact h.trans hbase

theorem ambientHopfToHopfS3Reflection_injective :
    Function.Injective ambientHopfToHopfS3Reflection := by
  intro x y h
  have h0 := congrArg (fun z : E3 => z 0) h
  have h1 := congrArg (fun z : E3 => z 1) h
  have h2 := congrArg (fun z : E3 => z 2) h
  ext i
  fin_cases i
  · simpa [ambientHopfToHopfS3Reflection] using h0
  · simpa [ambientHopfToHopfS3Reflection] using h1
  · simpa [ambientHopfToHopfS3Reflection] using h2

theorem quaternionEightHopfS3Action (q : QuaternionGroup 2) (x : E4) :
    hopfS3 ((quaternionEightSpaceFormEquiv q).val x) =
      quatRotate (quaternionEightHom q) (hopfS3 x) := by
  have hγ : (quaternionEightSpaceFormEquiv q).val =
      quaternionLeftHom (quaternionEightHom q) := rfl
  rw [hγ]
  change hopfS3 (s3Act (quaternionEightHom q, 1) x) = _
  exact hopfS3_s3Act (quaternionEightHom q, 1) x

theorem quaternionEightHopfFibresPreserved (q : QuaternionGroup 2)
    (x y : ThreeManifold.SphereCarrier.{0}) (hxy : hopfMap x = hopfMap y) :
    hopfMap (standardThreeSphereLiftDiffeomorph.{0}
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionEightSpaceFormEquiv q).val (ThreeManifold.sphereDownPoint x))) =
    hopfMap (standardThreeSphereLiftDiffeomorph.{0}
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionEightSpaceFormEquiv q).val (ThreeManifold.sphereDownPoint y))) := by
  have hdown := congrArg (fun v : SphereTwoLift.{0} => (v.down : E3)) hxy
  rw [hopfMap_ambient x, hopfMap_ambient y] at hdown
  have hS3 : hopfS3 (ThreeManifold.sphereDownPoint x) = hopfS3 (ThreeManifold.sphereDownPoint y) := by
    apply ambientHopfToHopfS3Reflection_injective
    calc
      ambientHopfToHopfS3Reflection (hopfS3 (ThreeManifold.sphereDownPoint x)) =
          ambientHopf (ThreeManifold.sphereDownPoint x) :=
        (ambientHopf_hopfS3_reflection _).symm
      _ = ambientHopf (ThreeManifold.sphereDownPoint y) := hdown
      _ = ambientHopfToHopfS3Reflection (hopfS3 (ThreeManifold.sphereDownPoint y)) :=
        ambientHopf_hopfS3_reflection _
  have hactx := quaternionEightHopfS3Action q (ThreeManifold.sphereDownPoint x)
  have hacty := quaternionEightHopfS3Action q (ThreeManifold.sphereDownPoint y)
  have hAmbient :
      ambientHopf ((quaternionEightSpaceFormEquiv q).val (ThreeManifold.sphereDownPoint x)) =
        ambientHopf ((quaternionEightSpaceFormEquiv q).val (ThreeManifold.sphereDownPoint y)) := by
    calc
      ambientHopf ((quaternionEightSpaceFormEquiv q).val (ThreeManifold.sphereDownPoint x)) =
          ambientHopfToHopfS3Reflection
            (quatRotate (quaternionEightHom q) (hopfS3 (ThreeManifold.sphereDownPoint x))) := by
              rw [ambientHopf_hopfS3_reflection, hactx]
      _ = ambientHopfToHopfS3Reflection
            (quatRotate (quaternionEightHom q) (hopfS3 (ThreeManifold.sphereDownPoint y))) :=
              congrArg (fun z => ambientHopfToHopfS3Reflection
                (quatRotate (quaternionEightHom q) z)) hS3
      _ = ambientHopf
            ((quaternionEightSpaceFormEquiv q).val (ThreeManifold.sphereDownPoint y)) := by
              rw [ambientHopf_hopfS3_reflection, hacty]
  apply ULift.ext
  apply Subtype.ext
  rw [hopfMap_lift_ambient, hopfMap_lift_ambient]
  exact hAmbient

theorem quaternionEightSpaceForm_hopfFibrePreserving :
    ∀ (γ : quaternionEightSpaceForm.group) (x y : ThreeManifold.SphereCarrier.{0}),
      hopfMap x = hopfMap y →
      hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) γ.val (ThreeManifold.sphereDownPoint x))) =
      hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) γ.val (ThreeManifold.sphereDownPoint y))) := by
  intro γ x y hxy
  obtain ⟨q, hq⟩ := quaternionEightSpaceFormEquiv.surjective γ
  rw [← hq]
  exact quaternionEightHopfFibresPreserved q x y hxy

end DifferentialGeometry.Geometry.QuaternionHopfFibre
