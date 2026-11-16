module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Thurston.QuaternionAmbientHopf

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
