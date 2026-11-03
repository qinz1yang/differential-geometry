module

public import DifferentialGeometry.Geometry.Thurston.QuaternionSphereActions
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

attribute [local instance] uliftChartedSpace isManifold_ulift

namespace DifferentialGeometry.Geometry.QuaternionProjective

local notation "E4" => EuclideanSpace ℝ (Fin 4)

def conjugateQuaternion : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := Quaternion.star_smul
  norm_map' := Quaternion.norm_star

def conjugateAmbient : E4 ≃ₗᵢ[ℝ] E4 :=
  (s3Quat.trans conjugateQuaternion).trans s3Quat.symm

def projectedHopf (x : Metric.sphere (0 : E4) 1) : RealProjectivePlane :=
  realProjectivePlaneQuotientMap (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
    (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient x))).down

local instance instFinrankThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem conjugateAmbient_quaternion (x : E4) :
    s3Quat (conjugateAmbient x) = star (s3Quat x) := by
  change s3Quat (s3Quat.symm (star (s3Quat x))) = star (s3Quat x)
  exact s3Quat.apply_symm_apply _

theorem projectedHopf_smooth :
    ContMDiff (𝓡 3) (𝓡 2) ∞ projectedHopf := by
  let d := (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient).trans
    standardThreeSphereLiftDiffeomorph.{0}
  have hHopf : ContMDiff (𝓡 3) (𝓡 2) ∞
      (fun x => (hopfMap (d x)).down) :=
    (uliftDiffeomorph.{0, 0} (𝓡 2) (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.contMDiff.comp
        (contMDiff_hopfMap.comp d.contMDiff)
  exact realProjectiveSpaceQuotientMap_isLocalDiffeomorph.contMDiff.comp hHopf

theorem projectedHopf_surjective : Function.Surjective projectedHopf := by
  let d := (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient).trans
    standardThreeSphereLiftDiffeomorph.{0}
  intro b
  obtain ⟨y, hy⟩ := realProjectivePlaneQuotientMap_surjective b
  obtain ⟨z, hz⟩ := hopfMap_surjective.{0} (ULift.up y)
  refine ⟨d.symm z, ?_⟩
  change realProjectivePlaneQuotientMap (hopfMap (d (d.symm z))).down = b
  rw [d.apply_symm_apply, hz]
  exact hy

def ambientHopf (x : E4) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (x 0 * x 2 + x 1 * x 3), 2 * (x 1 * x 2 - x 0 * x 3),
    x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2]

theorem conjugateAmbient_apply (x : E4) :
    conjugateAmbient x = !₂[x 0, -x 1, -x 2, -x 3] := by
  apply s3Quat.injective
  rw [conjugateAmbient_quaternion]
  ext <;> simp [s3Quat]

theorem hopfMap_ambient (p : SphereCarrier.{0}) :
    ((hopfMap p).down : EuclideanSpace ℝ (Fin 3)) = ambientHopf (sphereDown p) := by
  change planeHeightCoordinates.symm (hopfPlane p, cliffordHeight p) =
    ambientHopf (sphereDown p)
  ext i
  fin_cases i <;>
    simp [planeHeightCoordinates, hopfPlane, cliffordHeight, sphereFirst, sphereSecond,
      pairCoordinates, ambientHopf, Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem hopfMap_lift_ambient (x : Metric.sphere (0 : E4) 1) :
    ((hopfMap (standardThreeSphereLiftDiffeomorph.{0} x)).down :
      EuclideanSpace ℝ (Fin 3)) = ambientHopf (x : E4) := by
  have hdown : sphereDown (standardThreeSphereLiftDiffeomorph.{0} x) = (x : E4) :=
    congrArg (fun z : Metric.sphere (0 : E4) 1 => (z : E4))
      (standardThreeSphereLiftDiffeomorph.{0}.symm_apply_apply x)
  exact (hopfMap_ambient _).trans (congrArg ambientHopf hdown)

def quaternionEightHopfAxis : Quaternion ℝ := ⟨0, 0, 0, 1⟩

theorem quaternionEightHom_a_value (i : Fin 4) :
    (quaternionEightHom (QuaternionGroup.a i) : Quaternion ℝ) =
      ![(1 : Quaternion ℝ), ⟨0, 1, 0, 0⟩, -1, ⟨0, -1, 0, 0⟩] i := by
  fin_cases i <;> rfl

theorem quaternionEightHom_xa_value (i : Fin 4) :
    (quaternionEightHom (QuaternionGroup.xa i) : Quaternion ℝ) =
      ![⟨0, 0, 1, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩] i := by
  fin_cases i <;> rfl

theorem quaternionEightHom_star_normalizes_hopf_axis
    (q : QuaternionGroup 2) :
    star (quaternionEightHom q : Quaternion ℝ) * quaternionEightHopfAxis *
        (quaternionEightHom q : Quaternion ℝ) = quaternionEightHopfAxis ∨
      star (quaternionEightHom q : Quaternion ℝ) * quaternionEightHopfAxis *
        (quaternionEightHom q : Quaternion ℝ) = -quaternionEightHopfAxis := by
  rcases q with i | i
  · fin_cases i
    · left
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_a_value]
    · right
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_a_value]
    · left
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_a_value]
    · right
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_a_value]
  · fin_cases i
    · right
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_xa_value]
    · left
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_xa_value]
    · right
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_xa_value]
    · left
      apply Quaternion.ext <;> norm_num [quaternionEightHopfAxis,
        quaternionEightHom_xa_value]

end DifferentialGeometry.Geometry.QuaternionProjective
