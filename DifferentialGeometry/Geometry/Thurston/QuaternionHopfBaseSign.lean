module

public import DifferentialGeometry.Geometry.Thurston.QuaternionAmbientHopf

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionProjective
open DifferentialGeometry.Geometry.QuaternionAmbientHopf
open scoped Manifold ContDiff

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
