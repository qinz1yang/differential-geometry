module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
public import DifferentialGeometry.Geometry.Thurston.SphericalScrew
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

def quaternionLeftHom : unitary (Quaternion ℝ) →*
    (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) where
  toFun q := s3Act (q, 1)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply s3Quat.injective
    rw [s3Act_apply]
    simp [s3FibreUnit_zero]
  map_mul' q r := by
    apply LinearIsometryEquiv.ext
    intro x
    apply s3Quat.injective
    change s3Quat (s3Act (q * r, 1) x) = s3Quat (s3Act (q, 1) (s3Act (r, 1) x))
    rw [s3Act_apply, s3Act_apply, s3Act_apply]
    simp [s3FibreUnit_zero, mul_assoc]

theorem quaternionLeftHom_apply (q : unitary (Quaternion ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) :
    s3Quat (quaternionLeftHom q x) = (q : Quaternion ℝ) * s3Quat x := by
  rw [show quaternionLeftHom q = s3Act (q, 1) from rfl, s3Act_apply]
  simp [s3FibreUnit_zero]

theorem quaternionLeftHom_injective : Function.Injective quaternionLeftHom := by
  intro q r h
  apply Subtype.ext
  have he := congrArg (fun A => s3Quat (A (s3Quat.symm 1))) h
  simpa only [quaternionLeftHom_apply, s3Quat.apply_symm_apply, mul_one] using he

private theorem quaternionLeft_fixed (q : unitary (Quaternion ℝ))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : Geometry.sphereDiffeo (n := 3) (quaternionLeftHom q) x = x) : q = 1 := by
  have hval : s3Quat (quaternionLeftHom q x) = s3Quat x :=
    congrArg (fun y => s3Quat y.val) hx
  have hn : s3Quat x ≠ 0 := by
    intro h
    have hm : norm (s3Quat x) = (1 : ℝ) :=
      (s3Quat.norm_map x).trans (mem_sphere_zero_iff_norm.mp x.property)
    have hm0 : norm (s3Quat x) = 0 := (congrArg norm h).trans norm_zero
    exact zero_ne_one (hm0.symm.trans hm)
  apply Subtype.ext
  exact mul_right_cancel₀ hn ((quaternionLeftHom_apply q x).symm.trans
    (hval.trans (one_mul _).symm))

def quaternionLeftSpaceForm (H : Subgroup (unitary (Quaternion ℝ))) [instH : Finite H] :
    SphericalSpaceFormGroup where
  group := H.map quaternionLeftHom
  finite := Finite.of_surjective
    (fun q : H => (⟨quaternionLeftHom q.val,
      Subgroup.mem_map.mpr ⟨q.val, q.property, rfl⟩⟩ : H.map quaternionLeftHom))
    (by
      intro γ
      obtain ⟨q, hq, he⟩ := γ.property
      exact ⟨⟨q, hq⟩, Subtype.ext he⟩)
  positive := by
    intro γ
    by_cases he : γ = 1
    · have hv : γ.val = 1 := congrArg Subtype.val he
      rw [hv]
      exact Geometry.sphereDiffeo_preservesOrientation_of_det_eq_one _ LinearMap.det_id
    · apply Geometry.sphereDiffeo_preservesOrientation_of_fixed_point_free
      intro x hx
      obtain ⟨q, hq, hγ⟩ := γ.property
      have hfix : Geometry.sphereDiffeo (n := 3) (quaternionLeftHom q) x = x := by
        rw [hγ]
        exact hx
      have hq1 := quaternionLeft_fixed q x hfix
      apply he
      apply Subtype.ext
      simp only [← hγ, hq1, map_one, Subgroup.coe_one]
  free := by
    intro γ x hx
    obtain ⟨q, hq, hγ⟩ := γ.property
    have hfix : Geometry.sphereDiffeo (n := 3) (quaternionLeftHom q) x = x := by
      rw [hγ]
      exact hx
    have hq1 := quaternionLeft_fixed q x hfix
    apply Subtype.ext
    simp only [← hγ, hq1, map_one, Subgroup.coe_one]

def quaternionLeftSpaceFormEquiv (H : Subgroup (unitary (Quaternion ℝ))) [instH : Finite H] :
    H ≃* (@quaternionLeftSpaceForm H instH).group :=
  H.equivMapOfInjective quaternionLeftHom quaternionLeftHom_injective

theorem quaternionLeftSpaceForm_hopf (H : Subgroup (unitary (Quaternion ℝ)))
    [instH : Finite H] (γ : H) (x : EuclideanSpace ℝ (Fin 4)) :
    hopfS3 ((@quaternionLeftSpaceFormEquiv H instH γ).val x) = quatRotate γ.val (hopfS3 x) :=
  hopfS3_s3Act (γ.val, 1) x

def quaternionEightValue : QuaternionGroup 2 → Quaternion ℝ
  | .a i => ![(1 : Quaternion ℝ), ⟨0, 1, 0, 0⟩, -1, ⟨0, -1, 0, 0⟩] i
  | .xa i => ![⟨0, 0, 1, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩] i

theorem quaternionEightValue_unitary (q : QuaternionGroup 2) :
    quaternionEightValue q ∈ unitary (Quaternion ℝ) := by
  apply Unitary.mem_iff.mpr
  have hn : Quaternion.normSq (quaternionEightValue q) = 1 := by
    cases q with
    | a i => fin_cases i <;> norm_num [quaternionEightValue, Quaternion.normSq_def']
    | xa i => fin_cases i <;> norm_num [quaternionEightValue, Quaternion.normSq_def']
  constructor
  · rw [Quaternion.star_mul_self, hn]
    rfl
  · rw [Quaternion.self_mul_star, hn]
    rfl

theorem quaternionEightValue_mul (q r : QuaternionGroup 2) :
    quaternionEightValue (q * r) = quaternionEightValue q * quaternionEightValue r := by
  rcases q with i | i <;> rcases r with j | j
  all_goals simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
    QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  all_goals fin_cases i <;> fin_cases j
  all_goals first
  | change (1 : Quaternion ℝ) = _
  | change (-1 : Quaternion ℝ) = _
  | change (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = _
  | change (⟨0, -1, 0, 0⟩ : Quaternion ℝ) = _
  | change (⟨0, 0, 1, 0⟩ : Quaternion ℝ) = _
  | change (⟨0, 0, -1, 0⟩ : Quaternion ℝ) = _
  | change (⟨0, 0, 0, 1⟩ : Quaternion ℝ) = _
  | change (⟨0, 0, 0, -1⟩ : Quaternion ℝ) = _
  all_goals apply Quaternion.ext <;> norm_num [quaternionEightValue]

def quaternionEightHom : QuaternionGroup 2 →* unitary (Quaternion ℝ) where
  toFun q := ⟨quaternionEightValue q, quaternionEightValue_unitary q⟩
  map_one' := Subtype.ext (by rfl)
  map_mul' q r := Subtype.ext (quaternionEightValue_mul q r)

theorem quaternionEightHom_injective : Function.Injective quaternionEightHom := by
  intro q r h
  have hv := congrArg Subtype.val h
  cases q with
  | a i =>
    cases r with
    | a j =>
      fin_cases i <;> fin_cases j <;> first
      | rfl
      | norm_num [quaternionEightHom, quaternionEightValue, Quaternion.ext_iff] at hv
    | xa j =>
      fin_cases i <;> fin_cases j <;> first
      | rfl
      | norm_num [quaternionEightHom, quaternionEightValue, Quaternion.ext_iff] at hv
  | xa i =>
    cases r with
    | a j =>
      fin_cases i <;> fin_cases j <;> first
      | rfl
      | norm_num [quaternionEightHom, quaternionEightValue, Quaternion.ext_iff] at hv
    | xa j =>
      fin_cases i <;> fin_cases j <;> first
      | rfl
      | norm_num [quaternionEightHom, quaternionEightValue, Quaternion.ext_iff] at hv

instance instQuaternionEightRangeFinite : Finite quaternionEightHom.range :=
  Finite.of_surjective quaternionEightHom.rangeRestrict quaternionEightHom.rangeRestrict_surjective

def quaternionEightSpaceForm : SphericalSpaceFormGroup :=
  quaternionLeftSpaceForm quaternionEightHom.range

def quaternionEightSpaceFormEquiv : QuaternionGroup 2 ≃* quaternionEightSpaceForm.group :=
  (MonoidHom.ofInjective quaternionEightHom_injective).trans
    (quaternionLeftSpaceFormEquiv quaternionEightHom.range)

theorem quaternionEightSpaceForm_card : Nat.card quaternionEightSpaceForm.group = 8 := by
  rw [← Nat.card_congr quaternionEightSpaceFormEquiv.toEquiv, Nat.card_eq_fintype_card,
    QuaternionGroup.card]

theorem quaternionEightSpaceForm_noncommutative :
    ∃ γ δ : quaternionEightSpaceForm.group, γ * δ ≠ δ * γ := by
  refine ⟨quaternionEightSpaceFormEquiv (.a 1), quaternionEightSpaceFormEquiv (.xa 0), ?_⟩
  intro h
  have he := quaternionEightSpaceFormEquiv.injective
    ((quaternionEightSpaceFormEquiv.map_mul _ _).trans
      (h.trans (quaternionEightSpaceFormEquiv.map_mul _ _).symm))
  have hn : (QuaternionGroup.a 1 : QuaternionGroup 2) * .xa 0 ≠ .xa 0 * .a 1 := by decide
  exact hn he

end DifferentialGeometry.Geometry

section QuaternionProjectiveHopfMove
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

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

theorem hopfMap_ambient (p : ThreeManifold.SphereCarrier.{0}) :
    ((hopfMap p).down : EuclideanSpace ℝ (Fin 3)) = ambientHopf (ThreeManifold.sphereDown p) := by
  change planeHeightCoordinates.symm (hopfPlane p, ThreeManifold.cliffordHeight p) =
    ambientHopf (ThreeManifold.sphereDown p)
  ext i
  fin_cases i <;>
    simp [planeHeightCoordinates, hopfPlane, ThreeManifold.cliffordHeight, ThreeManifold.sphereFirst, ThreeManifold.sphereSecond,
      ThreeManifold.pairCoordinates, ambientHopf, Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem hopfMap_lift_ambient (x : Metric.sphere (0 : E4) 1) :
    ((hopfMap (standardThreeSphereLiftDiffeomorph.{0} x)).down :
      EuclideanSpace ℝ (Fin 3)) = ambientHopf (x : E4) := by
  have hdown : ThreeManifold.sphereDown (standardThreeSphereLiftDiffeomorph.{0} x) = (x : E4) :=
    congrArg (fun z : Metric.sphere (0 : E4) 1 => (z : E4))
      (standardThreeSphereLiftDiffeomorph.{0}.symm_apply_apply x)
  exact (hopfMap_ambient _).trans (congrArg ambientHopf hdown)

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
end QuaternionProjectiveHopfMove

section QuaternionAmbientHopfMove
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
end QuaternionAmbientHopfMove
