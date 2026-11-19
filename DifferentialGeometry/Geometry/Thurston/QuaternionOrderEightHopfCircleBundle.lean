module

public import Mathlib.Topology.Bases
public import DifferentialGeometry.Geometry.Thurston.QuaternionHopfBaseSign
public import DifferentialGeometry.Topology.Ehresmann.CircleBundleTrivialization
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm.QuaternionCircleBundle
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionAmbientHopf DifferentialGeometry.Geometry.QuaternionHopfBaseSign
open DifferentialGeometry.Geometry.QuaternionProjective
open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismHopfRotate
open DifferentialGeometry.Geometry.QuaternionPrismHopfInvariance
open DifferentialGeometry.Topology.ThreeManifold.QuaternionSpaceForm
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] uliftChartedSpace isManifold_ulift finrank_real_complex_fact'
attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

private theorem rootComplex_two : rootComplex 2 = Complex.I := by
  rw [rootComplex]
  have harg : (Real.pi * Complex.I : ℂ) / ((2 : ℕ) : ℝ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private theorem characterQ_two_val (k : ℕ) :
    (characterQ 2 (k : ZMod (2 * 2)) : Quaternion ℝ) =
      (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ^ k := by
  have h := congrArg Subtype.val (characterQ_natCast 2 k)
  rw [h]
  simp only [SubmonoidClass.coe_pow]
  have hI : (rootComplex 2 : Quaternion ℝ) = ⟨0, 1, 0, 0⟩ := by
    rw [rootComplex_two]
    apply Quaternion.ext <;> simp
  rw [hI]

theorem quaternionEightHom_eq_prismHom_two (q : QuaternionGroup 2) :
    quaternionEightHom q = hom 2 q := by
  apply Subtype.ext
  rcases q with i | i
  · change quaternionEightValue (.a i) = (value 2 (.a i) : Quaternion ℝ)
    fin_cases i
    · change (1 : Quaternion ℝ) = (characterQ 2 (0 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> simp
    · change (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = (characterQ 2 (1 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> simp
    · change (-1 : Quaternion ℝ) = (characterQ 2 (2 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_two]
      apply Quaternion.ext <;> norm_num
    · change (⟨0, -1, 0, 0⟩ : Quaternion ℝ) = (characterQ 2 (3 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_succ, pow_two]
      apply Quaternion.ext <;> norm_num
  · change quaternionEightValue (.xa i) = (value 2 (.xa i) : Quaternion ℝ)
    change _ = jQuaternion * (characterQ 2 i : Quaternion ℝ)
    fin_cases i
    · change (⟨0, 0, 1, 0⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (0 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> norm_num [jQuaternion]
    · change (⟨0, 0, 0, -1⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (1 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> norm_num [jQuaternion]
    · change (⟨0, 0, -1, 0⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (2 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_two]
      apply Quaternion.ext <;> norm_num [jQuaternion]
    · change (⟨0, 0, 0, 1⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (3 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_succ, pow_two]
      apply Quaternion.ext <;> norm_num [jQuaternion]

theorem quaternionEightHom_range_eq : quaternionEightHom.range = (hom 2).range := by
  ext x
  simp [MonoidHom.mem_range, quaternionEightHom_eq_prismHom_two]

theorem quaternionEightSpaceForm_group_eq :
    quaternionEightSpaceForm.group = (spaceForm 2).group := by
  change quaternionEightHom.range.map quaternionLeftHom = (hom 2).range.map quaternionLeftHom
  rw [quaternionEightHom_range_eq]

private theorem quaternionEightHom_val (q : QuaternionGroup 2) :
    (quaternionEightHom q : Quaternion ℝ) = quaternionEightValue q := rfl

private theorem star_rotateUnit_mul_hom_two (q : QuaternionGroup 2) :
    ∃ q' : QuaternionGroup 2,
      star (rotateUnit : Quaternion ℝ) * (hom 2 q : Quaternion ℝ) * (rotateUnit : Quaternion ℝ) =
        (hom 2 q' : Quaternion ℝ) := by
  have hr : (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, -halfRoot, 0⟩ := rfl
  have hrs : star (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, halfRoot, 0⟩ := by
    rw [hr]
    apply Quaternion.ext <;> simp
  rcases q with i | i
  · fin_cases i
    · refine ⟨.a 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
  · fin_cases i
    · refine ⟨.xa 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]

private theorem rotateUnit_mul_hom_two_star (q : QuaternionGroup 2) :
    ∃ q' : QuaternionGroup 2,
      (rotateUnit : Quaternion ℝ) * (hom 2 q : Quaternion ℝ) * star (rotateUnit : Quaternion ℝ) =
        (hom 2 q' : Quaternion ℝ) := by
  have hr : (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, -halfRoot, 0⟩ := rfl
  have hrs : star (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, halfRoot, 0⟩ := by
    rw [hr]
    apply Quaternion.ext <;> simp
  rcases q with i | i
  · fin_cases i
    · refine ⟨.a 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
  · fin_cases i
    · refine ⟨.xa 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]

private theorem rotateAmbient_symm_conj_mem_spaceForm (γ : quaternionEightSpaceForm.group) :
    MulAut.conj rotateAmbient.symm γ.val ∈ (spaceForm 2).group := by
  have hmem : γ.val ∈ (spaceForm 2).group := quaternionEightSpaceForm_group_eq ▸ γ.property
  obtain ⟨u, hu, hγ⟩ := Subgroup.mem_map.mp hmem
  obtain ⟨q, hq⟩ := hu
  obtain ⟨q', hq'⟩ := star_rotateUnit_mul_hom_two q
  refine Subgroup.mem_map.mpr ⟨hom 2 q', ⟨q', rfl⟩, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  apply s3Quat.injective
  rw [quaternionLeftHom_apply, ← hq', MulAut.conj_apply]
  have h1 : ∀ y : E4, s3Quat (rotateAmbient y) = (rotateUnit : Quaternion ℝ) * s3Quat y :=
    quaternionLeftHom_apply rotateUnit
  have h2 : ∀ y : E4, s3Quat (rotateAmbient.symm y) =
      star (rotateUnit : Quaternion ℝ) * s3Quat y := by
    intro y
    have hmul := h1 (rotateAmbient.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at hmul
    have hu1 : star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ) = 1 :=
      Unitary.coe_star_mul_self rotateUnit
    calc
      s3Quat (rotateAmbient.symm y) =
          (star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ)) *
            s3Quat (rotateAmbient.symm y) := by rw [hu1, one_mul]
      _ = star (rotateUnit : Quaternion ℝ) *
            ((rotateUnit : Quaternion ℝ) * s3Quat (rotateAmbient.symm y)) := mul_assoc _ _ _
      _ = star (rotateUnit : Quaternion ℝ) * s3Quat y := by rw [← hmul]
  change _ = s3Quat (rotateAmbient.symm (γ.val (rotateAmbient x)))
  rw [← hγ, ← hq, h2, quaternionLeftHom_apply, h1]
  simp only [mul_assoc]

private theorem rotateAmbient_conj_mem_quaternionEightSpaceForm (η : (spaceForm 2).group) :
    MulAut.conj rotateAmbient η.val ∈ quaternionEightSpaceForm.group := by
  rw [quaternionEightSpaceForm_group_eq]
  obtain ⟨u, hu, hη⟩ := Subgroup.mem_map.mp η.property
  obtain ⟨q, hq⟩ := hu
  obtain ⟨q', hq'⟩ := rotateUnit_mul_hom_two_star q
  refine Subgroup.mem_map.mpr ⟨hom 2 q', ⟨q', rfl⟩, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  apply s3Quat.injective
  rw [quaternionLeftHom_apply, ← hq', MulAut.conj_apply]
  have h1 : ∀ y : E4, s3Quat (rotateAmbient y) = (rotateUnit : Quaternion ℝ) * s3Quat y :=
    quaternionLeftHom_apply rotateUnit
  have h2 : ∀ y : E4, s3Quat (rotateAmbient.symm y) =
      star (rotateUnit : Quaternion ℝ) * s3Quat y := by
    intro y
    have hmul := h1 (rotateAmbient.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at hmul
    have hu1 : star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ) = 1 :=
      Unitary.coe_star_mul_self rotateUnit
    calc
      s3Quat (rotateAmbient.symm y) =
          (star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ)) *
            s3Quat (rotateAmbient.symm y) := by rw [hu1, one_mul]
      _ = star (rotateUnit : Quaternion ℝ) *
            ((rotateUnit : Quaternion ℝ) * s3Quat (rotateAmbient.symm y)) := mul_assoc _ _ _
      _ = star (rotateUnit : Quaternion ℝ) * s3Quat y := by rw [← hmul]
  change _ = s3Quat (rotateAmbient (η.val (rotateAmbient.symm x)))
  rw [← hη, ← hq, h1, quaternionLeftHom_apply, h2]
  simp only [mul_assoc]

private theorem sphereDiffeo_conj_apply_local (φ γ : E4 ≃ₗᵢ[ℝ] E4) (x : Metric.sphere (0 : E4) 1) :
    DifferentialGeometry.Geometry.sphereDiffeo (n := 3) (MulAut.conj φ γ)
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) φ x) =
      DifferentialGeometry.Geometry.sphereDiffeo (n := 3) φ
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) γ x) := by
  apply Subtype.ext
  simp only [DifferentialGeometry.Geometry.sphereDiffeo_coe, MulAut.conj_apply]
  rw [show (φ * γ * φ⁻¹) (φ x) = φ (γ (φ⁻¹ (φ x))) by simp]
  simp

theorem quaternionEight_orbitSetoid_iff_prism (a b : Metric.sphere (0 : E4) 1) :
    quaternionEightSpaceForm.orbitSetoid a b ↔
      (spaceForm 2).orbitSetoid
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm a)
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm b) := by
  have hq1 : quaternionEightSpaceForm.orbitSetoid a b ↔
      quaternionEightSpaceForm.projection a = quaternionEightSpaceForm.projection b :=
    Quotient.eq.symm
  have hq2 : (spaceForm 2).orbitSetoid
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm a)
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm b) ↔
      (spaceForm 2).projection
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm a) =
      (spaceForm 2).projection
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm b) :=
    Quotient.eq.symm
  rw [hq1, hq2, SphericalSpaceFormGroup.projection_eq_iff,
    SphericalSpaceFormGroup.projection_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨MulAut.conj rotateAmbient.symm γ.val,
      rotateAmbient_symm_conj_mem_spaceForm γ⟩, ?_⟩
    change DifferentialGeometry.Geometry.sphereDiffeo (n := 3) (MulAut.conj rotateAmbient.symm γ.val)
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm a) =
      DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm b
    rw [sphereDiffeo_conj_apply_local, hγ]
  · rintro ⟨η, hη⟩
    refine ⟨⟨MulAut.conj rotateAmbient η.val,
      rotateAmbient_conj_mem_quaternionEightSpaceForm η⟩, ?_⟩
    have hη' : DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
          (MulAut.conj rotateAmbient η.val)
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient
            (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm a)) =
        DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm b) := by
      rw [sphereDiffeo_conj_apply_local]
      exact congrArg (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient) hη
    have hid : ∀ z : Metric.sphere (0 : E4) 1,
        DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm z) = z := fun z => by
      apply Subtype.ext
      simp [DifferentialGeometry.Geometry.sphereDiffeo_coe]
    rw [hid a, hid b] at hη'
    exact hη'

noncomputable def quaternionEightToPrismOrbitEquiv :
    quaternionEightSpaceForm.Orbit ≃ (spaceForm 2).Orbit :=
  Quotient.congr
    (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm).toEquiv
    quaternionEight_orbitSetoid_iff_prism

theorem quaternionEightToPrismOrbitEquiv_projection (x : Metric.sphere (0 : E4) 1) :
    quaternionEightToPrismOrbitEquiv (quaternionEightSpaceForm.projection x) =
      (spaceForm 2).projection
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm x) :=
  Quotient.congr_mk _ quaternionEight_orbitSetoid_iff_prism x

theorem quaternionEightToPrismOrbitEquiv_symm_projection (x : Metric.sphere (0 : E4) 1) :
    quaternionEightToPrismOrbitEquiv.symm ((spaceForm 2).projection x) =
      quaternionEightSpaceForm.projection
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient x) := by
  have h := quaternionEightToPrismOrbitEquiv_projection
    (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient x)
  have hid : DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient x) = x := by
    apply Subtype.ext
    simp [DifferentialGeometry.Geometry.sphereDiffeo_coe]
  rw [hid] at h
  rw [← h, Equiv.symm_apply_apply]

noncomputable def quaternionEightToPrismOrbitDiffeomorph :
    quaternionEightSpaceForm.Orbit ≃ₘ⟮𝓡 3, 𝓡 3⟯ (spaceForm 2).Orbit where
  toEquiv := quaternionEightToPrismOrbitEquiv
  contMDiff_toFun := by
    refine IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
      quaternionEightSpaceForm.projection_isLocalDiffeomorph
      quaternionEightSpaceForm.projection_surjective ?_
    have hcomp :
        ⇑quaternionEightToPrismOrbitEquiv ∘ quaternionEightSpaceForm.projection =
        (spaceForm 2).projection ∘
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm) :=
      funext quaternionEightToPrismOrbitEquiv_projection
    rw [hcomp]
    exact (spaceForm 2).projection_isLocalDiffeomorph.contMDiff.comp
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm).contMDiff
  contMDiff_invFun := by
    refine IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
      (spaceForm 2).projection_isLocalDiffeomorph
      (spaceForm 2).projection_surjective ?_
    have hcomp :
        ⇑quaternionEightToPrismOrbitEquiv.symm ∘ (spaceForm 2).projection =
        quaternionEightSpaceForm.projection ∘
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient) :=
      funext quaternionEightToPrismOrbitEquiv_symm_projection
    rw [hcomp]
    exact quaternionEightSpaceForm.projection_isLocalDiffeomorph.contMDiff.comp
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient).contMDiff

theorem quaternionEightToPrismOrbitDiffeomorph_projection (x : Metric.sphere (0 : E4) 1) :
    quaternionEightToPrismOrbitDiffeomorph (quaternionEightSpaceForm.projection x) =
      (spaceForm 2).projection
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm x) :=
  quaternionEightToPrismOrbitEquiv_projection x

theorem prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph
    (x : quaternionEightSpaceForm.Orbit) :
    prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph x) =
      quaternionEightProjectedHopf x := by
  obtain ⟨z, rfl⟩ := quaternionEightSpaceForm.projection_surjective x
  rw [quaternionEightToPrismOrbitDiffeomorph_projection, prismProjectedHopf_projection,
    quaternionEightProjectedHopf_projection]
  change projectedHopf (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient
    (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm z)) = projectedHopf z
  have hid : DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient.symm z) = z := by
    apply Subtype.ext
    simp [DifferentialGeometry.Geometry.sphereDiffeo_coe]
  rw [hid]

theorem quaternionEightProjectedHopf_isProper :
    IsProperMap quaternionEightProjectedHopf := by
  have hcomp : quaternionEightProjectedHopf =
      prismProjectedHopf 2 ∘ quaternionEightToPrismOrbitDiffeomorph := by
    funext x
    exact (prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph x).symm
  rw [hcomp]
  exact (dicyclicHopfCircleFibration 2).1.comp
    quaternionEightToPrismOrbitDiffeomorph.toHomeomorph.isProperMap

theorem quaternionEightProjectedHopf_mfderiv_surjective
    (x : quaternionEightSpaceForm.Orbit) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2)
      quaternionEightProjectedHopf x) := by
  have hcomp : quaternionEightProjectedHopf =
      prismProjectedHopf 2 ∘ quaternionEightToPrismOrbitDiffeomorph := by
    funext z
    exact (prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph z).symm
  rw [hcomp]
  have hchain := mfderiv_comp x
    ((prismProjectedHopf_smooth 2).mdifferentiableAt (by simp))
    (quaternionEightToPrismOrbitDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  intro y
  obtain ⟨w, hw⟩ := (dicyclicHopfCircleFibration 2).2.1
    (quaternionEightToPrismOrbitDiffeomorph x) y
  obtain ⟨v, hv⟩ :=
    (quaternionEightToPrismOrbitDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).surjective w
  refine ⟨v, ?_⟩
  have hc := congrArg (fun L => L v) hchain
  have hv' : mfderiv (𝓡 3) (𝓡 3) quaternionEightToPrismOrbitDiffeomorph x v = w := by
    rw [← quaternionEightToPrismOrbitDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact hv
  exact (hc.trans (congrArg (mfderiv (𝓡 3) (𝓡 2) (prismProjectedHopf 2)
    (quaternionEightToPrismOrbitDiffeomorph x)) hv')).trans hw

theorem quaternionEightProjectedHopf_mfderiv_surjective_at_projection
    (x : Metric.sphere (0 : E4) 1) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2)
      quaternionEightProjectedHopf (quaternionEightSpaceForm.projection x)) :=
  quaternionEightProjectedHopf_mfderiv_surjective _

theorem quaternionEightProjectedHopf_fiber_connected
    (y : quaternionEightSpaceForm.Orbit) :
    IsConnected {z | quaternionEightProjectedHopf z =
      quaternionEightProjectedHopf y} := by
  have himg : quaternionEightToPrismOrbitDiffeomorph.symm ''
      {w | prismProjectedHopf 2 w = prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph y)} =
      {z | quaternionEightProjectedHopf z = quaternionEightProjectedHopf y} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : prismProjectedHopf 2 w =
          prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph y) := hw
      change quaternionEightProjectedHopf (quaternionEightToPrismOrbitDiffeomorph.symm w) =
        quaternionEightProjectedHopf y
      rw [← prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph,
        Diffeomorph.apply_symm_apply, hw',
        prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph]
    · intro hz
      refine ⟨quaternionEightToPrismOrbitDiffeomorph z, ?_,
        quaternionEightToPrismOrbitDiffeomorph.symm_apply_apply z⟩
      have hz' : quaternionEightProjectedHopf z = quaternionEightProjectedHopf y := hz
      change prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph z) =
        prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph y)
      rw [prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph,
        prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph]
      exact hz'
  rw [← himg]
  exact ((dicyclicHopfCircleFibration 2).2.2.1
    (quaternionEightToPrismOrbitDiffeomorph y)).image _
    quaternionEightToPrismOrbitDiffeomorph.symm.continuous.continuousOn

def quaternionEightProjectedHopfTopMap :
    C((⊤ : TopologicalSpace.Opens quaternionEightSpaceForm.Orbit),
      RealProjectivePlane) :=
  ⟨fun x => quaternionEightProjectedHopf x.val,
    quaternionEightProjectedHopf_smooth.continuous.comp
      continuous_subtype_val⟩

abbrev quaternionEightProjectedHopfFullPreimage
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens quaternionEightSpaceForm.Orbit :=
  ⟨quaternionEightProjectedHopf ⁻¹' Q,
    Q.isOpen.preimage quaternionEightProjectedHopf_smooth.continuous⟩

def quaternionEightProjectedHopfOpenTransport
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens.comap quaternionEightProjectedHopfTopMap Q ≃ₘ⟮
      𝓡 3, 𝓡 3⟯ quaternionEightProjectedHopfFullPreimage Q where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, by simp⟩, x.property⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff
      (quaternionEightProjectedHopfFullPreimage Q) _).mp
    change ContMDiff (𝓡 3) (𝓡 3) ∞
      ((Subtype.val : (⊤ : TopologicalSpace.Opens
        quaternionEightSpaceForm.Orbit) → quaternionEightSpaceForm.Orbit) ∘
        (Subtype.val : TopologicalSpace.Opens.comap
          quaternionEightProjectedHopfTopMap Q →
          (⊤ : TopologicalSpace.Opens quaternionEightSpaceForm.Orbit)))
    exact contMDiff_subtype_val.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff
      (TopologicalSpace.Opens.comap quaternionEightProjectedHopfTopMap Q) _).mp
    apply (ContMDiff.subtypeVal_comp_iff
      (⊤ : TopologicalSpace.Opens quaternionEightSpaceForm.Orbit) _).mp
    exact contMDiff_subtype_val

def quaternionEightToPrismComapDiffeomorph
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens.comap quaternionEightProjectedHopfTopMap Q ≃ₘ⟮𝓡 3, 𝓡 3⟯
      TopologicalSpace.Opens.comap (prismProjectedHopfTopMap 2) Q where
  toEquiv :=
    { toFun := fun x =>
        ⟨⟨quaternionEightToPrismOrbitDiffeomorph x.val.val, by simp⟩, by
          change prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph x.val.val) ∈ Q
          rw [prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph]
          exact x.property⟩
      invFun := fun y =>
        ⟨⟨quaternionEightToPrismOrbitDiffeomorph.symm y.val.val, by simp⟩, by
          have hy : prismProjectedHopf 2 y.val.val ∈ Q := y.property
          change quaternionEightProjectedHopf (quaternionEightToPrismOrbitDiffeomorph.symm y.val.val) ∈ Q
          rwa [← prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph,
            Diffeomorph.apply_symm_apply]⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        exact quaternionEightToPrismOrbitDiffeomorph.symm_apply_apply x.val.val
      right_inv := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        exact quaternionEightToPrismOrbitDiffeomorph.apply_symm_apply y.val.val }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact quaternionEightToPrismOrbitDiffeomorph.contMDiff.comp
      (contMDiff_subtype_val.comp contMDiff_subtype_val)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact quaternionEightToPrismOrbitDiffeomorph.symm.contMDiff.comp
      (contMDiff_subtype_val.comp contMDiff_subtype_val)

noncomputable def quaternionEightHopfCircleFibration :
    CircleFibration (NoCuts.carrier quaternionEightSpaceForm.manifold) ⊤ :=
  let F := prismHopfCircleFibration 2
  { base := F.base
    projection := quaternionEightProjectedHopfTopMap
    surjective := by
      intro y
      obtain ⟨x, hx⟩ := quaternionEightProjectedHopf_surjective y
      exact ⟨⟨x, Set.mem_univ x⟩, hx⟩
    smooth := quaternionEightProjectedHopf_smooth.comp contMDiff_subtype_val
    neighborhood := F.neighborhood
    mem_neighborhood := F.mem_neighborhood
    trivialization := fun y =>
      (quaternionEightToPrismComapDiffeomorph (F.neighborhood y)).trans (F.trivialization y)
    projection_trivialization := fun y x => by
      have h := F.projection_trivialization y
        (quaternionEightToPrismComapDiffeomorph (F.neighborhood y) x)
      exact h.trans (prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph x.val.val) }

noncomputable def quaternionEightHopfRawPresentation :
    RawGraphPresentation (NoCuts.carrier quaternionEightSpaceForm.manifold) :=
  RawGraphPresentation.ofClosedCircleFibration quaternionEightSpaceForm.manifold
    quaternionEightHopfCircleFibration

universe u

theorem quaternionEightHopfRawPresentation_ulift :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      quaternionEightSpaceForm.manifold.ulift.{0, u})) :=
  nonempty_rawGraphPresentation_transport_universe
    (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
      quaternionEightSpaceForm.manifold.toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftDiffeomorph_preservesOrientation.{0, u}
      quaternionEightSpaceForm.manifold.toClosedOrientedManifold)
    ⟨quaternionEightHopfRawPresentation⟩

end
