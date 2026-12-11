module

public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismAxisSign
public import DifferentialGeometry.Geometry.Thurston.QuaternionSphereActions
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Thurston

local notation "QH" => Quaternion ℝ
local notation "UQ" => unitary (Quaternion ℝ)

def halfRoot : ℝ := Real.sqrt (1 / 2)

theorem halfRoot_sq : halfRoot ^ 2 = 1 / 2 := by
  rw [halfRoot, Real.sq_sqrt (by norm_num)]

def rotateValue : QH := ⟨halfRoot, 0, -halfRoot, 0⟩

def rotateUnit : UQ :=
  ⟨rotateValue, by
    rw [Unitary.mem_iff]
    have hnormSq : Quaternion.normSq rotateValue = 1 := by
      rw [Quaternion.normSq_def']
      simp [rotateValue, halfRoot_sq]
      norm_num
    exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
      by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩

theorem rotate_axis :
    star (rotateUnit : QH) * quaternionEightHopfAxis *
      (rotateUnit : QH) = axisI := by
  apply Quaternion.ext <;>
    simp [rotateUnit, rotateValue, quaternionEightHopfAxis,
      axisI]
  nlinarith [halfRoot_sq]

end DifferentialGeometry.Geometry.Thurston


namespace DifferentialGeometry.Geometry.Thurston

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "QH" => Quaternion ℝ
local notation "UQ" => unitary (Quaternion ℝ)

def rotateAmbient : E4 ≃ₗᵢ[ℝ] E4 := quaternionLeftHom rotateUnit

def imaginaryVector (z : QH) : E3 := !₂[z.imI, -z.imJ, z.imK]

theorem imaginaryVector_neg (z : QH) :
    imaginaryVector (-z) = -imaginaryVector z := by
  ext i
  fin_cases i <;> simp [imaginaryVector]

def axisBase (q : QH) : E3 :=
  imaginaryVector (star q * axisI * q)

def prismProjectedHopfCover
    (x : Metric.sphere (0 : E4) 1) : RealProjectivePlane :=
  projectedHopf
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x)

theorem axisBase_leftAction (g : UQ) (q : QH)
    (h : star (g : QH) * axisI * (g : QH) = axisI ∨
      star (g : QH) * axisI * (g : QH) = -axisI) :
    axisBase ((g : QH) * q) = axisBase q ∨
      axisBase ((g : QH) * q) = -axisBase q := by
  rcases h with h | h
  · left
    unfold axisBase
    exact congrArg imaginaryVector (calc
      star ((g : QH) * q) * axisI * ((g : QH) * q) =
          star q * (star (g : QH) * axisI * (g : QH)) * q := by
            rw [star_mul]
            noncomm_ring
      _ = star q * axisI * q := by rw [h])
  · right
    unfold axisBase
    have hq : star ((g : QH) * q) * axisI * ((g : QH) * q) =
        -(star q * axisI * q) := by
      calc
        star ((g : QH) * q) * axisI * ((g : QH) * q) =
            star q * (star (g : QH) * axisI * (g : QH)) * q := by
              rw [star_mul]
              noncomm_ring
        _ = star q * (-axisI) * q := by rw [h]
        _ = -(star q * axisI * q) := by noncomm_ring
    calc
      imaginaryVector
          (star ((g : QH) * q) * axisI * ((g : QH) * q)) =
        imaginaryVector (-(star q * axisI * q)) :=
          congrArg imaginaryVector hq
      _ = -imaginaryVector (star q * axisI * q) :=
        imaginaryVector_neg _

theorem rotatedHopfVector (x : Metric.sphere (0 : E4) 1) :
    ((hopfMap (standardThreeSphereLiftDiffeomorph.{0}
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x)))).down :
      E3) = axisBase (s3Quat x) := by
  let y := DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x
  have hrot : s3Quat (y : E4) =
      (rotateUnit : QH) * s3Quat x := by
    change s3Quat (quaternionLeftHom rotateUnit (x : E4)) = _
    exact quaternionLeftHom_apply rotateUnit (x : E4)
  have hy : s3Quat (conjugateAmbient (y : E4)) =
      star ((rotateUnit : QH) * s3Quat x) := by
    rw [conjugateAmbient_quaternion, hrot]
  have hpoint : conjugateAmbient (y : E4) =
      s3Quat.symm (star ((rotateUnit : QH) * s3Quat x)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact hy
  calc
    _ = ambientHopf (conjugateAmbient (y : E4)) := hopfMap_lift_ambient
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient y)
    _ = quaternionHopfBase
          (star ((rotateUnit : QH) * s3Quat x)) := by
      rw [hpoint]
      exact ambientHopf_s3Quat _
    _ = axisBase (s3Quat x) := by
      unfold quaternionHopfBase axisBase
      exact congrArg imaginaryVector (calc
        star ((rotateUnit : QH) * s3Quat x) *
            quaternionEightHopfAxis *
            star (star ((rotateUnit : QH) * s3Quat x)) =
          star (s3Quat x) * (star (rotateUnit : QH) *
            quaternionEightHopfAxis * (rotateUnit : QH)) * s3Quat x := by
              simp only [star_mul, star_star]
              noncomm_ring
        _ = star (s3Quat x) * axisI * s3Quat x := by
          rw [rotate_axis])

theorem prismProjectedHopfCover_invariant (n : ℕ) [NeZero n]
    (q : QuaternionGroup n) (x : Metric.sphere (0 : E4) 1) :
    prismProjectedHopfCover
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3)
          (quaternionLeftHom (value n q)) x) =
      prismProjectedHopfCover x := by
  have haxis := value_normalizes_axisI n q
  have hbase := axisBase_leftAction (value n q) (s3Quat x) haxis
  have hact : s3Quat
      ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3)
        (quaternionLeftHom (value n q)) x : Metric.sphere (0 : E4) 1)) =
      (value n q : QH) * s3Quat x :=
    quaternionLeftHom_apply (value n q) (x : E4)
  change realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
            (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3)
              (quaternionLeftHom (value n q)) x))))).down =
    realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x)))).down
  apply realProjectivePlaneQuotientMap_eq_iff.mpr
  rcases hbase with hbase | hbase
  · left
    apply Subtype.ext
    rw [rotatedHopfVector, rotatedHopfVector, hact]
    exact hbase
  · right
    rw [rotatedHopfVector, rotatedHopfVector, hact]
    exact hbase

end DifferentialGeometry.Geometry.Thurston
