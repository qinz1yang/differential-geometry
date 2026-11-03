module

public import DifferentialGeometry.Topology.Manifold.BallChartAffine
public import DifferentialGeometry.Topology.Manifold.SphereIsometryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SphereCapFillingIsometry
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.DoublePunctured
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Even
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Convex.Contractible
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open ThreeManifold.ConnectedSum.SeamOrientation
open DifferentialGeometry.Topology.Manifold

abbrev StereographicBallChartOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev StereographicBallChartOrientation.E4 := EuclideanSpace ℝ (Fin 4)
abbrev StereographicBallChartOrientation.S3 := Metric.sphere (0 : StereographicBallChartOrientation.E4) 1
local instance instFactStereographicBallChartOrientation : Fact (Module.finrank ℝ StereographicBallChartOrientation.E4 = 3 + 1) := ⟨by simp⟩
local instance instNegStereographicBallChartOrientation : Neg standardThreeSphere.Carrier := inferInstanceAs (Neg StereographicBallChartOrientation.S3)

theorem exists_oriented_stereographic_ballChart (P : StereographicBallChartOrientation.S3) :
    ∃ A : StereographicBallChartOrientation.E3 ≃ₗᵢ[ℝ] StereographicBallChartOrientation.E3,
      (A = LinearIsometryEquiv.refl ℝ StereographicBallChartOrientation.E3 ∨ A = LinearIsometryEquiv.neg ℝ) ∧
      ∃ c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
        ∀ x, c.chart x = (SphereUnitFilling.sphereBallChart P).chart (A x) := by
  let A₁ : SphereUnitFilling.E3 ≃ₗᵢ[ℝ] SphereUnitFilling.E3 :=
    LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
  let oSph : SmoothOrientation (𝓡 3) SphereUnitFilling.S3 :=
    smoothOrientationOfManifoldOrientation (𝓡 3)
      (reindexManifoldOrientation (𝓡 3) csIdx standardThreeSphere.orientation)
  let oF : SmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) SphereUnitFilling.E3 :=
    pullbackSmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) (𝓡 3)
      (fun u => SphereUnitFilling.sphereChartPartialIso A₁ P u)
      (SphereUnitFilling.contMDiff_sphereChartPartialIso A₁ P)
      (SphereUnitFilling.bijective_mfderiv_sphereChartPartialIso A₁ P) oSph
  let oE : SmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) SphereUnitFilling.E3 :=
    euclideanSmoothOrientation SphereUnitFilling.E3 stdOrientationModel
  rcases smoothOrientation_eq_or_eq_neg 𝓘(ℝ, SphereUnitFilling.E3) oF oE 0 with hcase | hcase
  · have hle : oF = oE := Subtype.ext (funext hcase)
    exact ⟨A₁, Or.inl rfl, orientedBallChartOfPullbackSmoothOrientation A₁ P hle,
      fun _ => rfl⟩
  · let A₂ : SphereUnitFilling.E3 ≃ₗᵢ[ℝ] SphereUnitFilling.E3 :=
    (LinearIsometryEquiv.neg ℝ : SphereUnitFilling.E3 ≃ₗᵢ[ℝ] SphereUnitFilling.E3)
    have hmfA₂ : ∀ u : SphereUnitFilling.E3,
        mfderiv 𝓘(ℝ, SphereUnitFilling.E3) 𝓘(ℝ, SphereUnitFilling.E3)
          (fun u => A₂ u) u = A₂.toContinuousLinearEquiv.toContinuousLinearMap := by
      intro u
      exact ContinuousLinearMap.mfderiv_eq (𝕜 := ℝ)
        (f := (A₂ : SphereUnitFilling.E3 →L[ℝ] SphereUnitFilling.E3)) (x := u)
    have hA₂ : ContMDiff 𝓘(ℝ, SphereUnitFilling.E3) 𝓘(ℝ, SphereUnitFilling.E3) ∞
        (fun u => A₂ u) := A₂.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
    have hbA₂ : ∀ u, Bijective (mfderiv 𝓘(ℝ, SphereUnitFilling.E3)
        𝓘(ℝ, SphereUnitFilling.E3) (fun u => A₂ u) u) := by
      intro u
      rw [hmfA₂ u]
      exact A₂.toContinuousLinearEquiv.bijective
    have hneg : oF = euclideanSmoothOrientation SphereUnitFilling.E3 (-stdOrientationModel) := by
      have h1 : oF = negSmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) oE := by
        refine Subtype.ext (funext (fun x => ?_))
        rw [negSmoothOrientation_apply]
        exact hcase x
      exact h1.trans (negSmoothOrientation_euclideanSmoothOrientation stdOrientationModel)
    have hApull : pullbackSmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3)
        𝓘(ℝ, SphereUnitFilling.E3) (fun u => A₂ u) hA₂ hbA₂
        (euclideanSmoothOrientation SphereUnitFilling.E3 (-stdOrientationModel)) = oE := by
      refine Subtype.ext (funext (fun x => ?_))
      rw [pullbackSmoothOrientation_eq_iff]
      rw [euclideanSmoothOrientation_apply, euclideanSmoothOrientation_apply]
      have hD : differentialEquivOfBijective 𝓘(ℝ, SphereUnitFilling.E3)
          𝓘(ℝ, SphereUnitFilling.E3) (fun u => A₂ u) hbA₂ x
          = A₂.toContinuousLinearEquiv := by
        apply ContinuousLinearEquiv.ext
        funext v
        rw [differentialEquivOfBijective_apply, hmfA₂ x]
        rfl
      rw [hD]
      exact tangentOrientationEquiv_negLinearEquiv stdOrientationModel
    have h₂ : pullbackSmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) (𝓡 3)
        (fun u => SphereUnitFilling.sphereChartPartialIso A₂ P u)
        (SphereUnitFilling.contMDiff_sphereChartPartialIso A₂ P)
        (SphereUnitFilling.bijective_mfderiv_sphereChartPartialIso A₂ P) oSph = oE := by
      refine Subtype.ext (funext (fun x => ?_))
      have hcomp := pullbackSmoothOrientation_comp_apply 𝓘(ℝ, SphereUnitFilling.E3)
        𝓘(ℝ, SphereUnitFilling.E3) (𝓡 3) (fun u : SphereUnitFilling.E3 => A₂ u)
        (fun v : SphereUnitFilling.E3 => SphereUnitFilling.sphereChartPartialIso A₁ P v)
        hA₂ (SphereUnitFilling.contMDiff_sphereChartPartialIso A₁ P) hbA₂
        (SphereUnitFilling.bijective_mfderiv_sphereChartPartialIso A₁ P)
        (SphereUnitFilling.bijective_mfderiv_sphereChartPartialIso A₂ P) oSph x
      erw [hcomp]
      have hinner : pullbackSmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) (𝓡 3)
          (fun v : SphereUnitFilling.E3 => SphereUnitFilling.sphereChartPartialIso A₁ P v)
          (SphereUnitFilling.contMDiff_sphereChartPartialIso A₁ P)
          (SphereUnitFilling.bijective_mfderiv_sphereChartPartialIso A₁ P) oSph = oF := rfl
      rw [hinner, hneg, hApull]
    exact ⟨A₂, Or.inr rfl, orientedBallChartOfPullbackSmoothOrientation A₂ P h₂,
      fun _ => rfl⟩

theorem sphereAntipodalDiffeomorph_preserves_orientation_three :
    (sphereAntipodalDiffeomorph (E := StereographicBallChartOrientation.E4) (n := 3)).preservesOrientation
      standardThreeSphere.orientation standardThreeSphere.orientation := by
  have hdet : LinearMap.det
      ((LinearIsometryEquiv.neg ℝ : StereographicBallChartOrientation.E4 ≃ₗᵢ[ℝ] StereographicBallChartOrientation.E4).toLinearEquiv : StereographicBallChartOrientation.E4 →ₗ[ℝ] StereographicBallChartOrientation.E4) = 1 := by
    have hmap : ((LinearIsometryEquiv.neg ℝ : StereographicBallChartOrientation.E4 ≃ₗᵢ[ℝ] StereographicBallChartOrientation.E4).toLinearEquiv : StereographicBallChartOrientation.E4 →ₗ[ℝ] StereographicBallChartOrientation.E4) =
        (-1 : ℝ) • (LinearMap.id : StereographicBallChartOrientation.E4 →ₗ[ℝ] StereographicBallChartOrientation.E4) := by
      ext v
      simp
    rw [hmap, LinearMap.det_smul, LinearMap.det_id]
    norm_num
  have heq : sphereAntipodalDiffeomorph (E := StereographicBallChartOrientation.E4) (n := 3) =
      Geometry.sphereDiffeo (n := 3) (LinearIsometryEquiv.neg ℝ : StereographicBallChartOrientation.E4 ≃ₗᵢ[ℝ] StereographicBallChartOrientation.E4) := by
    ext x
    rfl
  rw [heq]
  exact Geometry.sphereDiffeo_preservesOrientation_of_det_eq_one _ hdet

def antipodalOrientedSphereBallChart
    (c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold) :
    OrientedBallChart standardThreeSphere.toClosedOrientedManifold where
  chart := compPartialDiffeomorph c.chart (sphereAntipodalDiffeomorph (E := StereographicBallChartOrientation.E4) (n := 3))
  closedBall_subset_source := c.closedBall_subset_source
  preserves_orientation := preservesOrientation_compPartialDiffeomorph c.chart
    standardThreeSphere.orientation standardThreeSphere.orientation
    (sphereAntipodalDiffeomorph (E := StereographicBallChartOrientation.E4) (n := 3))
    sphereAntipodalDiffeomorph_preserves_orientation_three c.preserves_orientation

theorem antipodalOrientedSphereBallChart_apply
    (c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold) (x : StereographicBallChartOrientation.E3) :
    (antipodalOrientedSphereBallChart c).chart x = -(c.chart x : StereographicBallChartOrientation.S3) := rfl

theorem exists_oriented_stereographic_small_ballCharts (P : StereographicBallChartOrientation.S3) :
    ∃ A : StereographicBallChartOrientation.E3 ≃ₗᵢ[ℝ] StereographicBallChartOrientation.E3,
      (A = LinearIsometryEquiv.refl ℝ StereographicBallChartOrientation.E3 ∨ A = LinearIsometryEquiv.neg ℝ) ∧
      ∃ c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
        (∀ x, c.chart x = (stereographicSmallBallChart P).chart (A x)) ∧
        (∀ x, d.chart x = (oppositeStereographicSmallBallChart P).chart (A x)) ∧
        (∀ x, d.chart x = -(c.chart x : StereographicBallChartOrientation.S3)) ∧
        Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2) := by
  obtain ⟨A, hA, c₀, hc₀⟩ := exists_oriented_stereographic_ballChart P
  let c := c₀.affine 0 (1 / 4) (by norm_num) (by norm_num)
  let d := antipodalOrientedSphereBallChart c
  have hc (x : StereographicBallChartOrientation.E3) : c.chart x = (stereographicSmallBallChart P).chart (A x) := by
    rw [show c.chart x = c₀.chart (0 + (1 / 4 : ℝ) • x) from rfl, zero_add, hc₀]
    change (SphereUnitFilling.sphereBallChart P).chart (A ((1 / 4 : ℝ) • x)) =
      (SphereUnitFilling.sphereBallChart P).chart ((1 / 4 : ℝ) • A x)
    rw [map_smul]
  have hd (x : StereographicBallChartOrientation.E3) : d.chart x = (oppositeStereographicSmallBallChart P).chart (A x) := by
    rw [show d.chart x = -(c.chart x : StereographicBallChartOrientation.S3) from rfl, hc, oppositeStereographicSmallBallChart_apply]
    rfl
  refine ⟨A, hA, c, d, hc, hd, fun _ => rfl, ?_⟩
  apply (stereographicSmallBallChart_disjoint P).mono
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨A x, ?_, (hc x).symm⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, A.norm_map] using hx
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨A x, ?_, (hd x).symm⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, A.norm_map] using hx

end DifferentialGeometry.Topology
