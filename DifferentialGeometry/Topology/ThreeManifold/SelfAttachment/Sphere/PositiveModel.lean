module

public import DifferentialGeometry.Topology.Manifold.ClosedOrientedPullback
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.AngularTransport
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.BallChartAffine
public import DifferentialGeometry.Topology.Manifold.SphereIsometryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SphereCapFillingIsometry
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.DoublePunctured
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.Interior
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Orientation
public import DifferentialGeometry.Topology.Manifold.OrientedBallChartOpenImage
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.RetainedChart
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.StandardModel

import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Nat.Even
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Convex.Contractible
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Data.Nat.Basic
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.IntermediateValue

@[expose] public section

section StereographicBallChartOrientation


set_option autoImplicit false
noncomputable section
open Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.ThreeManifold.ConnectedSum
open DifferentialGeometry.Topology.Manifold

abbrev ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4 := EuclideanSpace ℝ (Fin 4)
abbrev ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.S3 := Metric.sphere (0 : StereographicBallChartOrientation.E4) 1
local instance instNegStereographicBallChartOrientation : Neg standardThreeSphere.Carrier := inferInstanceAs (Neg ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.S3)

theorem exists_oriented_stereographic_ballChart (P : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.S3) :
    ∃ A : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3,
      (A = LinearIsometryEquiv.refl ℝ ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3 ∨ A = LinearIsometryEquiv.neg ℝ) ∧
      ∃ c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
        ∀ x, c.chart x = (SphereUnitFilling.sphereBallChart P).chart (A x) := by
  let A₁ : SphereUnitFilling.E3 ≃ₗᵢ[ℝ] SphereUnitFilling.E3 :=
    LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
  let oSph : SmoothOrientation (𝓡 3) SphereUnitFilling.S3 :=
    smoothOrientationOfManifoldOrientation (𝓡 3)
      (reindexManifoldOrientation (𝓡 3) csIdx standardThreeSphere.orientation)
  let oF : SmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) SphereUnitFilling.E3 :=
    pullbackSmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) (𝓡 3)
      (fun u => ThreeManifold.ConnectedSum.sphereChartPartialIso A₁ P u)
      (ThreeManifold.ConnectedSum.contMDiff_sphereChartPartialIso A₁ P)
      (ThreeManifold.ConnectedSum.bijective_mfderiv_sphereChartPartialIso A₁ P) oSph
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
        (fun u => ThreeManifold.ConnectedSum.sphereChartPartialIso A₂ P u)
        (ThreeManifold.ConnectedSum.contMDiff_sphereChartPartialIso A₂ P)
        (ThreeManifold.ConnectedSum.bijective_mfderiv_sphereChartPartialIso A₂ P) oSph = oE := by
      refine Subtype.ext (funext (fun x => ?_))
      have hcomp := pullbackSmoothOrientation_comp_apply 𝓘(ℝ, SphereUnitFilling.E3)
        𝓘(ℝ, SphereUnitFilling.E3) (𝓡 3) (fun u : SphereUnitFilling.E3 => A₂ u)
        (fun v : SphereUnitFilling.E3 => ThreeManifold.ConnectedSum.sphereChartPartialIso A₁ P v)
        hA₂ (ThreeManifold.ConnectedSum.contMDiff_sphereChartPartialIso A₁ P) hbA₂
        (ThreeManifold.ConnectedSum.bijective_mfderiv_sphereChartPartialIso A₁ P)
        (ThreeManifold.ConnectedSum.bijective_mfderiv_sphereChartPartialIso A₂ P) oSph x
      erw [hcomp]
      have hinner : pullbackSmoothOrientation 𝓘(ℝ, SphereUnitFilling.E3) (𝓡 3)
          (fun v : SphereUnitFilling.E3 => ThreeManifold.ConnectedSum.sphereChartPartialIso A₁ P v)
          (ThreeManifold.ConnectedSum.contMDiff_sphereChartPartialIso A₁ P)
          (ThreeManifold.ConnectedSum.bijective_mfderiv_sphereChartPartialIso A₁ P) oSph = oF := rfl
      rw [hinner, hneg, hApull]
    exact ⟨A₂, Or.inr rfl, orientedBallChartOfPullbackSmoothOrientation A₂ P h₂,
      fun _ => rfl⟩

theorem sphereAntipodalDiffeomorph_preserves_orientation_three :
    (sphereAntipodalDiffeomorph (E := ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) (n := 3)).preservesOrientation
      standardThreeSphere.orientation standardThreeSphere.orientation := by
  have hdet : LinearMap.det
      ((LinearIsometryEquiv.neg ℝ : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4).toLinearEquiv : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4 →ₗ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) = 1 := by
    have hmap : ((LinearIsometryEquiv.neg ℝ : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4).toLinearEquiv : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4 →ₗ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) =
        (-1 : ℝ) • (LinearMap.id : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4 →ₗ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) := by
      ext v
      simp
    rw [hmap, LinearMap.det_smul, LinearMap.det_id]
    norm_num
  have heq : sphereAntipodalDiffeomorph (E := ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) (n := 3) =
      SphereOrthogonalAction.sphereDiffeo (n := 3) (LinearIsometryEquiv.neg ℝ : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) := by
    ext x
    rfl
  rw [heq]
  exact DifferentialGeometry.Topology.Manifold.sphereDiffeo_preservesOrientation_of_det_eq_one _ hdet

def antipodalOrientedSphereBallChart
    (c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold) :
    OrientedBallChart standardThreeSphere.toClosedOrientedManifold where
  chart := compPartialDiffeomorph c.chart (sphereAntipodalDiffeomorph (E := ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) (n := 3))
  closedBall_subset_source := c.closedBall_subset_source
  preserves_orientation := preservesOrientation_compPartialDiffeomorph c.chart
    standardThreeSphere.orientation standardThreeSphere.orientation
    (sphereAntipodalDiffeomorph (E := ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E4) (n := 3))
    sphereAntipodalDiffeomorph_preserves_orientation_three c.preserves_orientation

theorem antipodalOrientedSphereBallChart_apply
    (c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold) (x : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3) :
    (antipodalOrientedSphereBallChart c).chart x = -(c.chart x : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.S3) := rfl

theorem exists_oriented_stereographic_small_ballCharts (P : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.S3) :
    ∃ A : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3,
      (A = LinearIsometryEquiv.refl ℝ ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3 ∨ A = LinearIsometryEquiv.neg ℝ) ∧
      ∃ c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
        (∀ x, c.chart x = (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart (A x)) ∧
        (∀ x, d.chart x = (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart (A x)) ∧
        (∀ x, d.chart x = -(c.chart x : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.S3)) ∧
        Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2) := by
  obtain ⟨A, hA, c₀, hc₀⟩ := exists_oriented_stereographic_ballChart P
  let c := c₀.affine 0 (1 / 4) (by norm_num) (by norm_num)
  let d := antipodalOrientedSphereBallChart c
  have hc (x : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3) : c.chart x = (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart (A x) := by
    rw [show c.chart x = c₀.chart (0 + (1 / 4 : ℝ) • x) from rfl, zero_add, hc₀]
    change (SphereUnitFilling.sphereBallChart P).chart (A ((1 / 4 : ℝ) • x)) =
      (SphereUnitFilling.sphereBallChart P).chart ((1 / 4 : ℝ) • A x)
    rw [map_smul]
  have hd (x : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.E3) : d.chart x = (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart (A x) := by
    rw [show d.chart x = -(c.chart x : ThreeManifold.SelfAttachment.Sphere.PositiveModel.StereographicBallChartOrientation.S3) from rfl, hc, ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart_apply]
    rfl
  refine ⟨A, hA, c, d, hc, hd, fun _ => rfl, ?_⟩
  apply (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P).mono
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨A x, ?_, (hc x).symm⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, A.norm_map] using hx
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨A x, ?_, (hd x).symm⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, A.norm_map] using hx

end DifferentialGeometry.Topology

end

end StereographicBallChartOrientation

section Orientation


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

abbrev Orientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Orientation.E4 := EuclideanSpace ℝ (Fin 4)
abbrev Orientation.S2 := Metric.sphere (0 : Orientation.E3) 1
abbrev Orientation.S3 := Metric.sphere (0 : Orientation.E4) 1
abbrev Orientation.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable (P : Orientation.S3) (a : Orientation.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Orientation.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)

theorem connectedSpace_sphereDoublePuncturedInteriorImage :
    ConnectedSpace (sphereDoublePuncturedInteriorImage P D hI) := by
  let _ : ConnectedSpace Orientation.S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : Orientation.E3) (by norm_num))
  have hc : IsConnected (univ ×ˢ Ioo (0 : ℝ) 1 : Set (Orientation.S2 × ℝ)) :=
    isConnected_univ.prod (isConnected_Ioo zero_lt_one)
  let _ : ConnectedSpace SelfAttachment.Interior := isConnected_iff_connectedSpace.mp hc
  exact (sphereDoublePuncturedInteriorDiffeomorph P D hI).toHomeomorph.connectedSpace_iff.mp inferInstance

theorem exists_sphereSelfAttachment_orientation_extending_core
    (hJ : ContMDiff Orientation.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff Orientation.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))
    (o : DifferentialGeometry.Topology.Manifold.SmoothOrientation (𝓡 3) Orientation.S3) :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    let _ := sphereSelfAttachment_isManifold P a D hI h0 h1 J hJtarget
    let hc : IsLocalDiffeomorph (𝓡 3) Orientation.CollarModel ∞ (sphereSelfAttachmentCoreMap P a D hI) :=
      sphereSelfAttachmentCoreMap_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
    ∃ O : DifferentialGeometry.Topology.Manifold.SmoothOrientation Orientation.CollarModel (SphereSelfAttachment P a),
      ∀ x : sphereDoublePuncturedInteriorImage P D hI,
        DifferentialGeometry.Topology.Manifold.tangentOrientationEquiv
          (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.val x.val) =
          O.val (sphereSelfAttachmentCoreMap P a D hI x) := by
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  let _ := sphereSelfAttachment_isManifold P a D hI h0 h1 J hJtarget
  let _ := connectedSpace_sphereDoublePuncturedInteriorImage P D hI
  let F : Diffeomorph Orientation.CollarModel ((𝓡 2).prod (𝓡 1)) (SphereSelfAttachment P a) SphereTwoTimesCircle ∞ :=
    sphereSelfAttachmentDiffeomorphSphereTwoTimesCircle P a D hI h0 h1 J hJtarget
  let OF := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation Orientation.CollarModel ((𝓡 2).prod (𝓡 1)) F F.contMDiff
    (fun x => (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) sphereTwoTimesCircleSmoothOrientation
  let hc : IsLocalDiffeomorph (𝓡 3) Orientation.CollarModel ∞ (sphereSelfAttachmentCoreMap P a D hI) :=
    sphereSelfAttachmentCoreMap_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
  let hbij : ∀ x, Bijective (mfderiv (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) x) := by
    intro x
    exact (hc.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let Oc := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI)
    hc.contMDiff hbij OF
  let oU := DifferentialGeometry.Topology.Manifold.restrictSmoothOrientation (𝓡 3) (sphereDoublePuncturedInteriorImage P D hI) o
  have heq (x : sphereDoublePuncturedInteriorImage P D hI) :
      (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) hbij x).toLinearEquiv =
        (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) hbij x v =
      (hc.mfderivToContinuousLinearEquiv (by simp) x) v
    exact (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective_apply (𝓡 3) Orientation.CollarModel
      (sphereSelfAttachmentCoreMap P a D hI) hbij x v).trans rfl
  obtain ⟨x₀⟩ : Nonempty (sphereDoublePuncturedInteriorImage P D hI) := inferInstance
  rcases DifferentialGeometry.Topology.Manifold.smoothOrientation_eq_or_eq_neg (𝓡 3) Oc oU x₀ with hpos | hneg
  · refine ⟨OF, ?_⟩
    intro x
    have h := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation_eq_iff (𝓡 3) Orientation.CollarModel
      (sphereSelfAttachmentCoreMap P a D hI) hc.contMDiff hbij OF oU x |>.mp (hpos x)
    rw [heq] at h
    exact h
  · refine ⟨DifferentialGeometry.Topology.Manifold.negSmoothOrientation Orientation.CollarModel OF, ?_⟩
    intro x
    have h := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation_pushforward (𝓡 3) Orientation.CollarModel
      (sphereSelfAttachmentCoreMap P a D hI) hc.contMDiff hbij OF x
    change DifferentialGeometry.Topology.Manifold.tangentOrientationEquiv
      (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) hbij x).toLinearEquiv
      (Oc.val x) = OF.val (sphereSelfAttachmentCoreMap P a D hI x) at h
    rw [heq, hneg x] at h
    have he := DifferentialGeometry.Topology.Manifold.tangentOrientationEquiv_neg
      (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oU.val x)
    have h' := he.symm.trans h
    have hn := congrArg Neg.neg h'
    have hn' := (neg_neg _).symm.trans hn
    exact hn'

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

end

end Orientation

section OrientedRetainedChart


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

abbrev PositiveModel.OrientedRetainedChart.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PositiveModel.OrientedRetainedChart.E4 := EuclideanSpace ℝ (Fin 4)
abbrev PositiveModel.OrientedRetainedChart.S2 := Metric.sphere (0 : OrientedRetainedChart.E3) 1
abbrev PositiveModel.OrientedRetainedChart.S3 := Metric.sphere (0 : OrientedRetainedChart.E4) 1
abbrev PositiveModel.OrientedRetainedChart.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable (P : PositiveModel.OrientedRetainedChart.S3) (a : PositiveModel.OrientedRetainedChart.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ PositiveModel.OrientedRetainedChart.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)
  (hJ : ContMDiff PositiveModel.OrientedRetainedChart.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
  (hJi : ContMDiff PositiveModel.OrientedRetainedChart.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))

theorem exists_sphereProduct_orientation_correction :
    ∃ r : sphereTwoTimesCircleLift.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereTwoTimesCircleLift.Carrier,
      ∀ x : sphereDoublePuncturedInteriorImage P D hI,
        Orientation.map (Fin 3)
          ((DifferentialGeometry.isLocalDiffeomorph_comp r.isLocalDiffeomorph
            (sphereSelfAttachmentCoreToSphereProduct_isLocalDiffeomorph
              P a D hI h0 h1 J hJtarget hJ hJi)).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
          (standardThreeSphere.orientation.orientation x.val) = sphereTwoTimesCircleLift.orientation.orientation
            (r (sphereSelfAttachmentCoreToSphereProduct P a D hI h0 h1 J hJtarget x)) := by
  let f := sphereSelfAttachmentCoreToSphereProduct P a D hI h0 h1 J hJtarget
  let hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
    sphereSelfAttachmentCoreToSphereProduct_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
  let _ := connectedSpace_sphereDoublePuncturedInteriorImage P D hI
  let o := standardThreeSphere.orientation.restrictOpen (sphereDoublePuncturedInteriorImage P D hI)
  rcases DifferentialGeometry.Topology.Manifold.localDiffeomorph_orientation_dichotomy f hf
    (sphereSelfAttachmentCoreToSphereProduct_injective P a D hI h0 h1 J hJtarget) o
    sphereTwoTimesCircleLift.orientation with hp | hn
  · refine ⟨Diffeomorph.refl (𝓡 3) sphereTwoTimesCircleLift.Carrier ∞, ?_⟩
    exact DifferentialGeometry.Topology.Manifold.localDiffeomorph_orientation_comp f hf o _ _ hp _
      (Diffeomorph.preservesOrientation_refl sphereTwoTimesCircleLift.orientation)
  · obtain ⟨r, hr⟩ := DifferentialGeometry.Topology.Manifold.exists_orientationReversing_sphereTwoTimesCircleLift
    refine ⟨r, ?_⟩
    exact DifferentialGeometry.Topology.Manifold.localDiffeomorph_orientation_comp f hf o sphereTwoTimesCircleLift.orientation.opposite
      sphereTwoTimesCircleLift.orientation hn r hr

include hJ hJi in
theorem exists_orientedBallChart_sphereProduct_of_retained_chart :
    ∃ r : sphereTwoTimesCircleLift.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereTwoTimesCircleLift.Carrier,
      ∀ c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
      (∀ x ∈ Metric.closedBall (0 : PositiveModel.OrientedRetainedChart.E3) 2,
        c.chart x ∉ (stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
          (oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1) →
      ∃ c' : OrientedBallChart sphereTwoTimesCircleLift.toClosedOrientedManifold,
        ∀ x ∈ Metric.closedBall (0 : PositiveModel.OrientedRetainedChart.E3) 2,
          ∃ hx : c.chart x ∈ sphereDoublePuncturedInteriorImage P D hI,
            c'.chart x = r (sphereSelfAttachmentCoreToSphereProduct P a D hI h0 h1 J hJtarget ⟨c.chart x, hx⟩) := by
  obtain ⟨r, hr⟩ := exists_sphereProduct_orientation_correction P a D hI h0 h1 J hJtarget hJ hJi
  refine ⟨r, ?_⟩
  intro c havoid
  have hU : ∀ x ∈ Metric.closedBall (0 : PositiveModel.OrientedRetainedChart.E3) 2, c.chart x ∈ sphereDoublePuncturedInteriorImage P D hI := by
    intro x hx
    change c.chart x ∈ (sphereDoublePuncturedInteriorImage P D hI : Set PositiveModel.OrientedRetainedChart.S3)
    rw [sphereDoublePuncturedInteriorImage_eq P D hI h0 h1]
    exact havoid x hx
  let f := sphereSelfAttachmentCoreToSphereProduct P a D hI h0 h1 J hJtarget
  let hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
    sphereSelfAttachmentCoreToSphereProduct_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (r ∘ f) :=
    DifferentialGeometry.isLocalDiffeomorph_comp r.isLocalDiffeomorph hf
  obtain ⟨c', hc'⟩ := c.exists_orientedBallChart_of_open_embedding
    (sphereDoublePuncturedInteriorImage P D hI) (r ∘ f) hg
    (r.injective.comp (sphereSelfAttachmentCoreToSphereProduct_injective P a D hI h0 h1 J hJtarget)) hr hU
  exact ⟨c', fun x hx => ⟨hU x hx, hc' x hx⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

end

end OrientedRetainedChart

section Oriented


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

abbrev PositiveModel.Oriented.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PositiveModel.Oriented.E4 := EuclideanSpace ℝ (Fin 4)
abbrev PositiveModel.Oriented.S2 := Metric.sphere (0 : Oriented.E3) 1
abbrev PositiveModel.Oriented.S3 := Metric.sphere (0 : Oriented.E4) 1
abbrev PositiveModel.Oriented.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

private theorem exists_orientation_diffeomorph_pullback {M N : Type*}
    [TopologicalSpace M] [ChartedSpace PositiveModel.Oriented.E3 M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace PositiveModel.Oriented.E3 N] [IsManifold (𝓡 3) ∞ N]
    (F : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (oN : ManifoldOrientation (𝓡 3) N 3) :
    ∃ oM : ManifoldOrientation (𝓡 3) M 3, F.preservesOrientation oM oN := by
  let so := DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation (𝓡 3)
    (DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.reindexManifoldOrientation (𝓡 3) (finCongr oN.dimension_eq.symm) oN)
  let hbij : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) F x) :=
    fun x => (F.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let po := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation (𝓡 3) (𝓡 3) F F.contMDiff hbij so
  obtain ⟨O, hO⟩ := DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 3) po
  let oM := DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.reindexManifoldOrientation (𝓡 3) (finCongr (by simp : Module.finrank ℝ PositiveModel.Oriented.E3 = 3)) O
  refine ⟨oM, ?_⟩
  apply DifferentialGeometry.Topology.Manifold.Diffeomorph.preservesOrientation_of_pullbackSmoothOrientation F F.contMDiff hbij so oM oN
  · intro y
    rfl
  · intro x
    change Orientation.reindex ℝ PositiveModel.Oriented.E3 _ (O.orientation x) = _
    rw [hO]

variable (P : PositiveModel.Oriented.S3) (a : PositiveModel.Oriented.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ PositiveModel.Oriented.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)
  (hJ : ContMDiff PositiveModel.Oriented.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
  (hJi : ContMDiff PositiveModel.Oriented.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))

theorem exists_sphereSelfAttachment_oriented_diffeomorph :
    let _ := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
    let _ := sphereSelfAttachmentStandard_isManifold P a D hI h0 h1 J hJtarget
    let hc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (sphereSelfAttachmentCoreMap P a D hI) :=
      sphereSelfAttachmentStandard_core_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
    ∃ r : sphereTwoTimesCircleLift.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereTwoTimesCircleLift.Carrier,
    ∃ O : ManifoldOrientation (𝓡 3) (SphereSelfAttachment P a) 3,
      (∀ x, Orientation.map (Fin 3) (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (standardThreeSphere.orientation.orientation x.val) = O.orientation (sphereSelfAttachmentCoreMap P a D hI x)) ∧
      ∃ F : SphereSelfAttachment P a ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereTwoTimesCircleLift.Carrier,
        F.preservesOrientation O sphereTwoTimesCircleLift.orientation ∧
        (∀ q, F q = r (sphereSelfAttachmentStandardHomeomorph P a D hI h0 h1 J hJtarget q)) ∧
        ∀ c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
          (∀ x ∈ Metric.closedBall (0 : PositiveModel.Oriented.E3) 2,
            c.chart x ∉ (stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
              (oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1) →
          ∃ c' : OrientedBallChart sphereTwoTimesCircleLift.toClosedOrientedManifold,
            ∀ x ∈ Metric.closedBall (0 : PositiveModel.Oriented.E3) 2,
              ∃ hx : c.chart x ∈ sphereDoublePuncturedInteriorImage P D hI,
                c'.chart x = F (sphereSelfAttachmentCoreMap P a D hI ⟨c.chart x, hx⟩) := by
  let _ := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
  let _ := sphereSelfAttachmentStandard_isManifold P a D hI h0 h1 J hJtarget
  let hc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (sphereSelfAttachmentCoreMap P a D hI) :=
    sphereSelfAttachmentStandard_core_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
  obtain ⟨r, hr⟩ := exists_sphereProduct_orientation_correction P a D hI h0 h1 J hJtarget hJ hJi
  let G : SphereSelfAttachment P a ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereTwoTimesCircleLift.Carrier :=
    sphereSelfAttachmentStandardDiffeomorph P a D hI h0 h1 J hJtarget
  let F := G.trans r
  obtain ⟨O, hF⟩ := exists_orientation_diffeomorph_pullback F sphereTwoTimesCircleLift.orientation
  have hcore : ∀ x, Orientation.map (Fin 3) (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (standardThreeSphere.orientation.orientation x.val) = O.orientation (sphereSelfAttachmentCoreMap P a D hI x) := by
    intro x
    let L := (F.mfderivToContinuousLinearEquiv (by simp) (sphereSelfAttachmentCoreMap P a D hI x)).toLinearEquiv
    apply (Orientation.map (Fin 3) L).injective
    rw [show Orientation.map (Fin 3) L (O.orientation (sphereSelfAttachmentCoreMap P a D hI x)) =
      sphereTwoTimesCircleLift.orientation.orientation (F (sphereSelfAttachmentCoreMap P a D hI x)) from hF _]
    have h := hr x
    have heq : ((DifferentialGeometry.isLocalDiffeomorph_comp r.isLocalDiffeomorph
        (sphereSelfAttachmentCoreToSphereProduct_isLocalDiffeomorph
          P a D hI h0 h1 J hJtarget hJ hJi)).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
        (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.trans L := by
      apply LinearEquiv.ext
      intro v
      change mfderiv (𝓡 3) (𝓡 3)
        (r ∘ sphereSelfAttachmentCoreToSphereProduct P a D hI h0 h1 J hJtarget) x v =
        mfderiv (𝓡 3) (𝓡 3) F (sphereSelfAttachmentCoreMap P a D hI x)
          (mfderiv (𝓡 3) (𝓡 3) (sphereSelfAttachmentCoreMap P a D hI) x v)
      have he : r ∘ sphereSelfAttachmentCoreToSphereProduct P a D hI h0 h1 J hJtarget =
          F ∘ sphereSelfAttachmentCoreMap P a D hI := rfl
      rw [he]
      exact mfderiv_comp_apply x (F.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _) v
    rw [heq] at h
    erw [← DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between] at h
    exact h
  refine ⟨r, O, hcore, F, hF, fun _ => rfl, ?_⟩
  intro c havoid
  have hU : ∀ x ∈ Metric.closedBall (0 : PositiveModel.Oriented.E3) 2, c.chart x ∈ sphereDoublePuncturedInteriorImage P D hI := by
    intro x hx
    change c.chart x ∈ (sphereDoublePuncturedInteriorImage P D hI : Set PositiveModel.Oriented.S3)
    rw [sphereDoublePuncturedInteriorImage_eq P D hI h0 h1]
    exact havoid x hx
  let f := sphereSelfAttachmentCoreToSphereProduct P a D hI h0 h1 J hJtarget
  let hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
    sphereSelfAttachmentCoreToSphereProduct_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (r ∘ f) :=
    DifferentialGeometry.isLocalDiffeomorph_comp r.isLocalDiffeomorph hf
  obtain ⟨c', hc'⟩ := c.exists_orientedBallChart_of_open_embedding
    (sphereDoublePuncturedInteriorImage P D hI) (r ∘ f) hg
    (r.injective.comp (sphereSelfAttachmentCoreToSphereProduct_injective P a D hI h0 h1 J hJtarget)) hr hU
  exact ⟨c', fun x hx => ⟨hU x hx, hc' x hx⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

end

end Oriented

section Antipodal


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

abbrev PositiveModel.Antipodal.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PositiveModel.Antipodal.E4 := EuclideanSpace ℝ (Fin 4)
abbrev PositiveModel.Antipodal.S2 := Metric.sphere (0 : Antipodal.E3) 1
abbrev PositiveModel.Antipodal.S3 := Metric.sphere (0 : Antipodal.E4) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ, ℝ)

abbrev antipodalAttachment : PositiveModel.Antipodal.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ PositiveModel.Antipodal.S2 :=
  DifferentialGeometry.Topology.Manifold.sphereAntipodalDiffeomorph (E := PositiveModel.Antipodal.E3) (n := 2)

theorem sphereSelfAttachmentMonodromy_antipodal :
    sphereSelfAttachmentMonodromy antipodalAttachment = Diffeomorph.refl (𝓡 2) PositiveModel.Antipodal.S2 ∞ := by
  apply Diffeomorph.ext
  intro z
  exact neg_neg z

theorem sphereMappingTorusIsotopyRefl_target :
    sphereMappingTorusIsotopyRefl.target = sphereSelfAttachmentMonodromy antipodalAttachment :=
  sphereSelfAttachmentMonodromy_antipodal.symm

variable (P : PositiveModel.Antipodal.S3) (a : PositiveModel.Antipodal.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ PositiveModel.Antipodal.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)

def sphereSelfAttachmentManifold
    (O : let _ := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
      ManifoldOrientation (𝓡 3) (SphereSelfAttachment P a) 3) : ConnectedClosedOrientedManifold 3 := by
  let _ := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
  let H := sphereSelfAttachmentStandardHomeomorph P a D hI h0 h1 J hJtarget
  exact
    { Carrier := SphereSelfAttachment P a
      topology := inferInstance
      charts := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
      smooth := sphereSelfAttachmentStandard_isManifold P a D hI h0 h1 J hJtarget
      hausdorff := inferInstance
      compact := inferInstance
      orientation := O
      connected := H.connectedSpace_iff.mpr inferInstance }

omit a D hI h0 h1 J hJtarget in
theorem exists_antipodalSelfAttachment_oriented_model :
    ∃ (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
      (h0 : D 0 = 0) (h1 : D 1 = 1),
      (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15) ∧
      (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15) ∧
      let _ := sphereSelfAttachmentStandardCharts P antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
      let hc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (sphereSelfAttachmentCoreMap P antipodalAttachment D hI) :=
        sphereSelfAttachmentStandard_core_isLocalDiffeomorph P antipodalAttachment D hI h0 h1
          sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target contMDiff_fst contMDiff_fst
      ∃ O : ManifoldOrientation (𝓡 3) (SphereSelfAttachment P antipodalAttachment) 3,
        (∀ x, Orientation.map (Fin 3) (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
          (standardThreeSphere.orientation.orientation x.val) =
          O.orientation (sphereSelfAttachmentCoreMap P antipodalAttachment D hI x)) ∧
        ∃ F : ClosedOrientedManifold.OrientedDiffeomorph
          (sphereSelfAttachmentManifold P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
            sphereMappingTorusIsotopyRefl_target O).toClosedOrientedManifold sphereTwoTimesCircleLift.toClosedOrientedManifold,
          ∀ c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
            (∀ x ∈ Metric.closedBall (0 : PositiveModel.Antipodal.E3) 2,
              c.chart x ∉ (stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
                (oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1) →
            ∃ c' : OrientedBallChart sphereTwoTimesCircleLift.toClosedOrientedManifold,
              ∀ x ∈ Metric.closedBall (0 : PositiveModel.Antipodal.E3) 2,
                ∃ hx : c.chart x ∈ sphereDoublePuncturedInteriorImage P D hI,
                  c'.chart x = F.val (sphereSelfAttachmentCoreMap P antipodalAttachment D hI ⟨c.chart x, hx⟩) := by
  obtain ⟨D, _, hI, hlow, hupp⟩ := exists_stereographic_cylinder_reparametrization
  have h0 : D 0 = 0 := by simpa using hlow.self_of_nhds
  have h1 : D 1 = 1 := by
    have h := hupp.self_of_nhds
    norm_num at h
    exact h
  refine ⟨D, hI, h0, h1, hlow, hupp, ?_⟩
  let _ := sphereSelfAttachmentStandardCharts P antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
  obtain ⟨_, O, hcore, F, hF, _, hmark⟩ := exists_sphereSelfAttachment_oriented_diffeomorph
    P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
    contMDiff_fst contMDiff_fst
  exact ⟨O, hcore, ⟨F, hF⟩, hmark⟩

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

end

end Antipodal


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold

abbrev ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ThreeManifold.SelfAttachment.Sphere.PositiveModel.E4 := EuclideanSpace ℝ (Fin 4)
abbrev ThreeManifold.SelfAttachment.Sphere.PositiveModel.S2 := Metric.sphere (0 : PositiveModel.E3) 1
abbrev ThreeManifold.SelfAttachment.Sphere.PositiveModel.S3 := Metric.sphere (0 : PositiveModel.E4) 1

theorem chart_closedBall_image_of_common_isometry
    (B : ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3) (c c' : BallChart 3 (𝓡 3) ThreeManifold.SelfAttachment.Sphere.PositiveModel.S3)
    (h : ∀ x, c'.chart x = c.chart (B x)) :
    c'.chart '' Metric.closedBall 0 1 = c.chart '' Metric.closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨B x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.norm_map] using hx, (h x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨B.symm x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.symm.norm_map] using hx, ?_⟩
    rw [h, B.apply_symm_apply]

theorem sphereIsometry_comm_antipodal (B : ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3) (z : ThreeManifold.SelfAttachment.Sphere.PositiveModel.S2) :
    SphereOrthogonalAction.sphereDiffeo (n := 2) B (ThreeManifold.SelfAttachment.Sphere.antipodalAttachment z) =
      ThreeManifold.SelfAttachment.Sphere.antipodalAttachment (SphereOrthogonalAction.sphereDiffeo (n := 2) B z) := by
  apply Subtype.ext
  exact map_neg B z.val

def positiveSphereAttachmentHomeomorph (P : ThreeManifold.SelfAttachment.Sphere.PositiveModel.S3)
    (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
    (B : ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3)
    (hc : ∀ x, c.chart x = (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart (B x))
    (hd : ∀ x, d.chart x = (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart (B x)) :
    ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph ≃ₜ
      ThreeManifold.SelfAttachment.Sphere.SphereSelfAttachment P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment :=
  ThreeManifold.SelfAttachment.homeomorphOfAngularTransport (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P)
    (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) c.toBallChart d.toBallChart
    (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart_disjoint P) hcd B (fun x _ => hc x) (fun x _ => hd x)
    ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph (sphereIsometry_comm_antipodal B)

theorem exists_positive_sphere_selfAttachment_model (P : ThreeManifold.SelfAttachment.Sphere.PositiveModel.S3) :
    ∃ (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
      (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)),
      ∃ (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
        (h0 : D 0 = 0) (h1 : D 1 = 1),
      ∃ B : ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3 ≃ₗᵢ[ℝ] ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3,
      ∃ hc : ∀ x, c.chart x = (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart (B x),
      ∃ hd : ∀ x, d.chart x = (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart (B x),
      let _ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentStandardCharts P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target
      ∃ O : ManifoldOrientation (𝓡 3) (ThreeManifold.SelfAttachment.Sphere.SphereSelfAttachment P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment) 3,
      let Q := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentManifold P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
        ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target O
      let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
      ∃ F : ClosedOrientedManifold.OrientedDiffeomorph (Q.pullback H).toClosedOrientedManifold
        sphereTwoTimesCircleLift.toClosedOrientedManifold,
        ∀ e : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
          (∀ x ∈ Metric.closedBall (0 : ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3) 2,
            e.chart x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1) →
          ∃ e' : OrientedBallChart sphereTwoTimesCircleLift.toClosedOrientedManifold,
            ∀ x ∈ Metric.closedBall (0 : ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3) 2,
              ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
                e'.chart x = F.val (ThreeManifold.SelfAttachment.Defs.coreInclusion c.toBallChart d.toBallChart hcd
                  ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph ⟨e.chart x, hx⟩) := by
  obtain ⟨B, _, c, d, hc, hd, _, hcd⟩ := exists_oriented_stereographic_small_ballCharts P
  obtain ⟨D, hI, h0, h1, _, _, O, _, F₀, hmark⟩ := ThreeManifold.SelfAttachment.Sphere.exists_antipodalSelfAttachment_oriented_model P
  refine ⟨c, d, hcd, D, hI, h0, h1, B, hc, hd, O, ?_⟩
  let Q := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentManifold P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
    ThreeManifold.SelfAttachment.Sphere.sphereMappingTorusIsotopyRefl_target O
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let F := (Q.pullbackOrientedDiffeomorph H).trans F₀
  refine ⟨F, ?_⟩
  intro e he
  have heRaw : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.SelfAttachment.Sphere.PositiveModel.E3) 2,
      e.chart x ∉ (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
        (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1 := by
    intro x hx
    rw [← chart_closedBall_image_of_common_isometry B (ThreeManifold.SelfAttachment.Sphere.stereographicSmallBallChart P) c.toBallChart hc,
      ← chart_closedBall_image_of_common_isometry B (ThreeManifold.SelfAttachment.Sphere.oppositeStereographicSmallBallChart P) d.toBallChart hd]
    exact he x hx
  obtain ⟨e', he'⟩ := hmark e heRaw
  refine ⟨e', ?_⟩
  intro x hx
  obtain ⟨hcore, hval⟩ := he' x hx
  have hxK : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ := by
    rintro (h | h)
    · exact he x hx (Or.inl (Set.image_mono Metric.ball_subset_closedBall h))
    · exact he x hx (Or.inr (Set.image_mono Metric.ball_subset_closedBall h))
  refine ⟨hxK, hval.trans ?_⟩
  change F₀.val (ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentCoreMap P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI ⟨e.chart x, hcore⟩) =
    F₀.val (H (ThreeManifold.SelfAttachment.Defs.coreInclusion c.toBallChart d.toBallChart hcd
      ThreeManifold.SelfAttachment.Sphere.antipodalAttachment.toHomeomorph ⟨e.chart x, hxK⟩))
  apply congrArg F₀.val
  obtain ⟨hraw, hmap⟩ := ThreeManifold.SelfAttachment.Sphere.sphereSelfAttachmentCoreMap_eq P ThreeManifold.SelfAttachment.Sphere.antipodalAttachment D hI ⟨e.chart x, hcore⟩
  rw [hmap]
  rfl

end DifferentialGeometry.Topology
