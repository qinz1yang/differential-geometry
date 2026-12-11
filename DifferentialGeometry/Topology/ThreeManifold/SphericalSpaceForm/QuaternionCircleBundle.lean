module

public import Mathlib.Topology.Bases
public import Mathlib.Tactic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismHopfInvariance
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismQuotientAction
public import DifferentialGeometry.Topology.Ehresmann.CircleBundleTrivialization
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Quaternion
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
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
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

attribute [local instance] uliftChartedSpace isManifold_ulift finrank_real_complex_fact'
attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

namespace DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local instance sphereCarrierCharts :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) SphereCarrier :=
  standardThreeSphereLift.charts

local instance sphereCarrierSmooth : IsManifold (𝓡 3) ∞ SphereCarrier :=
  standardThreeSphereLift.smooth

local instance projectivePlaneSecondCountable :
    SecondCountableTopology RealProjectivePlane :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    realProjectivePlaneQuotientMap_isOpenQuotientMap

noncomputable abbrev realProjectivePlaneSurface : Geometrization.GraphPresentation.CompactSurface.{0} where
  kind := .closed
  Carrier := RealProjectivePlane
  topology := inferInstance
  charts := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  compact := inferInstance
  secondCountable := inferInstance
  connected := inferInstance

local instance projectivePlaneSurfaceChartedSpace :
    ChartedSpace (Geometrization.GraphPresentation.SurfaceModel.Space realProjectivePlaneSurface.kind)
      RealProjectivePlane := realProjectivePlaneSurface.charts

local instance projectivePlaneSurfaceManifold :
    IsManifold (Geometrization.GraphPresentation.SurfaceModel.model realProjectivePlaneSurface.kind) ∞
      RealProjectivePlane := realProjectivePlaneSurface.smooth

local instance projectivePlaneSurfaceBoundaryless :
    (Geometrization.GraphPresentation.SurfaceModel.model realProjectivePlaneSurface.kind).Boundaryless := by
  change (𝓡 2).Boundaryless
  infer_instance

local instance projectivePlaneProductChartedSpace
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    ChartedSpace
      (ModelProd (Geometrization.GraphPresentation.SurfaceModel.Space realProjectivePlaneSurface.kind)
        (EuclideanSpace ℝ (Fin 1))) (Q × Circle) := by
  change ChartedSpace
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
    (Q × Circle)
  infer_instance

theorem hopfMap_mfderiv_surjective (x : SphereCarrier.{0}) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2) hopfMap x) := by
  let b : SphereTwoLift.{0} := hopfMap x
  by_cases hb : sphereTwoHeight b = -1
  · have hb' : sphereTwoHeight b ≠ 1 := by rw [hb]; norm_num
    let w : Circle := unitOf (sphereSecond x)
    let q : hopfLower.{0} := ⟨b, hb'⟩
    let s : hopfLower.{0} → SphereCarrier.{0} := fun p => hopfLowerSection (p, w)
    have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ s :=
      contMDiff_hopfLowerSection.comp (contMDiff_id.prodMk contMDiff_const)
    have hcomp : hopfMap ∘ s = (Subtype.val : hopfLower.{0} → SphereTwoLift.{0}) := by
      funext p
      exact hopfMap_hopfLowerSection (p, w)
    have hpoint : s q = x := (eq_hopfLowerPoint hb' rfl).symm
    have hlocal := DifferentialGeometry.isLocalDiffeomorph_subtype_val
      (I := 𝓡 2) hopfLower.{0}
    have hchain := mfderiv_comp q
      (contMDiff_hopfMap.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [hcomp] at hchain
    rw [← hpoint]
    intro y
    obtain ⟨v, hv⟩ :=
      (hlocal.mfderivToContinuousLinearEquiv (by simp) q).surjective y
    refine ⟨mfderiv (𝓡 2) (𝓡 3) s q v, ?_⟩
    have hc := congrArg (fun L => L v) hchain
    change mfderiv (𝓡 2) (𝓡 2)
      (Subtype.val : hopfLower.{0} → SphereTwoLift.{0}) q v =
        mfderiv (𝓡 3) (𝓡 2) hopfMap (s q)
          (mfderiv (𝓡 2) (𝓡 3) s q v) at hc
    have hcoe := hlocal.mfderivToContinuousLinearEquiv_coe (by simp) q
    have hcoe_v : mfderiv (𝓡 2) (𝓡 2)
        (Subtype.val : hopfLower.{0} → SphereTwoLift.{0}) q v =
          (hlocal.mfderivToContinuousLinearEquiv (by simp) q) v :=
      (congrArg (fun L => L v) hcoe).symm
    have hv' : mfderiv (𝓡 2) (𝓡 2)
        (Subtype.val : hopfLower.{0} → SphereTwoLift.{0}) q v = y :=
      Eq.trans hcoe_v hv
    exact hc.symm.trans hv'
  · have hb' : sphereTwoHeight b ≠ -1 := hb
    let w : Circle := unitOf (sphereFirst x)
    let q : hopfUpper.{0} := ⟨b, hb'⟩
    let s : hopfUpper.{0} → SphereCarrier.{0} := fun p => hopfUpperSection (p, w)
    have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ s :=
      contMDiff_hopfUpperSection.comp (contMDiff_id.prodMk contMDiff_const)
    have hcomp : hopfMap ∘ s = (Subtype.val : hopfUpper.{0} → SphereTwoLift.{0}) := by
      funext p
      exact hopfMap_hopfUpperSection (p, w)
    have hpoint : s q = x := (eq_hopfUpperPoint hb' rfl).symm
    have hlocal := DifferentialGeometry.isLocalDiffeomorph_subtype_val
      (I := 𝓡 2) hopfUpper.{0}
    have hchain := mfderiv_comp q
      (contMDiff_hopfMap.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [hcomp] at hchain
    rw [← hpoint]
    intro y
    obtain ⟨v, hv⟩ :=
      (hlocal.mfderivToContinuousLinearEquiv (by simp) q).surjective y
    refine ⟨mfderiv (𝓡 2) (𝓡 3) s q v, ?_⟩
    have hc := congrArg (fun L => L v) hchain
    change mfderiv (𝓡 2) (𝓡 2)
      (Subtype.val : hopfUpper.{0} → SphereTwoLift.{0}) q v =
        mfderiv (𝓡 3) (𝓡 2) hopfMap (s q)
          (mfderiv (𝓡 2) (𝓡 3) s q v) at hc
    have hcoe := hlocal.mfderivToContinuousLinearEquiv_coe (by simp) q
    have hcoe_v : mfderiv (𝓡 2) (𝓡 2)
        (Subtype.val : hopfUpper.{0} → SphereTwoLift.{0}) q v =
          (hlocal.mfderivToContinuousLinearEquiv (by simp) q) v :=
      (congrArg (fun L => L v) hcoe).symm
    have hv' : mfderiv (𝓡 2) (𝓡 2)
        (Subtype.val : hopfUpper.{0} → SphereTwoLift.{0}) q v = y :=
      Eq.trans hcoe_v hv
    exact hc.symm.trans hv'

private theorem mfderiv_comp_surjective
    {E F G H H' H'' M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {K : ModelWithCorners ℝ G H''}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    [TopologicalSpace P] [ChartedSpace H'' P]
    {f : M → N} {g : N → P} (x : M)
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x)
    (hdf : Function.Surjective (mfderiv I J f x))
    (hdg : Function.Surjective (mfderiv J K g (f x))) :
    Function.Surjective (mfderiv I K (g ∘ f) x) := by
  intro z
  obtain ⟨y, hy⟩ := hdg z
  obtain ⟨v, hv⟩ := hdf y
  refine ⟨v, ?_⟩
  rw [mfderiv_comp x hg hf]
  change mfderiv J K g (f x) (mfderiv I J f x v) = z
  rw [hv]
  exact hy

private def hopfSourceDiffeomorph :
    Metric.sphere (0 : E4) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereCarrier.{0} :=
  (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient).trans
    standardThreeSphereLiftDiffeomorph.{0}

private def hopfLiftDownDiffeomorph :
    SphereTwoLift.{0} ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1 :=
  (DifferentialGeometry.Topology.uliftDiffeomorph.{0, 0} (𝓡 2)
    (Metric.sphere (0 : E3) 1)).symm

theorem projectedHopf_mfderiv_surjective
    (x : Metric.sphere (0 : E4) 1) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2) projectedHopf x) := by
  let d := hopfSourceDiffeomorph
  let e := hopfLiftDownDiffeomorph
  let f₁ : Metric.sphere (0 : E4) 1 → SphereTwoLift.{0} :=
    fun z => hopfMap (d z)
  let f₂ : Metric.sphere (0 : E4) 1 → Metric.sphere (0 : E3) 1 :=
    fun z => e (f₁ z)
  let f₃ : Metric.sphere (0 : E4) 1 → RealProjectivePlane :=
    fun z => realProjectivePlaneQuotientMap (f₂ z)
  have hd : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) d x) :=
    (d.mfderivToContinuousLinearEquiv (by simp) x).surjective
  have hh := hopfMap_mfderiv_surjective (d x)
  have hdHopf := mfderiv_comp_surjective (f := d) (g := hopfMap) x
    (contMDiff_hopfMap.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp)) hd hh
  have hf₁ : ContMDiff (𝓡 3) (𝓡 2) ∞ f₁ :=
    contMDiff_hopfMap.comp d.contMDiff
  have he : Function.Surjective
      (mfderiv (𝓡 2) (𝓡 2) e (f₁ x)) :=
    (e.mfderivToContinuousLinearEquiv (by simp) (f₁ x)).surjective
  have hdLift := mfderiv_comp_surjective (f := f₁) (g := e) x
    (e.contMDiff.mdifferentiableAt (by simp))
    (hf₁.mdifferentiableAt (by simp)) hdHopf he
  have hqLocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
      realProjectivePlaneQuotientMap :=
    realProjectiveSpaceQuotientMap_isLocalDiffeomorph
  have hq := (hqLocal.mfderivToContinuousLinearEquiv (by simp) (f₂ x)).surjective
  have hf₂ : ContMDiff (𝓡 3) (𝓡 2) ∞ f₂ :=
    e.contMDiff.comp hf₁
  have hfinal := mfderiv_comp_surjective (f := f₂)
    (g := realProjectivePlaneQuotientMap) x
    ((hqLocal (f₂ x)).mdifferentiableAt (by simp))
    (hf₂.mdifferentiableAt (by simp)) hdLift hq
  change Function.Surjective (mfderiv (𝓡 3) (𝓡 2) f₃ x)
  exact hfinal

noncomputable def prismHopfSourceDiffeomorph :
    Metric.sphere (0 : E4) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereCarrier.{0} :=
  (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient).trans
    ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient).trans
      standardThreeSphereLiftDiffeomorph.{0})

def prismProjectedHopf (n : ℕ) [NeZero n] :
    (spaceForm n).Orbit → RealProjectivePlane :=
  Quotient.lift prismProjectedHopfCover (by
    intro x y hxy
    have hp : (spaceForm n).projection x =
        (spaceForm n).projection y := Quotient.sound hxy
    obtain ⟨γ, hγ⟩ := ((spaceForm n).projection_eq_iff x y).mp hp
    obtain ⟨q, hq⟩ := prismQuotientGroupMap_surjective n γ
    rw [← hγ, ← hq, prismQuotientGroupMap_action]
    exact (prismProjectedHopfCover_invariant n q x).symm)

theorem prismProjectedHopf_projection (n : ℕ) [NeZero n]
    (x : Metric.sphere (0 : E4) 1) :
    prismProjectedHopf n ((spaceForm n).projection x) =
      prismProjectedHopfCover x := rfl

theorem prismProjectedHopf_smooth (n : ℕ) [NeZero n] :
    ContMDiff (𝓡 3) (𝓡 2) ∞ (prismProjectedHopf n) := by
  apply IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
    (spaceForm n).projection_isLocalDiffeomorph
    (spaceForm n).projection_surjective ?_
  have hfactor : prismProjectedHopf n ∘ (spaceForm n).projection =
      prismProjectedHopfCover := by
    funext x
    exact prismProjectedHopf_projection n x
  rw [hfactor]
  change ContMDiff (𝓡 3) (𝓡 2) ∞
    (projectedHopf ∘
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient))
  exact projectedHopf_smooth.comp
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3)
      rotateAmbient).contMDiff

theorem prismProjectedHopf_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (prismProjectedHopf n) := by
  intro b
  let d := DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
  obtain ⟨x, hx⟩ := projectedHopf_surjective b
  refine ⟨(spaceForm n).projection (d.symm x), ?_⟩
  rw [prismProjectedHopf_projection]
  change projectedHopf (d (d.symm x)) = b
  rw [d.apply_symm_apply]
  exact hx

theorem prismProjectedHopfCover_mfderiv_surjective
    (x : Metric.sphere (0 : E4) 1) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2)
      prismProjectedHopfCover x) := by
  let d := DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
  have h := mfderiv_comp_surjective (f := d)
    (g := projectedHopf) x
    (projectedHopf_smooth.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp))
    ((d.mfderivToContinuousLinearEquiv (by simp) x).surjective)
    (projectedHopf_mfderiv_surjective (d x))
  change Function.Surjective (mfderiv (𝓡 3) (𝓡 2)
    (projectedHopf ∘
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient)) x)
  exact h

theorem prismProjectedHopf_mfderiv_surjective (n : ℕ) [NeZero n]
    (x : (spaceForm n).Orbit) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2) (prismProjectedHopf n) x) := by
  obtain ⟨z, rfl⟩ := (spaceForm n).projection_surjective x
  have hfactor : prismProjectedHopf n ∘ (spaceForm n).projection =
      prismProjectedHopfCover := by
    funext y
    exact prismProjectedHopf_projection n y
  have hchain := mfderiv_comp z
    ((prismProjectedHopf_smooth n).mdifferentiableAt (by simp))
    (((spaceForm n).projection_isLocalDiffeomorph z).mdifferentiableAt (by simp))
  rw [hfactor] at hchain
  intro y
  obtain ⟨v, hv⟩ := prismProjectedHopfCover_mfderiv_surjective z y
  refine ⟨mfderiv (𝓡 3) (𝓡 3) (spaceForm n).projection z v, ?_⟩
  have hc := congrArg (fun L => L v) hchain
  change mfderiv (𝓡 3) (𝓡 2) (prismProjectedHopf n)
      ((spaceForm n).projection z)
      (mfderiv (𝓡 3) (𝓡 3) (spaceForm n).projection z v) = y
  exact hc.symm.trans hv

theorem prismProjectedHopf_isProper (n : ℕ) [NeZero n] :
    IsProperMap (prismProjectedHopf n) := by
  have hcont := (prismProjectedHopf_smooth n).continuous
  apply _root_.isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hcont, ?_⟩
  intro K hK
  exact isCompact_univ.of_isClosed_subset (hK.isClosed.preimage hcont)
    (by intro x hx; exact Set.mem_univ x)

theorem prismHopfMap_flip (n : ℕ) [NeZero n]
    (x : Metric.sphere (0 : E4) 1) :
    ((hopfMap (prismHopfSourceDiffeomorph
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3)
        (prismQuotientGroupMap n (.xa 0)).val x))).down : E3) =
      -((hopfMap (prismHopfSourceDiffeomorph x)).down : E3) := by
  let qflip : QuaternionGroup n := .xa 0
  let γ := prismQuotientGroupMap n qflip
  have hsign : star (value n qflip : Quaternion ℝ) * axisI *
      (value n qflip : Quaternion ℝ) = -axisI := by
    simpa [qflip, value, characterQ_zero] using j_flips_axisI
  have hact : s3Quat
      ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val x :
        Metric.sphere (0 : E4) 1)) =
      (value n qflip : Quaternion ℝ) * s3Quat x := by
    change s3Quat (γ.val (x : E4)) = _
    rw [prismQuotientGroupMap_action]
    exact quaternionLeftHom_apply (value n qflip) (x : E4)
  have hq : star ((value n qflip : Quaternion ℝ) * s3Quat x) *
      axisI * ((value n qflip : Quaternion ℝ) * s3Quat x) =
        -(star (s3Quat x) * axisI * s3Quat x) := by
    calc
      star ((value n qflip : Quaternion ℝ) * s3Quat x) *
          axisI * ((value n qflip : Quaternion ℝ) * s3Quat x) =
        star (s3Quat x) *
          (star (value n qflip : Quaternion ℝ) * axisI *
            (value n qflip : Quaternion ℝ)) * s3Quat x := by
              rw [star_mul]
              noncomm_ring
      _ = star (s3Quat x) * (-axisI) * s3Quat x := by rw [hsign]
      _ = -(star (s3Quat x) * axisI * s3Quat x) := by noncomm_ring
  have hbase : axisBase
      ((value n qflip : Quaternion ℝ) * s3Quat x) =
        -axisBase (s3Quat x) := by
    calc
      axisBase ((value n qflip : Quaternion ℝ) * s3Quat x) =
          imaginaryVector
            (star ((value n qflip : Quaternion ℝ) * s3Quat x) *
              axisI * ((value n qflip : Quaternion ℝ) * s3Quat x)) := rfl
      _ = imaginaryVector (-(star (s3Quat x) * axisI * s3Quat x)) :=
        congrArg imaginaryVector hq
      _ = -axisBase (s3Quat x) := imaginaryVector_neg _
  calc
    ((hopfMap (prismHopfSourceDiffeomorph
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val x))).down : E3) =
        axisBase (s3Quat
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val x)) := by
      change ((hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
            (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ.val x))))).down : E3) = _
      exact rotatedHopfVector _
    _ = -axisBase (s3Quat x) := by rw [hact]; exact hbase
    _ = -((hopfMap (prismHopfSourceDiffeomorph x)).down : E3) := by
      change -axisBase (s3Quat x) =
        -((hopfMap (standardThreeSphereLiftDiffeomorph.{0}
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) conjugateAmbient
            (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x)))).down : E3)
      rw [rotatedHopfVector x]

theorem prismProjectedHopf_fiber_connected (n : ℕ) [NeZero n]
    (y : (spaceForm n).Orbit) :
    IsConnected {z | prismProjectedHopf n z =
      prismProjectedHopf n y} := by
  let d := prismHopfSourceDiffeomorph
  obtain ⟨x₀, hx₀⟩ := (spaceForm n).projection_surjective y
  let b : SphereTwoLift.{0} := hopfMap (d x₀)
  have hY : prismProjectedHopf n y =
      realProjectivePlaneQuotientMap b.down := by
    calc
      prismProjectedHopf n y =
          prismProjectedHopf n
            ((spaceForm n).projection x₀) := congrArg (prismProjectedHopf n) hx₀.symm
      _ = prismProjectedHopfCover x₀ :=
        prismProjectedHopf_projection n x₀
      _ = realProjectivePlaneQuotientMap b.down := rfl
  by_cases hb : sphereTwoHeight b = -1
  · have hb' : sphereTwoHeight b ≠ 1 := by rw [hb]; norm_num
    let q : hopfLower.{0} := ⟨b, hb'⟩
    let c : Circle → (spaceForm n).Orbit := fun w =>
      (spaceForm n).projection
        (d.symm (hopfLowerSection (q, w)))
    have hc : Continuous c := by
      dsimp [c]
      exact (spaceForm n).projection_continuous.comp
        (d.symm.continuous.comp
          (contMDiff_hopfLowerSection.continuous.comp
            (continuous_const.prodMk continuous_id)))
    have hcurve : ∀ w, prismProjectedHopf n (c w) =
        realProjectivePlaneQuotientMap b.down := by
      intro w
      change prismProjectedHopf n
        ((spaceForm n).projection
          (d.symm (hopfLowerSection (q, w)))) = _
      rw [prismProjectedHopf_projection n]
      change realProjectivePlaneQuotientMap
        (hopfMap (d (d.symm (hopfLowerSection (q, w))))).down = _
      rw [d.apply_symm_apply]
      have hsecw : hopfMap (hopfLowerSection (q, w)) = b := by
        exact hopfMap_hopfLowerSection (q, w)
      rw [hsecw]
    have hrange : Set.range c =
        {z | prismProjectedHopf n z =
          prismProjectedHopf n y} := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        calc
          prismProjectedHopf n (c w) =
              realProjectivePlaneQuotientMap b.down := hcurve w
          _ = prismProjectedHopf n y := hY.symm
      · intro hz
        obtain ⟨x, hx⟩ := (spaceForm n).projection_surjective z
        have hproj : realProjectivePlaneQuotientMap
            (hopfMap (d x)).down = realProjectivePlaneQuotientMap b.down := by
          calc
            realProjectivePlaneQuotientMap (hopfMap (d x)).down =
                prismProjectedHopf n
                  ((spaceForm n).projection x) := by
                    rw [prismProjectedHopf_projection n]
                    rfl
            _ = prismProjectedHopf n y := by rw [hx]; exact hz
            _ = realProjectivePlaneQuotientMap b.down := hY
        rcases realProjectivePlaneQuotientMap_eq_iff.mp hproj with
          hplus | hminus
        · have hbase : hopfMap (d x) = b := by
            apply ULift.ext
            apply Subtype.ext
            exact congrArg Subtype.val hplus
          let w : Circle := unitOf (sphereSecond (d x))
          have hpoint := eq_hopfLowerPoint hb' hbase
          have hraw : x = d.symm (hopfLowerSection (q, w)) := by
            calc
              x = d.symm (d x) := (d.symm_apply_apply x).symm
              _ = d.symm (hopfLowerSection (q, w)) := by
                have hpoint' : d x = hopfLowerSection (q, w) := by
                  exact hpoint
                exact congrArg d.symm hpoint'
          refine ⟨w, ?_⟩
          dsimp [c]
          calc
            (spaceForm n).projection
                (d.symm (hopfLowerSection (q, w))) =
                (spaceForm n).projection x :=
                  (congrArg (spaceForm n).projection hraw).symm
            _ = z := hx
        · let q₁ : QuaternionGroup n := .xa 0
          let γ := prismQuotientGroupMap n q₁
          let x₁ := DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo
            (n := 3) γ.val x
          have hπ : (spaceForm n).projection x₁ = z := by
            calc
              (spaceForm n).projection x₁ =
                  (spaceForm n).projection x :=
                    (spaceForm n).projection_invariant γ x
              _ = z := hx
          have hbase : hopfMap (d x₁) = b := by
            apply ULift.ext
            apply Subtype.ext
            calc
              ((hopfMap (d x₁)).down : E3) =
                  -((hopfMap (d x)).down : E3) := by
                    exact prismHopfMap_flip n x
              _ = -(-(b.down : E3)) := by rw [hminus]
              _ = b.down := by simp
          let w : Circle := unitOf (sphereSecond (d x₁))
          have hpoint := eq_hopfLowerPoint hb' hbase
          have hraw : x₁ = d.symm (hopfLowerSection (q, w)) := by
            calc
              x₁ = d.symm (d x₁) := (d.symm_apply_apply x₁).symm
              _ = d.symm (hopfLowerSection (q, w)) := by
                have hpoint' : d x₁ = hopfLowerSection (q, w) := by
                  exact hpoint
                exact congrArg d.symm hpoint'
          refine ⟨w, ?_⟩
          dsimp [c]
          calc
            (spaceForm n).projection
                (d.symm (hopfLowerSection (q, w))) =
                (spaceForm n).projection x₁ :=
                  (congrArg (spaceForm n).projection hraw).symm
            _ = z := hπ
    have hconn : IsConnected (Set.range c) := by
      simpa only [Set.image_univ] using
        (isConnected_univ : IsConnected (Set.univ : Set Circle)).image c
          hc.continuousOn
    rw [← hrange]
    exact hconn
  · have hb' : sphereTwoHeight b ≠ -1 := hb
    let q : hopfUpper.{0} := ⟨b, hb'⟩
    let c : Circle → (spaceForm n).Orbit := fun w =>
      (spaceForm n).projection
        (d.symm (hopfUpperSection (q, w)))
    have hc : Continuous c := by
      dsimp [c]
      exact (spaceForm n).projection_continuous.comp
        (d.symm.continuous.comp
          (contMDiff_hopfUpperSection.continuous.comp
            (continuous_const.prodMk continuous_id)))
    have hcurve : ∀ w, prismProjectedHopf n (c w) =
        realProjectivePlaneQuotientMap b.down := by
      intro w
      change prismProjectedHopf n
        ((spaceForm n).projection
          (d.symm (hopfUpperSection (q, w)))) = _
      rw [prismProjectedHopf_projection n]
      change realProjectivePlaneQuotientMap
        (hopfMap (d (d.symm (hopfUpperSection (q, w))))).down = _
      rw [d.apply_symm_apply]
      have hsecw : hopfMap (hopfUpperSection (q, w)) = b := by
        exact hopfMap_hopfUpperSection (q, w)
      rw [hsecw]
    have hrange : Set.range c =
        {z | prismProjectedHopf n z =
          prismProjectedHopf n y} := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        calc
          prismProjectedHopf n (c w) =
              realProjectivePlaneQuotientMap b.down := hcurve w
          _ = prismProjectedHopf n y := hY.symm
      · intro hz
        obtain ⟨x, hx⟩ := (spaceForm n).projection_surjective z
        have hproj : realProjectivePlaneQuotientMap
            (hopfMap (d x)).down = realProjectivePlaneQuotientMap b.down := by
          calc
            realProjectivePlaneQuotientMap (hopfMap (d x)).down =
                prismProjectedHopf n
                  ((spaceForm n).projection x) := by
                    rw [prismProjectedHopf_projection n]
                    rfl
            _ = prismProjectedHopf n y := by rw [hx]; exact hz
            _ = realProjectivePlaneQuotientMap b.down := hY
        rcases realProjectivePlaneQuotientMap_eq_iff.mp hproj with
          hplus | hminus
        · have hbase : hopfMap (d x) = b := by
            apply ULift.ext
            apply Subtype.ext
            exact congrArg Subtype.val hplus
          let w : Circle := unitOf (sphereFirst (d x))
          have hpoint := eq_hopfUpperPoint hb' hbase
          have hraw : x = d.symm (hopfUpperSection (q, w)) := by
            calc
              x = d.symm (d x) := (d.symm_apply_apply x).symm
              _ = d.symm (hopfUpperSection (q, w)) := by
                have hpoint' : d x = hopfUpperSection (q, w) := by
                  exact hpoint
                exact congrArg d.symm hpoint'
          refine ⟨w, ?_⟩
          dsimp [c]
          calc
            (spaceForm n).projection
                (d.symm (hopfUpperSection (q, w))) =
                (spaceForm n).projection x :=
                  (congrArg (spaceForm n).projection hraw).symm
            _ = z := hx
        · let q₁ : QuaternionGroup n := .xa 0
          let γ := prismQuotientGroupMap n q₁
          let x₁ := DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo
            (n := 3) γ.val x
          have hπ : (spaceForm n).projection x₁ = z := by
            calc
              (spaceForm n).projection x₁ =
                  (spaceForm n).projection x :=
                    (spaceForm n).projection_invariant γ x
              _ = z := hx
          have hbase : hopfMap (d x₁) = b := by
            apply ULift.ext
            apply Subtype.ext
            calc
              ((hopfMap (d x₁)).down : E3) =
                  -((hopfMap (d x)).down : E3) := by
                    exact prismHopfMap_flip n x
              _ = -(-(b.down : E3)) := by rw [hminus]
              _ = b.down := by simp
          let w : Circle := unitOf (sphereFirst (d x₁))
          have hpoint := eq_hopfUpperPoint hb' hbase
          have hraw : x₁ = d.symm (hopfUpperSection (q, w)) := by
            calc
              x₁ = d.symm (d x₁) := (d.symm_apply_apply x₁).symm
              _ = d.symm (hopfUpperSection (q, w)) := by
                have hpoint' : d x₁ = hopfUpperSection (q, w) := by
                  exact hpoint
                exact congrArg d.symm hpoint'
          refine ⟨w, ?_⟩
          dsimp [c]
          calc
            (spaceForm n).projection
                (d.symm (hopfUpperSection (q, w))) =
                (spaceForm n).projection x₁ :=
                  (congrArg (spaceForm n).projection hraw).symm
            _ = z := hπ
    have hconn : IsConnected (Set.range c) := by
      simpa only [Set.image_univ] using
        (isConnected_univ : IsConnected (Set.univ : Set Circle)).image c
          hc.continuousOn
    rw [← hrange]
    exact hconn

def prismProjectedHopfTopMap (n : ℕ) [NeZero n] :
    C((⊤ : TopologicalSpace.Opens (spaceForm n).Orbit),
      RealProjectivePlane) :=
  ⟨fun x => prismProjectedHopf n x.val,
    (prismProjectedHopf_smooth n).continuous.comp
      continuous_subtype_val⟩

abbrev prismProjectedHopfFullPreimage (n : ℕ) [NeZero n]
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens (spaceForm n).Orbit :=
  ⟨prismProjectedHopf n ⁻¹' Q,
    Q.isOpen.preimage (prismProjectedHopf_smooth n).continuous⟩

def prismProjectedHopfOpenTransport (n : ℕ) [NeZero n]
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens.comap (prismProjectedHopfTopMap n) Q ≃ₘ⟮
      𝓡 3, 𝓡 3⟯ prismProjectedHopfFullPreimage n Q where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, by simp⟩, x.property⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff
      (prismProjectedHopfFullPreimage n Q) _).mp
    change ContMDiff (𝓡 3) (𝓡 3) ∞
      ((Subtype.val : (⊤ : TopologicalSpace.Opens
        (spaceForm n).Orbit) → (spaceForm n).Orbit) ∘
        (Subtype.val : TopologicalSpace.Opens.comap
          (prismProjectedHopfTopMap n) Q →
          (⊤ : TopologicalSpace.Opens (spaceForm n).Orbit)))
    exact contMDiff_subtype_val.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff
      (TopologicalSpace.Opens.comap (prismProjectedHopfTopMap n) Q) _).mp
    apply (ContMDiff.subtypeVal_comp_iff
      (⊤ : TopologicalSpace.Opens (spaceForm n).Orbit) _).mp
    exact contMDiff_subtype_val

noncomputable def prismHopfCircleFibration (n : ℕ) [NeZero n] :
    Geometrization.GraphPresentation.CircleFibration (Geometrization.carrier (spaceForm n).manifold) ⊤ := by
  let f := prismProjectedHopf n
  letI : ChartedSpace (Geometrization.GraphPresentation.SurfaceModel.Space realProjectivePlaneSurface.kind)
      RealProjectivePlane := realProjectivePlaneSurface.charts
  letI : IsManifold (Geometrization.GraphPresentation.SurfaceModel.model realProjectivePlaneSurface.kind) ∞
      RealProjectivePlane := by
    change IsManifold (𝓡 2) ∞ RealProjectivePlane
    exact inferInstance
  letI : (Geometrization.GraphPresentation.SurfaceModel.model realProjectivePlaneSurface.kind).Boundaryless :=
    projectivePlaneSurfaceBoundaryless
  have hlocal : ∀ y : RealProjectivePlane,
      ∃ Q : TopologicalSpace.Opens RealProjectivePlane, y ∈ Q ∧
        ∃ Ψ : Diffeomorph (𝓡 3)
          ((Geometrization.GraphPresentation.SurfaceModel.model realProjectivePlaneSurface.kind).prod (𝓡 1))
          (⟨f ⁻¹' Q, Q.isOpen.preimage
            (prismProjectedHopf_smooth n).continuous⟩ :
              TopologicalSpace.Opens (spaceForm n).Orbit)
          (Q × Circle) ∞,
          ∀ x, (Ψ x).1.1 = f x := by
    intro y
    exact Ehresmann.exists_circle_trivialization_of_proper_submersion
      (J := Geometrization.GraphPresentation.SurfaceModel.model realProjectivePlaneSurface.kind)
      f (prismProjectedHopf_smooth n)
      (prismProjectedHopf_isProper n)
      (prismProjectedHopf_mfderiv_surjective n)
      (by simp)
      (fun y => by
        obtain ⟨x, hx⟩ := prismProjectedHopf_surjective n y
        simpa [hx] using prismProjectedHopf_fiber_connected n x)
      y
  choose Q hQ Ψ hΨ using hlocal
  exact
    { base := realProjectivePlaneSurface
      projection := prismProjectedHopfTopMap n
      surjective := by
        intro y
        obtain ⟨x, hx⟩ := prismProjectedHopf_surjective n y
        exact ⟨⟨x, Set.mem_univ x⟩, hx⟩
      smooth := (prismProjectedHopf_smooth n).comp
        contMDiff_subtype_val
      neighborhood := Q
      mem_neighborhood := hQ
      trivialization := fun y => by
        letI : ChartedSpace
            (ModelProd (Geometrization.GraphPresentation.SurfaceModel.Space realProjectivePlaneSurface.kind)
              (EuclideanSpace ℝ (Fin 1))) (Q y × Circle) :=
          projectivePlaneProductChartedSpace (Q y)
        exact (prismProjectedHopfOpenTransport n (Q y)).trans (Ψ y)
      projection_trivialization := by
        intro y x
        exact hΨ y (prismProjectedHopfOpenTransport n (Q y) x) }

theorem dicyclicHopfCircleFibration (n : ℕ) [NeZero n] :
    IsProperMap (prismProjectedHopf n) ∧
      (∀ x, Function.Surjective (mfderiv (𝓡 3) (𝓡 2) (prismProjectedHopf n) x)) ∧
      (∀ y, IsConnected {z | prismProjectedHopf n z = prismProjectedHopf n y}) ∧
      Nonempty (Geometrization.GraphPresentation.CircleFibration (Geometrization.carrier (spaceForm n).manifold) ⊤) :=
  ⟨prismProjectedHopf_isProper n, prismProjectedHopf_mfderiv_surjective n,
    prismProjectedHopf_fiber_connected n, ⟨prismHopfCircleFibration n⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm
