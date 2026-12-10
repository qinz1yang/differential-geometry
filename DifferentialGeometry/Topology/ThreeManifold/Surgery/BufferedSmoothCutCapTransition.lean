module

public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.LocallyPathConnected
public import DifferentialGeometry.Topology.Manifold.BallChartAffine
public import DifferentialGeometry.Topology.Manifold.ClosedBallLinearIsometry
public import DifferentialGeometry.Topology.Manifold.ClosedBallOrientation
public import DifferentialGeometry.Topology.Manifold.ClosedBallOrientationNormalForm
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransportSource
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedBoundaryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedCutCapPresentation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedTubeSystem
public import DifferentialGeometry.Topology.Manifold.ScaledClosedBall
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapExhaustiveness
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CappingReparametrization
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapBallSmooth
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreSmoothEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCappingCompletion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCutCapTransition
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInclusionDifferential
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedOrientation
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Topology.Algebra.UniformMulAction

@[expose] public section

section

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

open DifferentialGeometry.Topology.ThreeManifold (TubeSystem)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace Sphere)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

@[instance_reducible]
def bufferedCutCoreChartedSpace : ChartedSpace (EuclideanHalfSpace 3) (T).core := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
  exact chartedSpaceOfHomeomorph (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj)

include hs in
theorem bufferedCutCore_isManifold :
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    IsManifold (𝓡∂ 3) ∞ (T).core := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel (by simp) hδ f hf hdisj hs
  let : ChartedSpace (EuclideanHalfSpace 3) (cutCore f) := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let : IsManifold (𝓡∂ 3) ∞ (cutCore f) := euclideanHalfSpaceProd_isManifold (cutCore f)
  exact isManifoldOfHomeomorph (𝓡∂ 3) (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj)

def bufferedCutCoreDiffeomorph :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    (T).core ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ cutCore f := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel (by simp) hδ f hf hdisj hs
  letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
  letI : IsManifold (𝓡∂ 3) ∞ (cutCore f) := euclideanHalfSpaceProd_isManifold (cutCore f)
  letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  exact
    { toEquiv := (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) (𝓡∂ 3) ∞ }

include hs in
theorem bufferedCutCore_isSmoothEmbedding :
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (Subtype.val : (T).core → M) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel (by simp) hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel (by simp) hδ f hf hdisj hs
  let := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  exact isSmoothEmbedding_diffeomorph_precomp (Subtype.val : cutCore f → M)
    (DifferentialGeometry.Manifold.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd
      (cutCore_ambientInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs))
    (bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs)

include hs in
theorem bufferedCutCore_boundary :
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    (𝓡∂ 3).boundary (T).core = ⋃ b : (T).Boundary, range ((T).coreBoundarySphere b) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let D := bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs
  have hb : (𝓡∂ 3).boundary (cutCore f) =
      range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) :=
    (euclideanHalfSpaceProd_boundary (cutCore f)).trans
      (cutCore_boundary_eq_cuttingSpheres ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs)
  rw [← D.preimage_boundary (by simp), hb]
  ext x
  simp only [mem_preimage, mem_range, mem_iUnion]
  constructor
  · rintro ⟨⟨b, y⟩, hy⟩
    refine ⟨b, y, D.injective ?_⟩
    exact (bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b y).trans hy
  · rintro ⟨b, y, rfl⟩
    exact ⟨⟨b, y⟩, (bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b y).symm⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

include hs in
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Capping.ofBufferedFiniteCaps_coreInclusion_isSmoothEmbedding :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let := euclideanHalfSpaceProdChartedSpace (cutCore f)
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  exact isSmoothEmbedding_diffeomorph_precomp
    (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
    (DifferentialGeometry.Manifold.isSmoothEmbedding_coreInclusion_of_euclideanHalfSpaceProd _
      (finiteCoreInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs))
    (bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs)

include hs in
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Capping.ofBufferedFiniteCaps_cap_isSmoothEmbedding (b : ι × Bool) :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI := threeBallChartedSpace
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      ((Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).cap b) := by
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let := threeBallChartedSpace
  let : IsManifold (𝓡∂ 3) ∞ ThreeBall := threeBall_isManifold
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let := closedCellChartedSpaceSucc 2
  let D := threeBallDiffeomorph.symm.trans (closedBallUnitDiffeomorph hL).symm
  have h := isSmoothEmbedding_diffeomorph_precomp
    (fun x : {x : ThreeSpace // ‖x‖ ≤ L} =>
      finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩)
    (finiteCapInclusion_ball_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs b) D
  convert h using 1
  funext x
  rw [Capping.ofBufferedFiniteCaps_cap]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end

section

set_option autoImplicit false
noncomputable section

open Manifold
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.ThreeManifold (TubeSystem)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace Sphere)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

attribute [local instance] threeBallChartedSpace threeBall_isManifold
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

def threeBallScaleDiffeomorph {L : ℝ} (hL : 0 < L) :
    letI := closedBallChartedSpace hL
    ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ {x : ThreeSpace // ‖x‖ ≤ L} := by
  letI := closedBallChartedSpace hL
  exact threeBallDiffeomorph.symm.trans (closedBallUnitDiffeomorph hL).symm

@[simp] theorem threeBallScaleDiffeomorph_apply {L : ℝ} (hL : 0 < L) (x : ThreeBall) :
    letI := closedBallChartedSpace hL
    (threeBallScaleDiffeomorph hL x).val = L • (x : ThreeSpace) := rfl

@[simp] theorem threeBallScaleDiffeomorph_symm_apply {L : ℝ} (hL : 0 < L)
    (x : {x : ThreeSpace // ‖x‖ ≤ L}) :
    letI := closedBallChartedSpace hL
    ((threeBallScaleDiffeomorph hL).symm x : ThreeSpace) = L⁻¹ • x.val := rfl

theorem mfderiv_threeBallScaleDiffeomorph_coe {L : ℝ} (hL : 0 < L) (x : ThreeBall) :
    letI := closedBallChartedSpace hL
    mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : {x : ThreeSpace // ‖x‖ ≤ L} → ThreeSpace)
        (threeBallScaleDiffeomorph hL x) ∘L
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (threeBallScaleDiffeomorph hL) x =
        L • mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : ThreeBall → ThreeSpace) x := by
  let := closedBallChartedSpace hL
  rw [← mfderiv_comp x
    ((isSmoothEmbedding_closedBall_inclusion hL).contMDiff.mdifferentiableAt (by simp))
    ((threeBallScaleDiffeomorph hL).contMDiff.mdifferentiableAt (by simp))]
  change mfderiv (𝓡∂ 3) ThreeModel (fun y : ThreeBall => L • (y : ThreeSpace)) x = _
  let A : ThreeSpace →L[ℝ] ThreeSpace := L • ContinuousLinearMap.id ℝ ThreeSpace
  change mfderiv (𝓡∂ 3) ThreeModel (A ∘ (Subtype.val : ThreeBall → ThreeSpace)) x = _
  rw [mfderiv_comp x A.mdifferentiableAt
    (isSmoothEmbedding_threeBall_inclusion.contMDiff.mdifferentiableAt (by simp)),
    ContinuousLinearMap.mfderiv_eq]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end

end

section

open scoped EuclideanSpace

section

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace Sphere)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel TangentOrientationSection)

attribute [local instance] threeBallChartedSpace threeBall_isManifold

theorem exists_cap_reparametrization_map_orientation
    (o : Orientation ℝ ThreeSpace (Fin 3)) (b : Bool) :
    ∃ (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
      (B : ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2),
      (A = LinearIsometryEquiv.refl ℝ ThreeSpace ∨ A = LinearIsometryEquiv.neg ℝ) ∧
      (∀ x : ThreeBall, (B x : ThreeSpace) = A x) ∧
      (∀ y : Sphere 2, (a y : ThreeSpace) = A y) ∧
      (∀ y : Sphere 2, B (sphereToThreeBall y) = sphereToThreeBall (a y)) ∧
      Orientation.map (Fin 3) A.toLinearEquiv
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
          (if b then (1 : ℝˣ) else -1) • o := by
  obtain ⟨A, hA, hAo⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_orientation_aligning_isometry
      (n := 3) (by norm_num) o b
  rcases hA with rfl | rfl
  · exact ⟨LinearIsometryEquiv.refl ℝ ThreeSpace,
      Diffeomorph.refl (𝓡∂ 3) ThreeBall ∞, Diffeomorph.refl (𝓡 2) (Sphere 2) ∞,
      Or.inl rfl, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), hAo⟩
  · exact ⟨LinearIsometryEquiv.neg ℝ,
      closedBallLinearIsometryDiffeomorph (𝓡∂ 3) 1
        isSmoothEmbedding_threeBall_inclusion.isImmersion
        (LinearIsometryEquiv.neg ℝ : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace),
      sphereAntipodalDiffeomorph (n := 2),
      Or.inr rfl, (fun _ => rfl), (fun _ => rfl),
      (fun y => closedBallLinearIsometryDiffeomorph_neg_sphere (𝓡∂ 3)
        isSmoothEmbedding_threeBall_inclusion.isImmersion y), hAo⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace Sphere)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel TangentOrientationSection)

attribute [local instance] threeBallChartedSpace threeBall_isManifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N]

private theorem orientation_map_bool_smul
    (A : ThreeSpace ≃ₗ[ℝ] ThreeSpace) (b : Bool) (o : Orientation ℝ ThreeSpace (Fin 3)) :
    Orientation.map (Fin 3) A ((if b then (1 : ℝˣ) else -1) • o) =
      (if b then (1 : ℝˣ) else -1) • Orientation.map (Fin 3) A o := by
  cases b <;> simp [Module.Ray.neg_units_smul]

theorem cap_positive_of_preserving_orientation
    {L : ℝ} (hL : 0 < L) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    ∀ (j : {x : ThreeSpace // ‖x‖ ≤ L} → N)
      (hj : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ j)
      (oE : Orientation ℝ ThreeSpace (Fin (Module.finrank ℝ ThreeSpace)))
      (oN : SmoothOrientation ThreeModel N)
      (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
      (B : ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall) (b : Bool),
      (∀ x : ThreeBall, (B x : ThreeSpace) = A x) →
      Orientation.map (Fin 3) A.toLinearEquiv
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
          (if b then (1 : ℝˣ) else -1) •
            Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three) oE →
      (∀ y : {x : ThreeSpace // ‖x‖ ≤ L},
        tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) ThreeModel j
          (fun p => bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) ThreeModel j p
            (hj.isImmersion.isImmersionAt p) rfl) y).toLinearEquiv
          ((closedBallSmoothOrientation hL oE).val y) = oN.val (j y)) →
      ∀ x : ThreeBall,
        ∃ hi : Bijective (mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : ThreeBall → ThreeSpace) x),
        ∃ hk : Bijective (mfderiv (𝓡∂ 3) ThreeModel (j ∘ threeBallScaleDiffeomorph hL ∘ B) x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel
              (Subtype.val : ThreeBall → ThreeSpace) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel
                (j ∘ threeBallScaleDiffeomorph hL ∘ B) x).toLinearMap hk))
            ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
              (if b then (1 : ℝˣ) else -1) •
                (TangentOrientationSection.ofSmoothOrientation oN).orientation
                  (j (threeBallScaleDiffeomorph hL (B x))) := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  intro j hj oE oN A B b hB hA hpres x
  let D := B.trans (threeBallScaleDiffeomorph hL)
  let hb := fun y => bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) ThreeModel j y
    (hj.isImmersion.isImmersionAt y) rfl
  have hi := bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) ThreeModel
    (Subtype.val : ThreeBall → ThreeSpace) x
    (isSmoothEmbedding_threeBall_inclusion.isImmersion.isImmersionAt x) rfl
  have hD := (D.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hk : Bijective (mfderiv (𝓡∂ 3) ThreeModel (j ∘ D) x) := by
    rw [mfderiv_comp x (hj.contMDiff.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))]
    exact (hb (D x)).comp hD
  refine ⟨hi, hk, ?_⟩
  let I₀ : ThreeSpace ≃ₗ[ℝ] ThreeSpace :=
    LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : ThreeBall → ThreeSpace) x).toLinearMap hi
  let I₁ : ThreeSpace ≃ₗ[ℝ] ThreeSpace := (differentialEquivOfBijective (𝓡∂ 3) ThreeModel
    (Subtype.val : {x : ThreeSpace // ‖x‖ ≤ L} → ThreeSpace)
    (closedBall_inclusion_mfderiv_bijective hL) (D x)).toLinearEquiv
  let J : ThreeSpace ≃ₗ[ℝ] ThreeSpace := (differentialEquivOfBijective (𝓡∂ 3) ThreeModel j hb (D x)).toLinearEquiv
  let D' : ThreeSpace ≃ₗ[ℝ] ThreeSpace := (D.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let K : ThreeSpace ≃ₗ[ℝ] ThreeSpace := LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel (j ∘ D) x).toLinearMap hk
  let C := LinearEquiv.smulOfNeZero ℝ ThreeSpace L hL.ne'
  have hK : K = D'.trans J := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun T => T v)
      (mfderiv_comp x (hj.contMDiff.mdifferentiableAt (by simp))
        (D.contMDiff.mdifferentiableAt (by simp)))
  have hcoord (v : ThreeSpace) : I₁ (D' v) = C (A (I₀ v)) := by
    have hchain := mfderiv_comp x
      ((isSmoothEmbedding_closedBall_inclusion hL).contMDiff.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))
    let F : ThreeSpace →L[ℝ] ThreeSpace := L • A.toContinuousLinearEquiv.toContinuousLinearMap
    have heq : (Subtype.val : {x : ThreeSpace // ‖x‖ ≤ L} → ThreeSpace) ∘ D =
        F ∘ (Subtype.val : ThreeBall → ThreeSpace) := by
      funext y
      change L • (B y : ThreeSpace) = L • A y
      rw [hB]
    rw [heq, mfderiv_comp x F.mdifferentiableAt
      (isSmoothEmbedding_threeBall_inclusion.contMDiff.mdifferentiableAt (by simp)),
      ContinuousLinearMap.mfderiv_eq] at hchain
    exact (congrArg (fun T => T v) hchain).symm
  have hlinear : I₀.symm.trans K = (A.toLinearEquiv.trans C).trans (I₁.symm.trans J) := by
    rw [hK]
    apply LinearEquiv.ext
    intro v
    apply congrArg J
    apply I₁.injective
    change I₁ (D' (I₀.symm v)) = I₁ (I₁.symm (C (A v)))
    rw [hcoord, I₀.apply_symm_apply, I₁.apply_symm_apply]
  have hraw := DifferentialGeometry.orientation_map_inverse_trans_of_tangentOrientationEquiv
    finrank_threeSpace_eq_three I₁ J ((closedBallSmoothOrientation hL oE).val (D x))
    (closedBallSmoothOrientation_pushforward hL oE (D x)) (hpres (D x))
  have hfinal : Orientation.map (Fin 3) (I₀.symm.trans K)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      (if b then (1 : ℝˣ) else -1) •
        Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three) (oN.val (j (D x))) := by
    rw [hlinear]
    erw [DifferentialGeometry.orientation_map_trans (A.toLinearEquiv.trans C) (I₁.symm.trans J),
      DifferentialGeometry.orientation_map_trans A.toLinearEquiv C]
    erw [DifferentialGeometry.Topology.Manifold.orientation_map_smulOfNeZero_tangent
      (M := ThreeSpace) (0 : ThreeSpace) L hL, hA, orientation_map_bool_smul, hraw]
  rw [TangentOrientationSection.ofSmoothOrientation_apply]
  exact hfinal

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end

section

noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "ER" => EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Capping.ofBufferedFiniteCaps_core_positive_of_preserving_orientation
    (o : SmoothOrientation Background.ThreeModel M) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
    letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
      cutCore_isManifold Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    ∀ (oQ : SmoothOrientation Background.ThreeModel Q),
      (∀ p : cutCore f,
        tangentOrientationEquiv (differentialEquivOfBijective ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel
          (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
          (finiteCoreInclusion_mfderiv_bijective Background.ThreeModel finrank_threeSpace_eq_three
            hL hδ f hf hdisj hs) p).toLinearEquiv
          ((cutCoreSmoothOrientation Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs o).val p) =
            oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p)) →
      letI := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
      ∀ x : (T).core,
        ∃ hi : Bijective (mfderiv (𝓡∂ 3) Background.ThreeModel (Subtype.val : (T).core → M) x),
        ∃ hj : Bijective (mfderiv (𝓡∂ 3) Background.ThreeModel
            (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective
              (mfderiv (𝓡∂ 3) Background.ThreeModel (Subtype.val : (T).core → M) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) Background.ThreeModel
                (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion x).toLinearMap hj))
            ((Background.TangentOrientationSection.ofSmoothOrientation o).orientation x.val) =
              (Background.TangentOrientationSection.ofSmoothOrientation oQ).orientation
                ((Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion x) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  intro oQ hpres
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  let D : (T).core ≃ₘ⟮𝓡∂ 3, ((𝓡 2).prod (𝓡∂ 1))⟯ cutCore f := by
    let := euclideanHalfSpaceProdChartedSpace (cutCore f)
    let : IsManifold (𝓡∂ 3) ∞ (cutCore f) := euclideanHalfSpaceProd_isManifold (cutCore f)
    exact (bufferedCutCoreDiffeomorph hδ hδ1 f hf hdisj hs).trans
      (euclideanHalfSpaceProdDiffeomorph (cutCore f))
  let i : cutCore f → M := Subtype.val
  let j := finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
  let a : (T).core → M := Subtype.val
  let b := (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion
  have ha : i ∘ D = a := rfl
  have hb : j ∘ D = b := rfl
  have his : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel ∞ i :=
    (cutCore_ambientInclusion_isSmoothEmbedding Background.ThreeModel finrank_threeSpace_eq_three
      hδ f hf hdisj hs).contMDiff
  have hjs : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel ∞ j :=
    (finiteCoreInclusion_isSmoothEmbedding Background.ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj hs).contMDiff
  let hbi := cutCore_ambientInclusion_mfderiv_bijective Background.ThreeModel finrank_threeSpace_eq_three
    hδ f hf hdisj hs
  let hbj := finiteCoreInclusion_mfderiv_bijective Background.ThreeModel finrank_threeSpace_eq_three
    hL hδ f hf hdisj hs
  intro x
  let d : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃L[ℝ] ER := D.mfderivToContinuousLinearEquiv (by simp) x
  let ai := differentialEquivOfBijective ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel i hbi (D x)
  let bj := differentialEquivOfBijective ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel j hbj (D x)
  let A := d.trans ai
  let B := d.trans bj
  have hda : (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = mfderiv (𝓡∂ 3) Background.ThreeModel a x := by
    have hchain := mfderiv_comp x (his.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))
    rw [ha] at hchain
    exact hchain.symm
  have hdb : (B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = mfderiv (𝓡∂ 3) Background.ThreeModel b x := by
    have hchain := mfderiv_comp x (hjs.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))
    rw [hb] at hchain
    exact hchain.symm
  have hba : Bijective (mfderiv (𝓡∂ 3) Background.ThreeModel a x) := by
    rw [← hda]
    exact A.bijective
  have hbb : Bijective (mfderiv (𝓡∂ 3) Background.ThreeModel b x) := by
    rw [← hdb]
    exact B.bijective
  refine ⟨hba, hbb, ?_⟩
  have hea : LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) Background.ThreeModel a x).toLinearMap hba =
      A.toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    exact (congrArg (fun L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L v) hda).symm
  have heb : LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) Background.ThreeModel b x).toLinearMap hbb =
      B.toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    exact (congrArg (fun L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L v) hdb).symm
  let oc := (cutCoreSmoothOrientation Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs o).val (D x)
  let ocNew := tangentOrientationEquiv d.symm.toLinearEquiv oc
  have hoi : tangentOrientationEquiv ai.toLinearEquiv oc = o.val x.val :=
    cutCoreSmoothOrientation_pushforward Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs o (D x)
  have hoj : tangentOrientationEquiv bj.toLinearEquiv oc = oQ.val (b x) := hpres (D x)
  have hcancel : tangentOrientationEquiv d.toLinearEquiv
      (tangentOrientationEquiv d.symm.toLinearEquiv oc) = oc :=
    tangentOrientationEquiv_symm d.symm.toLinearEquiv oc
  have hA : tangentOrientationEquiv A.toLinearEquiv ocNew = o.val x.val := by
    change tangentOrientationEquiv (d.toLinearEquiv.trans ai.toLinearEquiv)
      (tangentOrientationEquiv d.symm.toLinearEquiv oc) = _
    rw [tangentOrientationEquiv_trans, hcancel]
    exact hoi
  have hB : tangentOrientationEquiv B.toLinearEquiv ocNew = oQ.val (b x) := by
    change tangentOrientationEquiv (d.toLinearEquiv.trans bj.toLinearEquiv)
      (tangentOrientationEquiv d.symm.toLinearEquiv oc) = _
    rw [tangentOrientationEquiv_trans, hcancel]
    exact hoj
  change Orientation.map (Fin 3)
    ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) Background.ThreeModel a x).toLinearMap hba).symm.trans
      (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) Background.ThreeModel b x).toLinearMap hbb))
    ((Background.TangentOrientationSection.ofSmoothOrientation o).orientation x.val) =
      (Background.TangentOrientationSection.ofSmoothOrientation oQ).orientation (b x)
  rw [hea, heb, Background.TangentOrientationSection.ofSmoothOrientation_apply,
    Background.TangentOrientationSection.ofSmoothOrientation_apply]
  exact DifferentialGeometry.orientation_map_inverse_trans_of_tangentOrientationEquiv
    finrank_threeSpace_eq_three A.toLinearEquiv B.toLinearEquiv ocNew hA hB

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end

end

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace Sphere)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel TangentOrientationSection)
open DifferentialGeometry.Topology.ThreeManifold (TubeSystem Capping CutCapTopology)
open DifferentialGeometry.Topology.ThreeManifold.Surgery (SmoothCutCapTransition buffered_boundary_orientation_signed)
open DifferentialGeometry.Topology.ThreeManifold.EventData (OrientedThreeStage)

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [CompactSpace M] [Nonempty M]
  {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))
  (R : Set (ConnectedComponents (cutCore f)))
  (o : SmoothOrientation ThreeModel M)
  (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))

local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj

open scoped LocallyPathConnectedSpace
local notation "Ret" => finiteCapRetained hL hδ f hf hdisj R
local notation "Disc" => finiteCapDiscarded hL hδ f hf hdisj R

include hs in
theorem exists_smoothCutCapTransition_boundaryFrameReversing_of_buffered_finite_caps :
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
    letI : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
    letI : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
    letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
    letI : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
    ∃ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (A : (ι × Bool) → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : (ι × Bool) → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      (∀ b, A b = LinearIsometryEquiv.refl ℝ ThreeSpace ∨ A b = LinearIsometryEquiv.neg ℝ) ∧
      (∀ b x, (B b x : ThreeSpace) = A b x) ∧
      ∃ X : SmoothCutCapTransition (OrientedThreeStage.ofSmoothOrientation M o)
        (OrientedThreeStage.ofSmoothOrientation Ret oRet)
        (OrientedThreeStage.ofSmoothOrientation Disc oDisc)
        (OrientedThreeStage.ofSmoothOrientation Q oQ),
        X.trace = (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
          (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary ∧
          X.boundaryFrameReversing := by
  classical
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := (finiteCapQuotient_topological_properties ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Ret := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
  let : IsManifold ThreeModel ∞ Disc := (finiteCapSelected_isManifold ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  let : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) := cutCoreBoundaryChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  obtain ⟨oE, oQ, oRet, oDisc, oSum, _, hmatched, _, _, hcore, hcap, hret, hdisc, hsuml, hsumr, _, hpres⟩ :=
    exists_finiteCapSelectedSmoothOrientations ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R o
  choose A B a hchoice hB ha hboundary hA using fun b : ι × Bool =>
    exists_cap_reparametrization_map_orientation
      (Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three) (oE b)) b.2
  let E := (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
    (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary
  let P := OrientedThreeStage.ofSmoothOrientation M o
  let Qs := OrientedThreeStage.ofSmoothOrientation Ret oRet
  let Ds := OrientedThreeStage.ofSmoothOrientation Disc oDisc
  let Ns := OrientedThreeStage.ofSmoothOrientation Q oQ
  let := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
  let : IsManifold (𝓡∂ 3) ∞ (T).core := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
  let X : SmoothCutCapTransition P Qs Ds Ns :=
    { trace := E
      source_nonempty := (show Nonempty M from inferInstance)
      tube_smooth := by
        let : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
        intro i
        exact originalTubularMap_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
          (hδ i) (hδ1 i) (f i) (hf i) (hs i)
      coreCharts := bufferedCutCoreChartedSpace hδ hδ1 f hf hdisj
      coreSmooth := bufferedCutCore_isManifold hδ hδ1 f hf hdisj hs
      core_induced := bufferedCutCore_isSmoothEmbedding hδ hδ1 f hf hdisj hs
      core_boundary := bufferedCutCore_boundary hδ hδ1 f hf hdisj hs
      core_inclusion_smooth := Capping.ofBufferedFiniteCaps_coreInclusion_isSmoothEmbedding hL hδ hδ1 f hf hdisj hs
      ballCharts := threeBallChartedSpace
      ballSmooth := threeBall_isManifold
      ball_induced := isSmoothEmbedding_threeBall_inclusion
      ball_boundary := threeBall_boundary_eq_sphere
      cap_smooth := fun b => isSmoothEmbedding_diffeomorph_precomp _
        (Capping.ofBufferedFiniteCaps_cap_isSmoothEmbedding hL hδ hδ1 f hf hdisj hs b) (B b)
      attaching := a
      attaching_eq := fun _ => rfl
      core_positive := fun x _ =>
        Capping.ofBufferedFiniteCaps_core_positive_of_preserving_orientation
          hL hδ hδ1 f hf hdisj hs o oQ hcore x
      cap_positive := fun b x _ =>
        cap_positive_of_preserving_orientation hL
          (fun y => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
          (finiteCapInclusion_ball_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs b)
          (oE b) oQ (A b) (B b) b.2 (hB b) (hA b) (hcap b) x
      presentation := (finiteCapSelectedDiffeomorph ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj R).symm
      presentation_eq := rfl
      presentation_positive := by
        intro x
        change Q at x
        let F := (finiteCapSelectedDiffeomorph ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj R).symm
        let J : ThreeSpace ≃ₗ[ℝ] ThreeSpace :=
          (differentialEquivOfBijective ThreeModel ThreeModel F
            (fun y => (F.mfderivToContinuousLinearEquiv (by simp) y).bijective) x).toLinearEquiv
        have hh := DifferentialGeometry.orientation_map_inverse_trans_of_tangentOrientationEquiv
          finrank_threeSpace_eq_three (LinearEquiv.refl ℝ ThreeSpace) J (oQ.val x)
          (tangentOrientationEquiv_refl (oQ.val x)) (hpres x)
        have htarget : Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three)
            (oSum.val (F x)) = match F x with
              | Sum.inl q => Qs.orientation.orientation q
              | Sum.inr d => Ds.orientation.orientation d := by
          cases hfx : F x with
          | inl q =>
            change Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three)
                (oSum.val (Sum.inl q)) = (TangentOrientationSection.ofSmoothOrientation oRet).orientation q
            rw [hsuml]
            exact (TangentOrientationSection.ofSmoothOrientation_apply oRet q).symm
          | inr d =>
            change Orientation.reindex ℝ ThreeSpace (finCongr finrank_threeSpace_eq_three)
                (oSum.val (Sum.inr d)) = (TangentOrientationSection.ofSmoothOrientation oDisc).orientation d
            rw [hsumr]
            exact (TangentOrientationSection.ofSmoothOrientation_apply oDisc d).symm
        refine ⟨(F.mfderivToContinuousLinearEquiv (by simp) x).bijective, ?_⟩
        change Orientation.map (Fin 3) J ((TangentOrientationSection.ofSmoothOrientation oQ).orientation x) = _
        rw [TangentOrientationSection.ofSmoothOrientation_apply]
        apply hh.trans
        convert htarget using 2
        cases F x <;> rfl }
  refine ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB, X, rfl, ?_⟩
  apply (X.boundaryFrameReversing_iff_tubeFrame).mpr
  intro b z v w
  exact buffered_boundary_orientation_signed hδ hδ1 f hf hdisj hs hL b o (oE b)
    (A b) (a b) (ha b) (hA b) (hmatched b) z v w

end DifferentialGeometry.Topology.ThreeManifold.Surgery
