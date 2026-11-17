module

public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates

public import DifferentialGeometry.Geometry.Boundary.Model.NonemptyBoundaryH
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCuttingSpheres
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Module Manifold TopologicalSpace
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev NativeCoreBoundaryOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev NativeCoreBoundaryOrientation.E2 := EuclideanSpace ℝ (Fin 2)
abbrev NativeCoreBoundaryOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev NativeCoreBoundaryOrientation.S2 := Metric.sphere (0 : NativeCoreBoundaryOrientation.E3) 1
private abbrev Collar (B : ℝ) := NativeCoreBoundaryOrientation.S2 × Ico (0 : ℝ) B
local instance NativeCoreBoundaryOrientation.instHasSmoothBoundary : HasSmoothBoundary DifferentialGeometry.Manifold.ProdSpace DifferentialGeometry.Manifold.ProdModel halfSpaceProdModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH NativeCoreBoundaryOrientation.halfSpaceProdModel) := show Nonempty NativeCoreBoundaryOrientation.E2 from inferInstance
local instance NativeCoreBoundaryOrientation.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold halfSpaceProdModel ∞ X] :
    ChartedSpace NativeCoreBoundaryOrientation.E2 (BoundaryManifold halfSpaceProdModel X) := BoundaryManifold.chartedSpace (I := halfSpaceProdModel)
local instance NativeCoreBoundaryOrientation.instIsManifoldRealEuclideanSpaceFinOfNatNatModelWithCornersSelfSomeENatTopBoundaryManifoldProdModelProdEuclideanHalfSpaceIR {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold halfSpaceProdModel ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold NativeCoreBoundaryOrientation.halfSpaceProdModel X) := BoundaryManifold.isManifold (I := NativeCoreBoundaryOrientation.halfSpaceProdModel)
abbrev NativeCoreBoundaryOrientation.Ball (L : ℝ) := {x : NativeCoreBoundaryOrientation.E3 // ‖x‖ ≤ L}
local instance NativeCoreBoundaryOrientation.instChartedSpaceE2BoundaryManifoldEuclideanSpaceRealFinOfNatNatEuclideanHalfSpaceModelWithCornersEuclideanHalfSpaceOfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    ChartedSpace NativeCoreBoundaryOrientation.E2 (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.isManifold (I := 𝓡∂ 3)

def pushThroughDiffeo {X Y : Type*} [TopologicalSpace X] [ChartedSpace NativeCoreBoundaryOrientation.E2 X] [IsManifold (𝓡 2) ∞ X]
    [TopologicalSpace Y] [ChartedSpace NativeCoreBoundaryOrientation.E2 Y] [IsManifold (𝓡 2) ∞ Y]
    (D : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y) (o : SmoothOrientation (𝓡 2) X) : SmoothOrientation (𝓡 2) Y :=
  pullbackSmoothOrientation (𝓡 2) (𝓡 2) D.symm D.symm.contMDiff
    (fun p => by
      obtain ⟨A, hA⟩ := D.symm.isInvertible_mfderiv (by simp) (x := p)
      rw [← hA]
      exact A.bijective) o
private theorem pushThroughDiffeo_apply {X Y : Type*} [TopologicalSpace X] [ChartedSpace NativeCoreBoundaryOrientation.E2 X] [IsManifold (𝓡 2) ∞ X]
    [TopologicalSpace Y] [ChartedSpace NativeCoreBoundaryOrientation.E2 Y] [IsManifold (𝓡 2) ∞ Y]
    (D : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y) (o : SmoothOrientation (𝓡 2) X) (y : X) :
    (pushThroughDiffeo D o).val (D y) =
      tangentOrientationEquiv (D.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv (o.val y) := by
  let A : NativeCoreBoundaryOrientation.E2 ≃L[ℝ] NativeCoreBoundaryOrientation.E2 := D.mfderivToContinuousLinearEquiv (by simp) y
  let hb := fun p => (D.symm.mfderivToContinuousLinearEquiv (by simp) p).bijective
  let B : NativeCoreBoundaryOrientation.E2 ≃L[ℝ] NativeCoreBoundaryOrientation.E2 := differentialEquivOfBijective (𝓡 2) (𝓡 2) D.symm hb (D y)
  have he : B = A.symm := by
    have hd := mfderiv_comp y (D.symm.contMDiff.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))
    have hid : D.symm ∘ D = id := funext D.symm_apply_apply
    rw [hid, mfderiv_id] at hd
    apply ContinuousLinearEquiv.ext
    funext v
    have hv := congrArg (fun T : NativeCoreBoundaryOrientation.E2 →L[ℝ] NativeCoreBoundaryOrientation.E2 => T (A.symm v)) hd
    change A.symm v = B (A (A.symm v)) at hv
    rw [A.apply_symm_apply] at hv
    exact hv.symm
  change tangentOrientationEquiv B.symm.toLinearEquiv (o.val (D.symm (D y))) =
    tangentOrientationEquiv A.toLinearEquiv (o.val y)
  rw [D.symm_apply_apply, he]
  rfl
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))

def nativeCuttingSphereOpens (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Opens (BoundaryManifold NativeCoreBoundaryOrientation.halfSpaceProdModel (cutCore f)) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact (nativeCuttingSphereMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).image

def nativeCuttingSphereDiffeomorph (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    NativeCoreBoundaryOrientation.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ nativeCuttingSphereOpens I hdim hδ f hf hdisj hs b := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact diffeomorphOntoImage (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b)
    (nativeCuttingSphereMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b) (nativeCuttingSphereMap_injective I hdim hδ f hf hdisj hs b)

theorem nativeCuttingSphereDiffeomorph_apply (b : ι × Bool) (y : NativeCoreBoundaryOrientation.S2) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    (nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b y).val.val =
      cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩ := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact nativeCuttingSphereMap_apply I hdim hδ f hf hdisj hs b y

theorem sphereOpens_cover :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ∀ p : BoundaryManifold NativeCoreBoundaryOrientation.halfSpaceProdModel (cutCore f), ∃ b, p ∈ nativeCuttingSphereOpens I hdim hδ f hf hdisj hs b := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro p
  obtain ⟨b, y, h⟩ := nativeCuttingSphereMap_cover I hdim hδ f hf hdisj hs p
  exact ⟨b, y, h⟩

variable {L : ℝ} (hL : 0 < L) (oE : (ι × Bool) → Orientation ℝ NativeCoreBoundaryOrientation.E3 (Fin 3))
def sphereComponentOrientation (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    SmoothOrientation (𝓡 2) (nativeCuttingSphereOpens I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact pushThroughDiffeo (nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b)
    (negSmoothOrientation (𝓡 2) (radialSphereSmoothOrientation hL (oE b)))
theorem sphereComponentOrientation_compatible :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ∀ (b c : ι × Bool) (p : BoundaryManifold NativeCoreBoundaryOrientation.halfSpaceProdModel (cutCore f))
      (hb : p ∈ nativeCuttingSphereOpens I hdim hδ f hf hdisj hs b) (hc : p ∈ nativeCuttingSphereOpens I hdim hδ f hf hdisj hs c),
      (sphereComponentOrientation I hdim hδ f hf hdisj hs hL oE b).val ⟨p, hb⟩ =
        (sphereComponentOrientation I hdim hδ f hf hdisj hs hL oE c).val ⟨p, hc⟩ := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro b c p hb hc
  by_cases h : b = c
  · subst c
    rfl
  · exact ((Set.disjoint_left.mp (nativeCuttingSphereMap_ranges_disjoint I hdim hδ f hf hdisj hs h)) hb hc).elim

def nativeCoreBoundarySmoothOrientation :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    SmoothOrientation (𝓡 2) (BoundaryManifold NativeCoreBoundaryOrientation.halfSpaceProdModel (cutCore f)) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact glueSmoothOrientations (𝓡 2) (nativeCuttingSphereOpens I hdim hδ f hf hdisj hs)
    (sphereComponentOrientation I hdim hδ f hf hdisj hs hL oE) (sphereOpens_cover I hdim hδ f hf hdisj hs)
    (sphereComponentOrientation_compatible I hdim hδ f hf hdisj hs hL oE)

theorem nativeCoreBoundarySmoothOrientation_apply (b : ι × Bool) (y : NativeCoreBoundaryOrientation.S2) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    (nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val
      (nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b y).val =
        tangentOrientationEquiv ((nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b).mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
          (-(radialSphereSmoothOrientation hL (oE b)).val y) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact (glueSmoothOrientations_apply (𝓡 2) (nativeCuttingSphereOpens I hdim hδ f hf hdisj hs)
    (sphereComponentOrientation I hdim hδ f hf hdisj hs hL oE) (sphereOpens_cover I hdim hδ f hf hdisj hs)
    (sphereComponentOrientation_compatible I hdim hδ f hf hdisj hs hL oE) b (nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b y)).trans
      (pushThroughDiffeo_apply (nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b)
        (negSmoothOrientation (𝓡 2) (radialSphereSmoothOrientation hL (oE b))) y)

def nativeCoreBoundaryAttachingDiffeomorph (b : ι × Bool) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    BoundaryManifold (𝓡∂ 3) (NativeCoreBoundaryOrientation.Ball L) ≃ₘ⟮𝓡 2, 𝓡 2⟯ nativeCuttingSphereOpens I hdim hδ f hf hdisj hs b := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact (closedBallBoundaryDiffeomorph hL).trans (nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b)

theorem nativeCoreBoundaryAttachingDiffeomorph_apply (b : ι × Bool) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ∀ x : BoundaryManifold (𝓡∂ 3) (NativeCoreBoundaryOrientation.Ball L),
      (nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b x).val.val =
        cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj
          ⟨b, closedBallBoundaryDiffeomorph hL x⟩ := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro x
  exact nativeCuttingSphereDiffeomorph_apply I hdim hδ f hf hdisj hs b (closedBallBoundaryDiffeomorph hL x)

theorem nativeCoreBoundaryAttachingDiffeomorph_coherence (b : ι × Bool) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ∀ x : BoundaryManifold (𝓡∂ 3) (NativeCoreBoundaryOrientation.Ball L),
      finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x.val⟩ =
        finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
          (nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b x).val.val := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro x
  have hx : radialCapBoundary hL (closedBallBoundaryDiffeomorph hL x) = x.val := by
    apply Subtype.ext
    change L • (L⁻¹ • x.val.val) = x.val.val
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  rw [nativeCoreBoundaryAttachingDiffeomorph_apply]
  have h := finiteCapQuotient_coherence hL hδ f (fun i => (hf i).injective) hdisj
    ⟨b, closedBallBoundaryDiffeomorph hL x⟩
  change finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj
    ⟨b, radialCapBoundary hL (closedBallBoundaryDiffeomorph hL x)⟩ = _ at h
  rw [hx] at h
  exact h

theorem nativeCoreBoundaryAttachingDiffeomorph_reverses_orientation (b : ι × Bool) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ∀ x : BoundaryManifold (𝓡∂ 3) (NativeCoreBoundaryOrientation.Ball L),
      tangentOrientationEquiv ((nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        ((closedBallBoundarySmoothOrientation hL (oE b)).val x) =
          -(nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val
            (nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b x).val := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro x
  let d := closedBallBoundaryDiffeomorph hL
  let β := nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b
  let φ := nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b
  let A : NativeCoreBoundaryOrientation.E2 ≃L[ℝ] NativeCoreBoundaryOrientation.E2 := d.mfderivToContinuousLinearEquiv (by simp) x
  let B : NativeCoreBoundaryOrientation.E2 ≃L[ℝ] NativeCoreBoundaryOrientation.E2 := β.mfderivToContinuousLinearEquiv (by simp) (d x)
  let C : NativeCoreBoundaryOrientation.E2 ≃L[ℝ] NativeCoreBoundaryOrientation.E2 := φ.mfderivToContinuousLinearEquiv (by simp) x
  have he : C = A.trans B := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact congrArg (fun D : NativeCoreBoundaryOrientation.E2 →L[ℝ] NativeCoreBoundaryOrientation.E2 => D v)
      (mfderiv_comp x (β.contMDiff.mdifferentiableAt (by simp)) (d.contMDiff.mdifferentiableAt (by simp)))
  let oB := (closedBallBoundarySmoothOrientation hL (oE b)).val x
  let oS := (radialSphereSmoothOrientation hL (oE b)).val (d x)
  have hA : tangentOrientationEquiv A.toLinearEquiv oB = oS :=
    closedBallBoundarySmoothOrientation_normalization hL (oE b) x
  have hN : (nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val (φ x).val =
      tangentOrientationEquiv B.toLinearEquiv (-oS) :=
    nativeCoreBoundarySmoothOrientation_apply I hdim hδ f hf hdisj hs hL oE b (d x)
  change tangentOrientationEquiv C.toLinearEquiv oB = _
  calc
    tangentOrientationEquiv C.toLinearEquiv oB =
        tangentOrientationEquiv B.toLinearEquiv (tangentOrientationEquiv A.toLinearEquiv oB) := by
      rw [he]
      exact tangentOrientationEquiv_trans A.toLinearEquiv B.toLinearEquiv oB
    _ = tangentOrientationEquiv B.toLinearEquiv oS := congrArg (tangentOrientationEquiv B.toLinearEquiv) hA
    _ = -(nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val (φ x).val := by
      have hn := congrArg (fun q : Orientation ℝ NativeCoreBoundaryOrientation.E2 (Fin (Module.finrank ℝ NativeCoreBoundaryOrientation.E2)) => -q) hN
      have hm := congrArg (fun q : Orientation ℝ NativeCoreBoundaryOrientation.E2 (Fin (Module.finrank ℝ NativeCoreBoundaryOrientation.E2)) => -q)
        (tangentOrientationEquiv_neg B.toLinearEquiv oS)
      exact (hn.trans (hm.trans (neg_neg (tangentOrientationEquiv B.toLinearEquiv oS)))).symm
end DifferentialGeometry.Topology.ThreeManifold.Surgery
