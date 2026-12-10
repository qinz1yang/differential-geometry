module

public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates

public import DifferentialGeometry.Topology.Manifold.ProductBoundaryMap
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarLocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreIntrinsicBoundary
public import DifferentialGeometry.Topology.Manifold.NativeRetainedBoundary
import all DifferentialGeometry.Topology.Manifold.NativeRetainedBoundary
import all DifferentialGeometry.Topology.Manifold.ProductBoundaryMap
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarLocalDiffeomorph
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Module Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Boundary.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
local instance FiniteCap.NativeCuttingSpheres.instHasSmoothBoundary : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary DifferentialGeometry.Manifold.ProdSpace DifferentialGeometry.Manifold.ProdModel ((𝓡 2).prod (𝓡∂ 1)) := productHalfSpaceBoundaryModel
private local instance : Nonempty (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryH ((𝓡 2).prod (𝓡∂ 1))) := show Nonempty (EuclideanSpace ℝ (Fin 2)) from inferInstance
local instance FiniteCap.NativeCuttingSpheres.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ X] :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold ((𝓡 2).prod (𝓡∂ 1)) X) := BoundaryManifold.chartedSpace (I := ((𝓡 2).prod (𝓡∂ 1)))
private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold ((𝓡 2).prod (𝓡∂ 1)) X) := BoundaryManifold.isManifold (I := ((𝓡 2).prod (𝓡∂ 1)))
def sphereNativeCollar {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ⟮𝓡 2, 𝓡 2⟯ BoundaryManifold ((𝓡 2).prod (𝓡∂ 1)) (((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ico (0 : ℝ) B)) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  exact (retainedFaceDiffeomorph hB).trans (retainedBoundaryFaceDiffeomorph hB).symm
private theorem sphereNativeCollar_apply {B : ℝ} (hB : 0 < B) (y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    (sphereNativeCollar hB y).val = (y, ⟨0, le_rfl, hB⟩) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  exact retainedBoundaryFaceDiffeomorph_symm_apply hB (retainedFaceDiffeomorph hB y)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))

def nativeCuttingSphereMap (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → BoundaryManifold ((𝓡 2).prod (𝓡∂ 1)) (cutCore f) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  exact productBoundaryMap (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b) ∘ sphereNativeCollar hB

theorem nativeCuttingSphereMap_apply (b : ι × Bool) (y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b y).val =
      cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b,y⟩ := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  change cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b (sphereNativeCollar hB y).val = _
  rw [sphereNativeCollar_apply]
  exact cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b y

theorem nativeCuttingSphereMap_contMDiff (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ContMDiff (𝓡 2) (𝓡 2) ∞ (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  exact (productBoundaryMap_contMDiff _ (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b)).comp
    (sphereNativeCollar hB).contMDiff

theorem nativeCuttingSphereMap_mfderiv_bijective (b : ι × Bool) (y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Bijective (mfderiv (𝓡 2) (𝓡 2) (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) y) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
  let hκ := cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b
  exact bijective_mfderiv_comp (𝓡 2) (𝓡 2) (𝓡 2) (sphereNativeCollar hB) (productBoundaryMap κ hκ)
    (sphereNativeCollar hB).contMDiff (productBoundaryMap_contMDiff κ hκ)
    (fun x => ((sphereNativeCollar hB).mfderivToContinuousLinearEquiv (by simp) x).bijective)
    (productBoundaryMap_mfderiv_bijective κ hκ) y

theorem nativeCuttingSphereMap_injective (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Injective (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro y z h
  have he := congrArg (fun p : BoundaryManifold ((𝓡 2).prod (𝓡∂ 1)) (cutCore f) => p.val) h
  rw [nativeCuttingSphereMap_apply, nativeCuttingSphereMap_apply] at he
  have hp := (isClosedEmbedding_cuttingSphereAttachment hδ f hf hdisj).injective he
  exact congrArg (fun q : CuttingSpheres ι => q.2) hp

theorem nativeCuttingSphereMap_isLocalDiffeomorph (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact isLocalDiffeomorph_of_injective_mfderiv _ (nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b)
    (fun y => (nativeCuttingSphereMap_mfderiv_bijective I hdim hδ f hf hdisj hs b y).injective) rfl

theorem nativeCuttingSphereMap_isOpenEmbedding (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    _root_.Topology.IsOpenEmbedding (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact _root_.Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b).continuous,
      nativeCuttingSphereMap_injective I hdim hδ f hf hdisj hs b,
      (nativeCuttingSphereMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).isOpenMap⟩

theorem nativeCuttingSphereMap_range_isClosed (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    IsClosed (range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b)) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact (isCompact_range (nativeCuttingSphereMap_contMDiff I hdim hδ f hf hdisj hs b).continuous).isClosed

theorem nativeCuttingSphereMap_ranges_disjoint :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    Pairwise (fun b c => Disjoint (range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs b))
      (range (nativeCuttingSphereMap I hdim hδ f hf hdisj hs c))) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro b c hbc
  rw [Set.disjoint_left]
  rintro p ⟨y, hy⟩ ⟨z, hz⟩
  have he := congrArg (fun q : BoundaryManifold ((𝓡 2).prod (𝓡∂ 1)) (cutCore f) => q.val) (hy.trans hz.symm)
  rw [nativeCuttingSphereMap_apply, nativeCuttingSphereMap_apply] at he
  have hp := (isClosedEmbedding_cuttingSphereAttachment hδ f hf hdisj).injective he
  exact hbc (congrArg (fun q : CuttingSpheres ι => q.1) hp)

theorem nativeCuttingSphereMap_cover :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    ∀ p : BoundaryManifold ((𝓡 2).prod (𝓡∂ 1)) (cutCore f),
      ∃ (b : ι × Bool) (y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), nativeCuttingSphereMap I hdim hδ f hf hdisj hs b y = p := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro p
  have hp := (Set.ext_iff.mp (cutCore_boundary_eq_cuttingSpheres I hdim hδ f hf hdisj hs) p.val).mp p.property
  obtain ⟨⟨b, y⟩, hby⟩ := hp
  refine ⟨b, y, Subtype.ext ?_⟩
  exact (nativeCuttingSphereMap_apply I hdim hδ f hf hdisj hs b y).trans hby
end DifferentialGeometry.Topology.ThreeManifold.Surgery
