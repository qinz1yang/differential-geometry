module

public import DifferentialGeometry.Topology.Manifold.HalfClosedIntervalInclusion
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarLocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapPatchSelection
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreBall
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SelectedCoreSmoothManifolds
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarLocalDiffeomorph
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev retainedCoreCollarHalfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L B : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
variable (R : Set (ConnectedComponents (cutCore f)))
variable (b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R})
variable (hB : 0 < B) (hfit : B ≤ cuttingCollarWidth (precision b.val.1))

include hs in
theorem finiteRetainedCollarCoreMap_contMDiff :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    ContMDiff retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel ∞ (finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.val.1))
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold retainedCoreCollarHalfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let j : Ico (0 : ℝ) B → Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1)) :=
    fun q => ⟨q.val, q.property.1, q.property.2.trans_le hfit⟩
  have hj : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j :=
    contMDiff_halfClosedInterval_inclusion hB (cuttingCollarWidth_pos (hδ b.val.1)) hfit
  have h : ContMDiff retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel ∞
      (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ico (0 : ℝ) B =>
        cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b.val (q.1, j q.2)) :=
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b.val).contMDiff.comp
      (contMDiff_id.prodMap hj)
  exact (ContMDiff.subtypeVal_comp_iff (retainedCoreOpen I hdim hδ f hf hdisj R)
    (finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit)).mp h

include hs in
theorem finiteRetainedCollarCoreMap_mfderiv_bijective
    (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ico (0 : ℝ) B) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    Bijective (mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel (finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit) q) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) B) := halfClosedInterval_isManifold hB
  let hW := cuttingCollarWidth_pos (hδ b.val.1)
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1))) := halfClosedIntervalChartedSpace hW
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1))) := halfClosedInterval_isManifold hW
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold retainedCoreCollarHalfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let j : Ico (0 : ℝ) B → Ico (0 : ℝ) (cuttingCollarWidth (precision b.val.1)) :=
    fun p => ⟨p.val, p.property.1, p.property.2.trans_le hfit⟩
  let J := Prod.map (id : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) j
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b.val
  let F := finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit
  have hj : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j := contMDiff_halfClosedInterval_inclusion hB hW hfit
  have hJ : ContMDiff retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel ∞ J := contMDiff_id.prodMap hj
  have hκ : IsLocalDiffeomorph retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel ∞ κ := cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b.val
  have hF : ContMDiff retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel ∞ F := finiteRetainedCollarCoreMap_contMDiff I hdim hL hδ f hf hdisj hs R b hB hfit
  have hJbij : Bijective (mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel J q) := by
    change Bijective (mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel (Prod.map (id : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) j) q)
    rw [mfderiv_prodMap mdifferentiableAt_id (hj.mdifferentiableAt (by simp)), mfderiv_id]
    exact Function.bijective_id.prodMap (mfderiv_halfClosedInterval_inclusion_bijective hB hW hfit q.2)
  have hc := mfderiv_comp q (hκ.contMDiff.mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp))
  have hv := mfderiv_comp q
    ((contMDiff_subtype_val (I := retainedCoreCollarHalfSpaceProdModel) (U := retainedCoreOpen I hdim hδ f hf hdisj R) (n := ∞)).mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp))
  have hval : mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel (Subtype.val : retainedCore f R → cutCore f) (F q) =
      ContinuousLinearMap.id ℝ ((EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) :=
    DifferentialGeometry.mfderiv_subtype_val (I := retainedCoreCollarHalfSpaceProdModel) (retainedCoreOpen I hdim hδ f hf hdisj R) (F q)
  have hv' : mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel (κ ∘ J) q = mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel F q :=
    hv.trans (congrArg (fun A : ((EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      ((EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) => A.comp (mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel F q)) hval)
  have he : mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel F q =
      (mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel κ (J q)).comp (mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel J q) := by
    exact hv'.symm.trans hc
  change Bijective (mfderiv retainedCoreCollarHalfSpaceProdModel retainedCoreCollarHalfSpaceProdModel F q)
  rw [he]
  exact ((hκ.mfderivToContinuousLinearEquiv (by simp) (J q)).bijective).comp hJbij
end DifferentialGeometry.Topology.ThreeManifold.Surgery
