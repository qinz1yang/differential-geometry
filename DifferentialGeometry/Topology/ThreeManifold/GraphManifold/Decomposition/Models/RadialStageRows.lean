module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeModelsFromBundles
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialResidualFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialStageSlim
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

local instance radialStageRowsCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier :=
  carrier.charts

local instance radialStageRows_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier :=
  carrier.smooth

local instance radialSlims_count_subsingleton : Subsingleton (Fin RadialTorusSlimCores.radialSlims.count) :=
  inferInstanceAs (Subsingleton (Fin 1))

theorem radialSlimStage_slabImage_union_facePoints_subset_interior :
    radialSlimStage.slabImage ∪ radialSlimStage.facePoints ⊆ interior radialSlimInterval := by
  change (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∪ ∅ ⊆ interior radialSlimInterval
  simp

def radialSlimComponent : Component radialCut.D₃ :=
  ⟨radialSlimInterval, radialSlimCoordinateLinearEquiv (-(1 / 2 : ℝ)), ⟨-(1 / 2 : ℝ), ⟨le_refl _, by norm_num⟩, rfl⟩,
    (radialSlimInterval_preconnected.connectedComponentIn ⟨-(1 / 2 : ℝ), ⟨le_refl _, by norm_num⟩,
      rfl⟩).symm⟩

theorem radialSlim_piece_range (j : Fin RadialTorusSlimCores.radialSlims.count) :
    range (RadialTorusSlimCores.radialSlims.piece j).map = RadialTorusSlimCores.radialSlims.union := by
  have hj : j = ⟨0, by decide⟩ := Subsingleton.elim _ _
  subst hj
  ext x
  constructor
  · intro hx
    exact mem_iUnion.2 ⟨⟨0, by decide⟩, hx⟩
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have hk' : k = ⟨0, by decide⟩ := Subsingleton.elim _ _
    subst hk'
    exact hk

def radialSlimCut : SlimCutPieces radialStage radialCut where
  pieces := RadialTorusSlimCores.radialSlims
  componentEquiv :=
    { toFun := fun _ => radialSlimComponent
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun j => Subsingleton.elim _ _
      right_inv := fun c => by
        apply Subtype.ext
        obtain ⟨x, hx, hc⟩ := c.2
        change radialSlimInterval = c.1
        rw [hc]
        exact (radialSlimInterval_preconnected.connectedComponentIn hx).symm }
  piece_range j := by
    rw [radialSlim_piece_range j]
    exact radialCut_slimSet.symm
  shared_eq e F he := radial_shared_eq e F he

theorem radialCut_edgeSet : radialCut.edgeSet = RadialEdgeBundle.radialEdgeBundle.edgePiece :=
  edgeSet_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

theorem radialCut_circleRegion : radialCut.circleRegion = radialCircleBundle.region :=
  circleRegion_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

theorem radialCut_slimRegion_eq : radialCut.M₂ = slimExcisedRegion RadialTorusSlimCores.radialSlims := by
  change zeroCuspComplement RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores \
      Topology.relInterior (zeroCuspComplement RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores) radialCut.slimSet = _
  rw [radialCut_slimSet]
  rfl

theorem radialCut_thirdRegion_eq_circleRegion : radialCut.M₃ = radialCircleBundle.region := by
  change radialCut.M₂ \ Topology.relInterior radialCut.M₂ radialCut.edgeSet = _
  rw [radialCut_slimRegion_eq, radialCut_edgeSet]
  exact radialThirdRegion_eq_circleRegion

theorem radialEdge_cutFacts : EdgeCutFacts radialStage radialCut :=
  edgeCutFacts_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

def radialCircleFacts : CircleCutFacts radialStage radialCut :=
  circleCutFactsOfBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)
    (radialCut_thirdRegion_eq_circleRegion.trans radialCut_circleRegion.symm)

def radialEdgeModels :
    EdgeComponentModels (edgeBundleOfCut radialStage radialCut radialEdge_cutFacts) :=
  edgeModelsOfBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)
    radialEdgeComponentModels

def radialCutRows : CutRows radialStage radialCut where
  slim := radialSlimCut
  edgeFacts := radialEdge_cutFacts
  circleFacts := radialCircleFacts
  edgeModels := radialEdgeModels

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
