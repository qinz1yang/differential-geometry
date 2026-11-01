import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageOfBundlesModels74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeRegistry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialResidualFaces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialStageSlim

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

local instance radialStageRowsCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier :=
  carrier.charts

local instance radialStageRows_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier :=
  carrier.smooth

local instance radialSlimsCountSubsingleton74 : Subsingleton (Fin radialSlims.count) :=
  inferInstanceAs (Subsingleton (Fin 1))

theorem radialSlimStage_slabImage_union_facePoints_subset_interior :
    radialSlimStage74.slabImage ∪ radialSlimStage74.facePoints ⊆ interior radialSlimInterval := by
  change (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∪ ∅ ⊆ interior radialSlimInterval
  simp

def radialK3Comp74 : Component radialCut74.D₃ :=
  ⟨radialSlimInterval, e1Equiv74 (-(1 / 2 : ℝ)), ⟨-(1 / 2 : ℝ), ⟨le_refl _, by norm_num⟩, rfl⟩,
    (radialK3_74_connected.connectedComponentIn ⟨-(1 / 2 : ℝ), ⟨le_refl _, by norm_num⟩,
      rfl⟩).symm⟩

theorem radialSlim_piece_range74 (j : Fin radialSlims.count) :
    range (radialSlims.piece j).map = radialSlims.union := by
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

def radialSlimCut74 : SlimCutPieces74 radialStage74 radialCut74 where
  pieces := radialSlims
  componentEquiv :=
    { toFun := fun _ => radialK3Comp74
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun j => Subsingleton.elim _ _
      right_inv := fun c => by
        apply Subtype.ext
        obtain ⟨x, hx, hc⟩ := c.2
        change radialSlimInterval = c.1
        rw [hc]
        exact (radialK3_74_connected.connectedComponentIn hx).symm }
  piece_range j := by
    rw [radialSlim_piece_range74 j]
    exact radialCut74_slimSet.symm
  shared_eq e F he := radial_shared_eq e F he

theorem radialCut74_edgeSet : radialCut74.edgeSet = radialEdgeBundle.edgePiece :=
  edgeSet_ofBundles74 radialZeros radialCuspCores radialSlimStage74 radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialK3_74_compact
    radialK3_74_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

theorem radialCut74_circleRegion : radialCut74.circleRegion = radialCircleBundle.region :=
  circleRegion_ofBundles74 radialZeros radialCuspCores radialSlimStage74 radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialK3_74_compact
    radialK3_74_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

theorem radialCut74_M₂ : radialCut74.M₂ = regionM2 radialSlims := by
  change regionM1 radialZeros radialCuspCores \
      relInt (regionM1 radialZeros radialCuspCores) radialCut74.slimSet = _
  rw [radialCut74_slimSet]
  rfl

theorem radialCut74_M₃ : radialCut74.M₃ = radialCircleBundle.region := by
  change radialCut74.M₂ \ relInt radialCut74.M₂ radialCut74.edgeSet = _
  rw [radialCut74_M₂, radialCut74_edgeSet]
  exact radial_M3_circle

theorem radialEdgeFacts74 : EdgeCutFacts74 radialStage74 radialCut74 :=
  edgeCutFacts_ofBundles74 radialZeros radialCuspCores radialSlimStage74 radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialK3_74_compact
    radialK3_74_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

def radialCircleFacts74 : CircleCutFacts74 radialStage74 radialCut74 :=
  circleCutFacts_ofBundles74 radialZeros radialCuspCores radialSlimStage74 radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialK3_74_compact
    radialK3_74_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)
    (radialCut74_M₃.trans radialCut74_circleRegion.symm)

def radialEdgeModels74 :
    EdgeComponentModels (edgeBundle74 radialStage74 radialCut74 radialEdgeFacts74) :=
  edgeModels_ofBundles74 radialZeros radialCuspCores radialSlimStage74 radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialK3_74_compact
    radialK3_74_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)
    radialEdgeComponentModels

def radialRows74 : StageCutRows74 radialStage74 radialCut74 where
  slim := radialSlimCut74
  edgeFacts := radialEdgeFacts74
  circleFacts := radialCircleFacts74
  edgeModels := radialEdgeModels74

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
