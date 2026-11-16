module

public import DifferentialGeometry.Geometry.Collapse.CutChoiceBaseOpens
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
public import DifferentialGeometry.Geometry.Collapse.ClosedStages

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section Cut

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem goodCut_slim_subset :
    (S.goodCut B hT hεr).K₃.carrier ⊆ range S.slimι ∧
      (S.goodCut B hT hεr).D₃.carrier ⊆ range S.slimι ∧
      S.chain.slimC3 ⊆ range S.slimι ∧
      S.chain.toChain.slimSlabImage ∪ S.chain.slimFacePoints ⊆ range S.slimι := by
  rw [S.range_slimι]
  refine ⟨(S.goodCut B hT hεr).K₃.subset_base, (S.goodCut B hT hεr).D₃.subset_base, ?_,
    ?_⟩
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · intro w hw
    obtain ⟨y, -, rfl⟩ := (S.goodCut B hT hεr).K₃_req hw
    exact y.2

def slimBsMap : S.slimBsOpens → S.chain.slimBs :=
  fun b => ⟨S.slimι b, by
    rw [← S.range_slimι]
    exact mem_range_self b⟩

theorem continuous_slimBsMap : Continuous S.slimBsMap :=
  ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

theorem slim_mem_interior {Kc : Set S.blockSpace} {x : S.slimBsOpens}
    (hx : S.slimι x ∈ Subtype.val '' interior (Subtype.val ⁻¹' Kc : Set S.chain.slimBs)) :
    x ∈ interior (S.slimι ⁻¹' Kc) := by
  obtain ⟨y, hy, hyx⟩ := hx
  have hex : S.slimBsMap x = y := Subtype.ext hyx.symm
  have h1 : x ∈ S.slimBsMap ⁻¹' interior (Subtype.val ⁻¹' Kc : Set S.chain.slimBs) := by
    rw [mem_preimage, hex]
    exact hy
  exact preimage_interior_subset_interior_preimage S.continuous_slimBsMap h1

theorem cut_K₃_req :
    S.slimι ⁻¹' S.chain.toChain.slimSlabImage ∪
        S.slimι ⁻¹' S.chain.slimFacePoints ⊆
      interior (S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier) := by
  intro x hx
  rw [← preimage_union] at hx
  exact S.slim_mem_interior ((S.goodCut B hT hεr).K₃_req hx)

theorem cut_K₃_faces :
    Disjoint (frontier (S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier))
      (S.slimι ⁻¹' S.chain.slimFacePoints) := by
  rw [Set.disjoint_left]
  intro x hxf hxF
  have hcl : IsClosed (S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier) :=
    (S.goodCut B hT hεr).K₃.isCompact_carrier.isClosed.preimage
      S.slimι_isEmbedding.continuous
  have hxK : x ∈ S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier :=
    hcl.closure_subset (frontier_subset_closure hxf)
  have hint : S.slimι x ∈ Subtype.val '' interior (Subtype.val ⁻¹'
      (S.goodCut B hT hεr).K₃.carrier : Set S.chain.slimBs) := by
    by_contra hn
    exact Set.disjoint_left.mp (S.goodCut B hT hεr).K₃_faces ⟨hxK, hn⟩ hxF
  exact hxf.2 (S.slim_mem_interior hint)

theorem cut_edgeBaseOpen_empty
    (h : (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ : Set ↥(S.chain.toChain.finalBase 1)) =
      ∅) : (S.goodCut B hT hεr).edgeBaseOpens = ⊥ := by
  have hC : (S.goodCut B hT hεr).C₂ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have hwW : w ∈ S.chain.toChain.finalBase 1 :=
      (S.chain.toStageChainWithPlanes.cutC2_subset _ hw).1
    have hmem : (⟨w, hwW⟩ : ↥(S.chain.toChain.finalBase 1)) ∈
        (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ : Set ↥(S.chain.toChain.finalBase 1)) :=
      hw
    rw [h] at hmem
    exact hmem
  have hE := (S.goodCut B hT hεr).edgeBaseOpen_empty hC
  apply TopologicalSpace.Opens.ext
  ext w
  change w.1 ∈ (S.goodCut B hT hεr).edgeBaseOpen ↔ w ∈ (∅ : Set _)
  rw [hE]
  exact ⟨fun hw => absurd hw (notMem_empty _), fun hw => absurd hw (notMem_empty _)⟩

def cutAt (A : SmoothStageBases S) (Zr : ZeroDomains W) :
    CutChoice (assembleStages M Zr (S.slimStage A) (S.edgeStageProjection A)
      (S.circleStage A)) where
  K₃ := S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier
  D₃ := S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier
  C₂ := (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ : Set ↥(S.chain.toChain.finalBase 1))
  C₁ := S.circleι ⁻¹' (S.goodCut B hT hεr).C₁
  edgeBaseOpen := (S.goodCut B hT hεr).edgeBaseOpens
  circleBaseOpen := ⊤
  K₃_compact := (S.slimι_isEmbedding.isInducing.isCompact_preimage_iff
    (S.goodCut_slim_subset B hT hεr).1).2 (S.goodCut B hT hεr).K₃.isCompact_carrier
  D₃_compact := (S.slimι_isEmbedding.isInducing.isCompact_preimage_iff
    (S.goodCut_slim_subset B hT hεr).2.1).2 (S.goodCut B hT hεr).D₃.isCompact_carrier
  D₃_eq := by
    change S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier =
      S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier ∩
        S.slimι ⁻¹' S.chain.slimC3
    rw [(S.goodCut B hT hεr).D₃_eq, preimage_inter]
  K₃_req := S.cut_K₃_req B hT hεr
  K₃_faces := S.cut_K₃_faces B hT hεr
  C₂_sub := fun _ hw => (S.goodCut B hT hεr).edgeBaseOpen_sub hw
  C₁_sub := fun _ _ => trivial
  edgeBaseOpen_empty := S.cut_edgeBaseOpen_empty B hT hεr

theorem cut_C₂_image :
    Subtype.val '' (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ :
      Set ↥(S.chain.toChain.finalBase 1)) = (S.goodCut B hT hεr).C₂ := by
  rw [Subtype.image_preimage_coe]
  exact inter_eq_right.mpr fun w hw => (S.chain.toStageChainWithPlanes.cutC2_subset _ hw).1

theorem cut_C₁_subset : (S.goodCut B hT hεr).C₁ ⊆ range S.circleι := by
  rw [S.range_circleι, ← (S.goodCut_bases B hT hεr).2.2]
  exact (S.goodCut B hT hεr).circleBaseOpen_sub

theorem cut_circleOpen :
    S.circleι '' ((⊤ : TopologicalSpace.Opens S.circleBsOpens) : Set _) =
      (S.goodCut B hT hεr).circleBaseOpen := by
  rw [TopologicalSpace.Opens.coe_top, image_univ, S.range_circleι,
    (S.goodCut_bases B hT hεr).2.2]

theorem cut_D₃_image :
    S.slimι '' (S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier) =
      (S.goodCut B hT hεr).D₃.carrier :=
  image_preimage_eq_of_subset (S.goodCut_slim_subset B hT hεr).2.1

def closedStagesAt (A : SmoothStageBases S) (zero : ZeroDomainExit S) :
    ClosedStageGeometry (S.goodCut B hT hεr) zero where
  slim := S.slimStage A
  edge := S.edgeStageProjection A
  circle := S.circleStage A
  ιslim := S.slimι
  ιedge := fun b : ↥(S.chain.toChain.finalBase 1) => (b : S.blockSpace)
  ιcircle := S.circleι
  slim_ident := S.slimStage_ident A
  edge_ident := S.edgeStage_ident A
  circle_ident := S.circleStage_ident A B hT hεr
  slim_C₃ := image_preimage_eq_of_subset (S.goodCut_slim_subset B hT hεr).2.2.1
  slim_slab := image_preimage_eq_of_subset
    (subset_union_left.trans (S.goodCut_slim_subset B hT hεr).2.2.2)
  slim_faces := image_preimage_eq_of_subset
    (subset_union_right.trans (S.goodCut_slim_subset B hT hεr).2.2.2)
  edge_height := fun _ => rfl
  edge_level := rfl
  cut := S.cutAt B hT hεr A zero.rows
  cut_K₃ := image_preimage_eq_of_subset (S.goodCut_slim_subset B hT hεr).1
  cut_D₃ := S.cut_D₃_image B hT hεr
  cut_C₂ := S.cut_C₂_image B hT hεr
  cut_C₁ := image_preimage_eq_of_subset (S.cut_C₁_subset B hT hεr)
  cut_edgeOpen := (S.goodCut B hT hεr).edgeBaseOpens_val
  cut_circleOpen := S.cut_circleOpen B hT hεr
  comp := (actualComponentEquiv S.slimι S.slimι_isEmbedding
      (S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier)).trans
    (actualComponentEquivOfEq (S.cut_D₃_image B hT hεr))
  comp_eq := fun c => (actualComponentEquivOfEq_val (S.cut_D₃_image B hT hεr)
    (actualComponentEquiv S.slimι S.slimι_isEmbedding _ c)).symm

theorem closedStagesAt_A (A : SmoothStageBases S) (zero : ZeroDomainExit S) :
    (S.closedStagesAt B hT hεr A zero).A =
      assembleStages M zero.rows (S.slimStage A) (S.edgeStageProjection A) (S.circleStage A) :=
  rfl

end Cut

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
