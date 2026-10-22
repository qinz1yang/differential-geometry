import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainExitsOfRows74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainStagesCutOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem continuous_cutQ0_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    Continuous (S.chain.toGaf02ChainE.cutQ_R74 0) :=
  (gafStageQ S.F.family.toLocalChartPacketsC14.toLocalChartFamily
    S.F.family.toLocalChartPacketsC14.zero 0).starProjection.continuous.comp
    S.chain.toChain.stage_smooth.2.2.continuous

section At

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)

theorem circle_proper_at_OCL
    (Kc : Set (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen) (hK : IsCompact Kc) :
    IsCompact (Subtype.val '' ((S.closedStagesAt_OCL B hT hεr A zero).A.circle.restrictProj
      (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen ⁻¹' Kc)) := by
  have hset : Subtype.val '' ((S.closedStagesAt_OCL B hT hεr A zero).A.circle.restrictProj
      (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen ⁻¹' Kc) =
      {x | ∃ hx : x ∈ (S.closedStagesAt_OCL B hT hεr A zero).A.circle.parent,
        (S.closedStagesAt_OCL B hT hεr A zero).A.circle.proj ⟨x, hx⟩ ∈ Subtype.val '' Kc} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hx, -⟩ := (S.closedStagesAt_OCL B hT hεr A zero).A.circle.exists_of_mem_restrictParent
        y.2
      exact ⟨hx, _, hy, rfl⟩
    · rintro ⟨hx, c, hc, hcx⟩
      have hsrc : x ∈ (S.closedStagesAt_OCL B hT hεr A zero).A.circle.restrictParent
          (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen := by
        refine (S.closedStagesAt_OCL B hT hεr A zero).A.circle.mem_restrictParent_of hx ?_
        rw [← hcx]
        exact c.2
      refine ⟨⟨x, hsrc⟩, ?_, rfl⟩
      have he : (S.closedStagesAt_OCL B hT hεr A zero).A.circle.restrictProj
          (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen ⟨x, hsrc⟩ = c :=
        Subtype.ext hcx.symm
      rw [mem_preimage, he]
      exact hc
  rw [hset, stageSet_LND74 (S.closedStagesAt_OCL B hT hεr A zero).circle_ident]
  have hKι : IsCompact ((S.closedStagesAt_OCL B hT hεr A zero).ιcircle '' (Subtype.val '' Kc)) :=
    (hK.image continuous_subtype_val).image
      (S.closedStagesAt_OCL B hT hεr A zero).circle_ident.emb.continuous
  exact (hKι.isClosed.preimage S.continuous_cutQ0_OCL).isCompact.image M.ψ.continuous

theorem circle_cbase_compact_at_OCL (Htail : ClosedFdcFacts74 (S.goodCut_OCL B hT hεr)) :
    IsCompact (Subtype.val ⁻¹' (S.closedStagesAt_OCL B hT hεr A zero).cut.C₁ :
      Set (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen) := by
  have hC : IsCompact (S.goodCut_OCL B hT hεr).C₁ :=
    Htail.remainder_compact.image S.continuous_cutQ0_OCL
  let ι : (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen → S.blockSpace_R74 :=
    fun c => S.circleι_OCL c.1
  have hι : Topology.IsEmbedding ι :=
    S.circleι_isEmbedding_OCL.comp Topology.IsEmbedding.subtypeVal
  have hsub : (S.goodCut_OCL B hT hεr).C₁ ⊆ range ι := by
    intro w hw
    obtain ⟨b, rfl⟩ := S.cut_C₁_subset_OCL B hT hεr hw
    exact ⟨⟨b, trivial⟩, rfl⟩
  exact (hι.isInducing.isCompact_preimage_iff hsub).2 hC

def circleCutFactsAt_OCL (Htail : ClosedFdcFacts74 (S.goodCut_OCL B hT hεr))
    (nb : (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen →
      TopologicalSpace.Opens (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen)
    (hmem : ∀ c, c ∈ nb c)
    (tr : (c : (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen) →
      (TopologicalSpace.Opens.comap ((S.closedStagesAt_OCL B hT hεr A zero).A.circle.restrictProj
          (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen) (nb c))
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ ((nb c) × Circle))
    (hpt : ∀ c x, ((tr c x).1).val =
      (S.closedStagesAt_OCL B hT hεr A zero).A.circle.restrictProj
        (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen x.val)
    (hsat : (S.closedStagesAt_OCL B hT hεr A zero).cut.M₃ =
      (S.closedStagesAt_OCL B hT hεr A zero).cut.circleRegion) :
    CircleCutFacts74 (S.closedStagesAt_OCL B hT hεr A zero).A
      (S.closedStagesAt_OCL B hT hεr A zero).cut where
  neighborhood := nb
  mem_neighborhood := hmem
  trivialization := tr
  projection_trivialization := hpt
  proper := S.circle_proper_at_OCL B hT hεr A zero
  cbase_compact := S.circle_cbase_compact_at_OCL B hT hεr A zero Htail
  saturation := hsat

end At

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
