module

public import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem continuous_circleCutProjection (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Continuous (S.chain.toStageChainWithPlanes.cutQ 0) :=
  (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection.continuous.comp
    S.chain.toChain.stage_smooth.2.2.continuous

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem circle_proper
    (Kc : Set (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen) (hK : IsCompact Kc) :
    IsCompact (Subtype.val '' ((S.closedStagesAt B hT hεr A zero).A.circle.restrictProj
      (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen ⁻¹' Kc)) := by
  have hset : Subtype.val '' ((S.closedStagesAt B hT hεr A zero).A.circle.restrictProj
      (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen ⁻¹' Kc) =
      {x | ∃ hx : x ∈ (S.closedStagesAt B hT hεr A zero).A.circle.parent,
        (S.closedStagesAt B hT hεr A zero).A.circle.proj ⟨x, hx⟩ ∈ Subtype.val '' Kc} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hx, -⟩ := (S.closedStagesAt B hT hεr A zero).A.circle.exists_of_mem_restrictParent
        y.2
      exact ⟨hx, _, hy, rfl⟩
    · rintro ⟨hx, c, hc, hcx⟩
      have hsrc : x ∈ (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent
          (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen := by
        refine (S.closedStagesAt B hT hεr A zero).A.circle.mem_restrictParent_of hx ?_
        rw [← hcx]
        exact c.2
      refine ⟨⟨x, hsrc⟩, ?_, rfl⟩
      have he : (S.closedStagesAt B hT hεr A zero).A.circle.restrictProj
          (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen ⟨x, hsrc⟩ = c :=
        Subtype.ext hcx.symm
      rw [mem_preimage, he]
      exact hc
  rw [hset, stageSet (S.closedStagesAt B hT hεr A zero).circle_ident]
  have hKι : IsCompact ((S.closedStagesAt B hT hεr A zero).ιcircle '' (Subtype.val '' Kc)) :=
    (hK.image continuous_subtype_val).image
      (S.closedStagesAt B hT hεr A zero).circle_ident.emb.continuous
  exact (hKι.isClosed.preimage S.continuous_circleCutProjection).isCompact.image M.ψ.continuous

theorem circle_cbase_compact (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    IsCompact (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₁ :
      Set (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen) := by
  have hC : IsCompact (S.goodCut B hT hεr).C₁ :=
    Htail.remainder_compact.image S.continuous_circleCutProjection
  let ι : (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen → S.blockSpace :=
    fun c => S.circleι c.1
  have hι : Topology.IsEmbedding ι :=
    S.circleι_isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hsub : (S.goodCut B hT hεr).C₁ ⊆ range ι := by
    intro w hw
    obtain ⟨b, rfl⟩ := S.cut_C₁_subset B hT hεr hw
    exact ⟨⟨b, trivial⟩, rfl⟩
  exact (hι.isInducing.isCompact_preimage_iff hsub).2 hC

def circleCutFactsAt (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (nb : (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen →
      TopologicalSpace.Opens (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen)
    (hmem : ∀ c, c ∈ nb c)
    (tr : (c : (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen) →
      (TopologicalSpace.Opens.comap ((S.closedStagesAt B hT hεr A zero).A.circle.restrictProj
          (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen) (nb c))
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ ((nb c) × Circle))
    (hpt : ∀ c x, ((tr c x).1).val =
      (S.closedStagesAt B hT hεr A zero).A.circle.restrictProj
        (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen x.val)
    (hsat : (S.closedStagesAt B hT hεr A zero).cut.M₃ =
      (S.closedStagesAt B hT hεr A zero).cut.circleRegion) :
    CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut where
  neighborhood := nb
  mem_neighborhood := hmem
  trivialization := tr
  projection_trivialization := hpt
  proper := S.circle_proper B hT hεr A zero
  cbase_compact := S.circle_cbase_compact B hT hεr A zero Htail
  saturation := hsat

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
