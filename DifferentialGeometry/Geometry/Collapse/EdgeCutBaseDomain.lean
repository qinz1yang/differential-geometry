module

public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Topology.Manifold.Boundary

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe u v w

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {X : Type v} {Bs : Type w} [TopologicalSpace Bs] {W : CompactCarrier.{u}} {n : ℕ}
  {E : BoundaryTori W n}

theorem edgeSublevelSet {ψ : X ≃ W.Carrier} {A : SmoothDecompositionGeometry W E}
    {D : CutChoice A} {q : X → Bs} {ι : A.edge.Base → Bs} {U : Set X} {Hs : X → ℝ}
    {lvl : ℝ} (hid : StageIdentU ψ A.edge.toSmoothSubmersion q ι U)
    (hH : ∀ x : A.edge.parent, A.edge.height x = Hs (ψ.symm x)) (hlvl : A.edge.level = lvl)
    (Kc : Set D.edgeBaseOpen) :
    Subtype.val '' {x : D.edgeSource | A.edge.restrictProj D.edgeBaseOpen x ∈ Kc ∧
        D.edgeHeight x ≤ A.edge.level} =
      ψ '' (U ∩ {p | q p ∈ ι '' (Subtype.val '' Kc) ∧ Hs p ≤ lvl}) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hK, hh⟩, rfl⟩
    obtain ⟨hx, -⟩ := A.edge.exists_of_mem_restrictParent x.2
    have hxU : (x : W.Carrier) ∈ ψ '' U := hid.parent_eq ▸ hx
    obtain ⟨u, hu, hux⟩ := hxU
    have hq : ι (A.edge.proj (A.edge.restrictIncl D.edgeBaseOpen x)) = q u := by
      rw [hid.proj_eq]
      change q (ψ.symm (x : W.Carrier)) = q u
      rw [← hux, ψ.symm_apply_apply]
    have hHu : Hs u ≤ lvl := by
      have h1 := hH (A.edge.restrictIncl D.edgeBaseOpen x)
      change A.edge.height (A.edge.restrictIncl D.edgeBaseOpen x) ≤ A.edge.level at hh
      rw [h1, hlvl] at hh
      change Hs (ψ.symm (x : W.Carrier)) ≤ lvl at hh
      rwa [← hux, ψ.symm_apply_apply] at hh
    exact ⟨u, ⟨hu, ⟨_, ⟨_, hK, rfl⟩, hq⟩, hHu⟩, hux⟩
  · rintro ⟨u, ⟨hu, ⟨b, ⟨c, hc, rfl⟩, hb⟩, hHs⟩, rfl⟩
    have hx : ψ u ∈ A.edge.parent := by
      rw [← SetLike.mem_coe, hid.parent_eq]
      exact mem_image_of_mem ψ hu
    have hp : A.edge.proj ⟨ψ u, hx⟩ = c.1 := by
      apply hid.emb.injective
      rw [hid.proj_eq]
      change q (ψ.symm (ψ u)) = ι c.1
      rw [ψ.symm_apply_apply]
      exact hb.symm
    have hsrc : ψ u ∈ D.edgeSource := by
      refine A.edge.mem_restrictParent_of hx ?_
      rw [hp]
      exact c.2
    refine ⟨⟨ψ u, hsrc⟩, ⟨?_, ?_⟩, rfl⟩
    · have he : A.edge.restrictProj D.edgeBaseOpen ⟨ψ u, hsrc⟩ = c := Subtype.ext hp
      rw [he]
      exact hc
    · change A.edge.height (A.edge.restrictIncl D.edgeBaseOpen ⟨ψ u, hsrc⟩) ≤ A.edge.level
      rw [hH, hlvl]
      change Hs (ψ.symm (ψ u)) ≤ lvl
      rwa [ψ.symm_apply_apply]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

theorem isSmoothEmbedding_comp_closedModel {W : CompactCarrier.{u}} {N₀ : Type*}
    [TopologicalSpace N₀] [ChartedSpace E3 N₀]
    (e : N₀ ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier) {φ : ClosedCell 2 → N₀}
    (hφ : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ) :
    IsSmoothEmbedding (𝓡∂ 2) W.model ∞ (e ∘ φ) := by
  have hs₀ : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h1
  have hs₀I : ∀ v : EuclideanSpace ℝ (Fin 2),
      v + EuclideanSpace.single 1 1 ∈ range (𝓡∂ 2) ↔ v ∈ range (𝓡∂ 2) := by
    intro v
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp
  cases W with
  | mk k C o =>
    cases k
    · exact hφ.diffeomorph_comp e
    · exact hφ.diffeomorph_comp_toHalfSpace _ hs₀ hs₀I e

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem continuous_edgeCutProjection (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Continuous (S.chain.toStageChainWithPlanes.cutQ 1) :=
  (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 1).starProjection.continuous.comp
    S.chain.toChain.stage_smooth.2.2.continuous

theorem continuous_height (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Continuous S.toE.toRowsSource.height := by
  have h : S.toE.toRowsSource.height = S.edgeHeightW ∘ M.ψ := by
    funext p
    change _ = S.toE.toRowsSource.height (M.ψ.symm (M.ψ p))
    rw [M.ψ.symm_apply_apply]
  rw [h]
  exact S.edgeHeightW_smooth.continuous.comp M.ψ.continuous

theorem isCompact_edgeSublevel (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    {Kb : Set S.blockSpace} (hK : IsCompact Kb) :
    IsCompact {p : M.X | S.chain.toStageChainWithPlanes.cutQ 1 p ∈ Kb ∧
      S.toE.toRowsSource.height p ≤ R.edgeLevel} :=
  ((hK.isClosed.preimage S.continuous_edgeCutProjection).inter
    (isClosed_le S.continuous_height continuous_const)).isCompact

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem edge_sublevel_eq_image (Kc : Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) :
    Subtype.val '' {x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource |
        (S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
          (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen x ∈ Kc ∧
        (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x ≤
          (S.closedStagesAt B hT hεr A zero).A.edge.level} =
      M.ψ '' {p | S.chain.toStageChainWithPlanes.cutQ 1 p ∈
          (S.closedStagesAt B hT hεr A zero).ιedge '' (Subtype.val '' Kc) ∧
        S.toE.toRowsSource.height p ≤ R.edgeLevel} := by
  refine (edgeSublevelSet (S.closedStagesAt B hT hεr A zero).edge_ident
    (S.closedStagesAt B hT hεr A zero).edge_height
    (S.closedStagesAt B hT hεr A zero).edge_level Kc).trans ?_
  apply congrArg (fun t : Set M.X => M.ψ '' t)
  refine inter_eq_right.mpr fun p hp => S.goodCut_edge_local B hT hεr ?_ hp.2
  rw [← (S.closedStagesAt B hT hεr A zero).cut_edgeOpen]
  obtain ⟨b, ⟨c, -, rfl⟩, hb⟩ := hp.1
  exact ⟨c.1, c.2, hb⟩

theorem edge_proper (Kc : Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen)
    (hK : IsCompact Kc) :
    IsCompact (Subtype.val '' {x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource |
        (S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
          (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen x ∈ Kc ∧
        (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x ≤
          (S.closedStagesAt B hT hεr A zero).A.edge.level}) := by
  exact Eq.mpr (congrArg IsCompact (S.edge_sublevel_eq_image B hT hεr A zero Kc))
    ((S.isCompact_edgeSublevel ((hK.image continuous_subtype_val).image
      (S.closedStagesAt B hT hεr A zero).edge_ident.emb.continuous)).image M.ψ.continuous)

theorem edge_fibre_disk (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (c : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) :
    ∃ φ : ClosedCell 2 → W.Carrier, IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ ∧
      range φ = Subtype.val '' {x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource |
        (S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
          (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen x = c ∧
        (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x ≤
          (S.closedStagesAt B hT hεr A zero).A.edge.level} := by
  have hc : (S.closedStagesAt B hT hεr A zero).ιedge c.1 ∈
      (S.goodCut B hT hεr).edgeBaseOpen := by
    rw [← (S.closedStagesAt B hT hεr A zero).cut_edgeOpen]
    exact mem_image_of_mem _ c.2
  obtain ⟨φ, hφ, hr, -⟩ := S.goodCut_edge_disk B hT hNb hcw hεr hc
  refine ⟨M.ψ ∘ φ, isSmoothEmbedding_comp_closedModel M.ψ hφ, ?_⟩
  have h := S.edge_sublevel_eq_image B hT hεr A zero {c}
  simp only [image_singleton] at h
  exact (range_comp M.ψ φ).trans
    ((congrArg (fun t : Set M.X => M.ψ '' t) hr).trans h.symm)

theorem goodCut_C₂_compact (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    IsCompact (S.goodCut B hT hεr).C₂ :=
  Htail.edge_compact.image S.continuous_edgeCutProjection

theorem edge_cbase_compact (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    IsCompact (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
      Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) := by
  let ι : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen → S.blockSpace :=
    fun c => (S.closedStagesAt B hT hεr A zero).ιedge c.1
  have hι : Topology.IsEmbedding ι :=
    (S.closedStagesAt B hT hεr A zero).edge_ident.emb.comp Topology.IsEmbedding.subtypeVal
  have hmem : ∀ x, x ∈ (S.closedStagesAt B hT hεr A zero).cut.C₂ ↔
      (S.closedStagesAt B hT hεr A zero).ιedge x ∈ (S.goodCut B hT hεr).C₂ := fun x => by
    rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂,
      (S.closedStagesAt B hT hεr A zero).edge_ident.emb.injective.mem_set_image]
  have hsub : (S.goodCut B hT hεr).C₂ ⊆ range ι := by
    intro w hw
    rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    exact ⟨⟨b, (S.closedStagesAt B hT hεr A zero).cut.C₂_sub hb⟩, rfl⟩
  have hpre : (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
      Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) = ι ⁻¹' (S.goodCut B hT hεr).C₂ :=
    Set.ext fun _ => (mem_preimage.trans (hmem _)).trans mem_preimage.symm
  rw [hpre]
  exact (hι.isInducing.isCompact_preimage_iff hsub).2 (S.goodCut_C₂_compact B hT hεr Htail)

theorem edgeCutFactsAt (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (rank_two : ∀ x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource,
      (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
        (mfderiv W.model (𝓡 1) ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
            (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) x v,
          mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x v))
    (cbase_domain : ∀ c ∈ frontier (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
        Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen),
      ∃ U : TopologicalSpace.Opens (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen, c ∈ U ∧
        ∃ φ : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen → ℝ,
          ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
          (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
            Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) ∩ U =
            {c' | c' ∈ U ∧ 0 ≤ φ c'}) :
    EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut where
  rank_two := rank_two
  proper := S.edge_proper B hT hεr A zero
  fibre_disk := S.edge_fibre_disk B hT hεr A zero hNb hcw
  cbase_compact := S.edge_cbase_compact B hT hεr A zero Htail
  cbase_domain := cbase_domain

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end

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

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem goodCut_edgeSet :
    S.chain.toStageChainWithPlanes.outsideSlimPieceInterior (S.goodCut B hT hεr).K₃.carrier ∩
        Subtype.val '' {x : S.chain.toStageChainWithPlanes.edgeSource |
          S.chain.toStageChainWithPlanes.edgeHeight x ≤ 4 * R.later.excl.Δ} =
      (S.goodCut B hT hεr).edgeSet := by
  have hreg := S.chain.toStageChainWithPlanes.edgeRegion_eq_sublevel
  ext x
  constructor
  · rintro ⟨hM, ⟨y, hy, rfl⟩⟩
    refine ⟨hM, ?_⟩
    rw [hreg]
    exact ⟨S.chain.toStageChainWithPlanes.edgeSource_mem y.2, hy⟩
  · intro hx
    have hx2 := hx.2
    rw [hreg] at hx2
    have hh : S.toE.toRowsSource.height x ≤ R.edgeLevel := by
      rw [S.height_eq]
      exact hx2.2
    have hU := S.goodCut_edge_local B hT hεr
      ((S.goodCut B hT hεr).edgeBaseOpen_sub ⟨x, hx, rfl⟩) hh
    exact ⟨hx.1, ⟨x, ⟨hU, hx2.1.2⟩⟩, hx2.2, rfl⟩

theorem goodCut_hcpt (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    IsCompact (S.chain.toStageChainWithPlanes.outsideSlimPieceInterior (S.goodCut B hT hεr).K₃.carrier ∩
      Subtype.val '' {x : S.chain.toStageChainWithPlanes.edgeSource |
        S.chain.toStageChainWithPlanes.edgeHeight x ≤ 4 * R.later.excl.Δ}) := by
  rw [S.goodCut_edgeSet B hT hεr]
  exact Htail.edge_compact

variable (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem cut_C₂ {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K))}
    {hεr : εr < 1 / 2} {y : ↥(S.chain.toChain.finalBase 1)}
    (hy : y ∈ S.chain.toStageChainWithPlanes.edgeBaseOpens) :
    (y : S.blockSpace) ∈ (S.goodCut B hT hεr).C₂ ↔
      (⟨y, hy⟩ : S.chain.toStageChainWithPlanes.edgeBaseOpens) ∈ S.chain.toStageChainWithPlanes.edgeProj ''
        {x : S.chain.toStageChainWithPlanes.edgeSource |
          (x : M.X) ∈ S.chain.toStageChainWithPlanes.outsideSlimPieceInterior (S.goodCut B hT hεr).K₃.carrier ∧
            S.chain.toStageChainWithPlanes.edgeHeight x ≤ 4 * R.later.excl.Δ} := by
  constructor
  · rintro ⟨x', hx', hq⟩
    have hx'' : x' ∈ (S.goodCut B hT hεr).edgeSet := hx'
    rw [← S.goodCut_edgeSet B hT hεr] at hx''
    obtain ⟨hM, ⟨z, hz, rfl⟩⟩ := hx''
    exact ⟨z, ⟨hM, hz⟩, Subtype.ext (Subtype.ext hq)⟩
  · rintro ⟨z, ⟨hM, hz⟩, hzy⟩
    have hz' : (z : M.X) ∈ (S.goodCut B hT hεr).edgeSet := by
      rw [← S.goodCut_edgeSet B hT hεr]
      exact ⟨hM, ⟨z, hz, rfl⟩⟩
    refine ⟨z, hz', ?_⟩
    have h1 := congrArg (fun c : S.chain.toStageChainWithPlanes.edgeBaseOpens =>
      ((c : ↥(S.chain.toChain.finalBase 1)) : S.blockSpace)) hzy
    exact h1

theorem edge_cbase_domain (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    ∀ c ∈ frontier (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
        Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen),
      ∃ U : TopologicalSpace.Opens (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen, c ∈ U ∧
        ∃ φ : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen → ℝ,
          ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
          (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
            Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) ∩ U =
            {c' | c' ∈ U ∧ 0 ≤ φ c'} := by
  have hmem : ∀ x, x ∈ (S.closedStagesAt B hT hεr A zero).cut.C₂ ↔
      (S.closedStagesAt B hT hεr A zero).ιedge x ∈ (S.goodCut B hT hεr).C₂ := fun x => by
    rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂,
      (S.closedStagesAt B hT hεr A zero).edge_ident.emb.injective.mem_set_image]
  by_cases hC2 : (S.goodCut B hT hεr).C₂ = ∅
  · intro c hc
    exfalso
    have hCb : (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
        Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun c' hc' => ?_
      let b : ↥(S.chain.toChain.finalBase 1) := c'.1
      have h1 : (b : S.blockSpace) ∈ (S.goodCut B hT hεr).C₂ := (hmem _).1 (mem_preimage.1 hc')
      rw [hC2] at h1
      exact h1
    rw [hCb, frontier_empty] at hc
    exact hc
  · have hV : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen =
        S.chain.toStageChainWithPlanes.edgeBaseOpens := by
      apply TopologicalSpace.Opens.ext
      ext w
      let b : ↥(S.chain.toChain.finalBase 1) := w
      change (b : S.blockSpace) ∈ (S.goodCut B hT hεr).edgeBaseOpen ↔
        (b : S.blockSpace) ∈ edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
      rw [(S.goodCut_bases B hT hεr).2.1 hC2]
      exact ⟨fun h => h.2, fun h => ⟨b.2, h⟩⟩
    obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec hεr
    have hE := R.edpE_numerics hT hNb hcw
    have h := S.chain.edgeCompactDomain A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1
      hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
      R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.2 (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr) hD hKs hKF
      (S.goodCut_D₃_reg B hT hεr) (S.goodCut_D₃_bdry B hT hεr)
      (S.goodCut_hcpt B hT hεr Htail)
    exact DifferentialGeometry.Topology.boundaryChart_iff_of_open_eq hV
      (fun y hy => mem_preimage.trans ((hmem _).trans
        (cut_C₂ (S := S) (B := B) (hT := hT) (hεr := hεr) (y := y) (hV ▸ hy)))) h.2.2

theorem edgeCutFactsAt2 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (rank_two : ∀ x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource,
      (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
        (mfderiv W.model (𝓡 1) ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
            (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) x v,
          mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x v)) :
    EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut :=
  S.edgeCutFactsAt B hT hεr A zero hNb hcw Htail rank_two
    (S.edge_cbase_domain B hT hεr A zero hNb hcw Htail)

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
