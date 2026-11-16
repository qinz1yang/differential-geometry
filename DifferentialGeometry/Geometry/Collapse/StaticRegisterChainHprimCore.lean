module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHorizontalDisks
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageHprim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem edgeBlockProj_of_proj
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (x : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source) :
    S.chain.toStageChainWithPlanes.edgeValB
      (TopologicalSpace.Opens.inclusion (S.edgeBaseOpen_le B hT hεr)
        ((edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).proj x)) =
      S.chain.toStageChainWithPlanes.edgeBlockProj (M.ψ.symm x.1) :=
  (S.closedStagesAt B hT hεr A zero).edge_ident.proj_eq
    ⟨x.1, (S.closedStagesAt B hT hεr A zero).A.edge.restrictParent_le _ x.2⟩

theorem edgeSource_of_fibre
    (c : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) {y : M.X}
    (hq : S.chain.toStageChainWithPlanes.cutQ 1 y = (S.closedStagesAt B hT hεr A zero).ιedge c.1)
    (hH : S.toE.toRowsSource.height y ≤
      (S.closedStagesAt B hT hεr A zero).A.edge.level) :
    y ∈ S.chain.edgeSource ∧ S.chain.edgeHeightGlobal y ≤ 4 * R.later.excl.Δ ∧
      y ∈ S.chain.toStageChainWithPlanes.edgeRegion := by
  have hyT : S.chain.edgeHeightGlobal y ≤ 4 * R.later.excl.Δ := by
    have h1 : S.toE.toRowsSource.height y ≤ R.edgeLevel := by
      rw [← (S.closedStagesAt B hT hεr A zero).edge_level]
      exact hH
    rw [S.height_eq, ClosedStaticRegister.edgeLevel] at h1
    exact h1
  have hcB : (c.1 : S.chain.toChain.finalBase 1) ∈
      S.chain.toStageChainWithPlanes.edgeBaseOpens := S.edgeBaseOpen_le B hT hεr c.2
  have hR : S.chain.toStageChainWithPlanes.cutQ 1 y ∈
      edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections := by
    rw [hq]
    exact hcB
  have hysrc : y ∈ S.chain.edgeSource :=
    S.chain.toStageChainWithPlanes.mem_edgeSource R.two_le_Δ hR hyT
  exact ⟨hysrc, hyT, S.chain.mem_edgeRegion_of_source hysrc hyT⟩

theorem disk_eq_image
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (c : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base) :
    (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).disk c =
      M.ψ.toEquiv '' {y | S.chain.toStageChainWithPlanes.cutQ 1 y =
          (S.closedStagesAt B hT hεr A zero).ιedge c.1 ∧
        S.toE.toRowsSource.height y ≤
          (S.closedStagesAt B hT hεr A zero).A.edge.level} :=
  edgeBundle_disk_eq (S.closedStagesAt B hT hεr A zero).cut M.ψ.toEquiv
    (S.chain.toStageChainWithPlanes.cutQ 1) (S.closedStagesAt B hT hεr A zero).ιedge
    S.toE.toRowsSource.height F
    (S.closedStagesAt B hT hεr A zero).edge_ident.proj_eq
    (S.closedStagesAt B hT hεr A zero).edge_ident.emb.injective
    (S.edge_parent_of_below B hT hεr A zero)
    (S.closedStagesAt B hT hεr A zero).edge_height c

variable {S B hT hεr A zero} in
theorem mem_cbase_iff_disk (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    {Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut} {c : Rw.edge.Base} :
    c ∈ Rw.edge.cbase ↔
      ∃ x ∈ Rw.edge.disk c, x ∈ (S.closedStagesAt B hT hεr A zero).cut.M₂ := by
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := Rw.disk_nonempty c
    refine ⟨x, hx, ?_⟩
    obtain ⟨z, ⟨hzc, hzh⟩, rfl⟩ := hx
    have hedge : (z : W.Carrier) ∈ Rw.edge.edgePiece := ⟨z, ⟨hzc ▸ hc, hzh⟩, rfl⟩
    rw [Rw.edgePiece_eq] at hedge
    exact (S.cut_cover_facts B hT hεr A zero
      (S.goodCut_edgeSet_eq B hT hεr hNb hcw)).edgeSet_subset_M₂ hedge
  · rintro ⟨x, hx, hxM⟩
    have hx' := hx
    rw [S.disk_eq_image B hT hεr A zero Rw.edgeFacts c] at hx'
    obtain ⟨y, ⟨hq, hH⟩, rfl⟩ := hx'
    have hx2 := hx
    obtain ⟨-, -, hyR⟩ := S.edgeSource_of_fibre B hT hεr A zero c hq hH
    have hyM : y ∈ (S.goodCut B hT hεr).M₂ := by
      rw [S.cut_M₂_eq_image B hT hεr A zero] at hxM
      obtain ⟨y', hy', hyy'⟩ := hxM
      rwa [← M.ψ.injective hyy']
    have hyE : y ∈ (S.goodCut B hT hεr).edgeSet := ⟨hyM, hyR⟩
    have hxE : M.ψ.toEquiv y ∈ (S.closedStagesAt B hT hεr A zero).cut.edgeSet := by
      rw [S.cut_edgeSet_eq_image B hT hεr A zero (S.goodCut_edgeSet_eq B hT hεr hNb hcw)]
      exact ⟨y, hyE, rfl⟩
    rw [← Rw.edgePiece_eq] at hxE
    obtain ⟨z, ⟨hzc, -⟩, hzx⟩ := hxE
    obtain ⟨z', ⟨hz'c, -⟩, hz'x⟩ := hx2
    have hzz : z = z' := Subtype.ext (hzx.trans hz'x.symm)
    rw [hzz, hz'c] at hzc
    exact hzc

def edgeVal
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base → S.blockSpace :=
  fun c => S.chain.toStageChainWithPlanes.edgeValB
    (TopologicalSpace.Opens.inclusion (S.edgeBaseOpen_le B hT hεr) c)

theorem contMDiff_edgeVal
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    let _ := A.edgeChartedSpace1
    ContMDiff (𝓡 1) 𝓘(ℝ, S.blockSpace) ∞ (S.edgeVal B hT hεr A zero F) := by
  intro _
  have := A.edge_isManifold1.1
  exact (S.chain.toStageChainWithPlanes.contMDiff_edgeValB A).comp
    (contMDiff_inclusion (n := ∞) (S.edgeBaseOpen_le B hT hεr))

theorem edgeVal_proj
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (x : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source) :
    S.edgeVal B hT hεr A zero F ((edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).proj x) =
      S.chain.toStageChainWithPlanes.edgeBlockProj (M.ψ.symm x.1) :=
  S.edgeBlockProj_of_proj B hT hεr A zero F x

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
