module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeRegion
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRimSmooth
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeFrontierRelInt
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.Maps.Frontier
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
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

theorem edgeBaseOpen_le :
    (S.goodCut B hT hεr).edgeBaseOpens ≤ S.chain.toStageChainWithPlanes.edgeBaseOpens :=
  fun _ hb => ((S.goodCut_bases B hT hεr).1 hb).2

variable {S B hT hεr} in
theorem mem_edgeC2_iff {cc : S.chain.toStageChainWithPlanes.edgeBaseOpens} :
    cc ∈ S.chain.edgeC2 (S.goodCut B hT hεr).K₃ ↔
      ((cc : S.chain.toChain.finalBase 1) : S.blockSpace) ∈
        (S.goodCut B hT hεr).C₂ := by
  constructor
  · rintro ⟨x, ⟨hxM, hxT⟩, rfl⟩
    exact ⟨x.1, ⟨hxM, S.chain.mem_edgeRegion_of_source x.2 hxT⟩, rfl⟩
  · rintro ⟨x, hxE, hxq⟩
    obtain ⟨hxT, hxsrc⟩ := S.chain.cutEdgeSet_height_le R.two_le_Δ
      (S.goodCut B hT hεr).K₃ hxE
    refine ⟨⟨x, hxsrc⟩, ⟨hxE.1, hxT⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hxq

theorem horizontal_disks_eq_image (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).horizontalDisks =
      M.ψ '' (S.chain.edgeHorizontalDisks (S.goodCut B hT hεr).K₃) := by
  have hE := R.edpE_numerics hT hNb hcw
  let _ := A.edgeChartedSpace1
  have := A.edge_isManifold1.1
  let j : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base →
      S.chain.toStageChainWithPlanes.edgeBaseOpens :=
    TopologicalSpace.Opens.inclusion (S.edgeBaseOpen_le B hT hεr)
  have hjo : Topology.IsOpenEmbedding j :=
    TopologicalSpace.Opens.isOpenEmbedding_of_le (S.edgeBaseOpen_le B hT hεr)
  have hcb : j '' (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase =
      S.chain.edgeC2 (S.goodCut B hT hεr).K₃ := by
    ext cc
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine (mem_edgeC2_iff (S := S) (B := B) (hT := hT) (hεr := hεr) (cc := j c)).2 ?_
      rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂]
      exact ⟨c.1, hc, rfl⟩
    · intro hcc
      have h := (mem_edgeC2_iff (S := S) (B := B) (hT := hT) (hεr := hεr) (cc := cc)).1 hcc
      rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂] at h
      obtain ⟨b, hb, hbq⟩ := h
      exact ⟨⟨b, (S.closedStagesAt B hT hεr A zero).cut.C₂_sub hb⟩, hb,
        Subtype.ext (Subtype.ext hbq)⟩
  have hcl : IsClosed (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase := F.cbase_compact.isClosed
  have hjcl : IsClosed (j '' (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase) :=
    (F.cbase_compact.image hjo.continuous).isClosed
  have hfr : ∀ c : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base,
      c ∈ frontier (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).cbase ↔
      j c ∈ frontier (S.chain.edgeC2 (S.goodCut B hT hεr).K₃) := fun c => by
    rw [← hcb]
    have hEq := DifferentialGeometry.Topology.frontier_image_eq_image_frontier_of_isOpenEmbedding
      hjo hcl hjcl
    exact (hjo.injective.mem_set_image (s := frontier (edgeBundleOfCut
      (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase)).symm.trans
      (Iff.symm (Eq.to_iff (congrArg (fun t => j c ∈ t) hEq)))
  have hcpt : IsCompact (S.chain.edgeCarrier (S.goodCut B hT hεr).K₃ ∩
      Subtype.val '' {x : S.chain.edgeSource | S.chain.edgeHeight x ≤
        4 * R.later.excl.Δ}) := by
    have h := Htail.edge_compact
    convert h using 1
    ext y
    constructor
    · rintro ⟨hyM, x, hxT, rfl⟩
      exact ⟨hyM, S.chain.mem_edgeRegion_of_source x.2 hxT⟩
    · intro hyE
      obtain ⟨hyT, hysrc⟩ := S.chain.cutEdgeSet_height_le R.two_le_Δ
        (S.goodCut B hT hεr).K₃ hyE
      exact ⟨hyE.1, ⟨y, hysrc⟩, hyT, rfl⟩
  have hD := (S.goodCut B hT hεr).D₃_eq
  have hKs := (S.goodCut B hT hεr).K₃_req
  have hKF := (S.goodCut B hT hεr).K₃_faces
  have hDreg := S.goodCut_D₃_reg B hT hεr
  have hdD := S.goodCut_D₃_bdry B hT hεr
  have hH := S.chain.edge_frontier_H A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1
    hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le R.qe_le_thousandth
    (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2
    (S.goodCut B hT hεr).K₃ (S.goodCut B hT hεr).D₃ hD hKs hKF hDreg hdD hcpt
  rw [edgeBundle_horizontalDisks_eq (S.closedStagesAt B hT hεr A zero).cut
    M.ψ.toEquiv (S.chain.toStageChainWithPlanes.cutQ 1)
    (S.closedStagesAt B hT hεr A zero).ιedge S.toE.toRowsSource.height F
    (S.closedStagesAt B hT hεr A zero).edge_ident.proj_eq
    (S.closedStagesAt B hT hεr A zero).edge_ident.emb.injective
    (S.edge_parent_of_below B hT hεr A zero)
    (S.closedStagesAt B hT hεr A zero).edge_height]
  refine congrArg (Set.image M.ψ.toEquiv) ?_
  ext y
  constructor
  · rintro ⟨⟨c, hcF, hq⟩, hy⟩
    have hyT : S.chain.edgeHeightGlobal y ≤ 4 * R.later.excl.Δ := by
      have h1 : S.toE.toRowsSource.height y ≤ R.edgeLevel := by
        rw [← (S.closedStagesAt B hT hεr A zero).edge_level]
        exact hy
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
    have hxj : S.chain.edgeProj ⟨y, hysrc⟩ = j c := by
      apply Subtype.ext
      apply Subtype.ext
      exact hq
    exact (Set.ext_iff.1 hH y).2 ⟨⟨y, hysrc⟩, ⟨hyT, by rw [hxj]; exact (hfr c).1 hcF⟩, rfl⟩
  · rintro ⟨hyF, x, hxT, rfl⟩
    obtain ⟨x', ⟨hx'T, hx'F⟩, hx'y⟩ := (Set.ext_iff.1 hH x.1).1 ⟨hyF, ⟨x, hxT, rfl⟩⟩
    have hx'x : x' = x := Subtype.ext hx'y
    rw [hx'x] at hx'F
    have hx'F' : S.chain.edgeProj x ∈ frontier (j '' (edgeBundleOfCut
        (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).cbase) := by
      rw [hcb]
      exact hx'F
    obtain ⟨c, -, hcj⟩ := hjcl.frontier_subset hx'F'
    have hcF := (hfr c).2 (Eq.subst (motive := fun v : S.chain.toStageChainWithPlanes.edgeBaseOpens =>
      v ∈ frontier (S.chain.edgeC2 (S.goodCut B hT hεr).K₃)) hcj.symm hx'F)
    have hq1 : S.chain.toStageChainWithPlanes.cutQ 1 x.1 =
        (S.closedStagesAt B hT hεr A zero).ιedge c.1 :=
      (congrArg (fun v : S.chain.toStageChainWithPlanes.edgeBaseOpens =>
        ((v : S.chain.toChain.finalBase 1) : S.blockSpace)) hcj).symm
    refine ⟨⟨c, hcF, hq1⟩, ?_⟩
    · rw [S.height_eq, (S.closedStagesAt B hT hεr A zero).edge_level,
        ClosedStaticRegister.edgeLevel]
      exact hxT

theorem region_boundary_eq_frontier_diff_relInt (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (Bd : Set W.Carrier)
    (hBd : frontier (S.closedStagesAt B hT hεr A zero).cut.M₂ = Bd) :
    (S.closedStagesAt B hT hεr A zero).cut.M₃ ∩ Bd =
      Bd \ Topology.relInterior Bd (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).horizontalDisks := by
  have hE := R.edpE_numerics hT hNb hcw
  have hg7 := R.numerics hT
  have hHomeo : IsHomeomorph (M.ψ : M.X → W.Carrier) :=
    ⟨M.ψ.continuous, M.ψ.toHomeomorph.isOpenMap, EquivLike.bijective M.ψ⟩
  rw [← hBd, S.cut_M₃_eq_image B hT hεr A zero hNb hcw,
    S.horizontal_disks_eq_image B hT hεr A zero Htail F hNb hcw, S.cut_M₂_eq_image B hT hεr A zero,
    ← IsHomeomorph.image_frontier (f := (M.ψ : M.X → W.Carrier)) hHomeo _, DifferentialGeometry.Topology.relInterior_image_diffeomorph M.ψ,
    ← image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective,
    ← image_sdiff (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective]
  refine congrArg (Set.image M.ψ) ?_
  have hD := (S.goodCut B hT hεr).D₃_eq
  have hKs := (S.goodCut B hT hεr).K₃_req
  have hKF := (S.goodCut B hT hεr).K₃_faces
  have hDreg := S.goodCut_D₃_reg B hT hεr
  have hdD := S.goodCut_D₃_bdry B hT hεr
  have h := S.chain.frontier_inter_cutRemainder A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1
    hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2
    (S.goodCut B hT hεr).K₃ (S.goodCut B hT hεr).D₃ hD hKs hKF hDreg hdD
  exact (inter_comm _ _).trans h

def junctionFaceFacts_ofPrimitives (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (horizontal : Rw.edge.EdgeEnd → Rw.slimPieces.ResidualFace)
    (horizontal_disk : ∀ e, Rw.edge.disk e.1 ⊆ Rw.slimPieces.residualSet (horizontal e))
    (edge_faces : ∀ Fc, (S.closedStagesAt B hT hεr A zero).cut.edgeSet ∩
        Rw.slimPieces.residualSet Fc =
      ⋃ (e : Rw.edge.EdgeEnd) (_ : horizontal e = Fc), Rw.edge.disk e.1)
    (frontier_M2 : frontier (S.closedStagesAt B hT hεr A zero).cut.M₂ =
      Rw.slimPieces.residualBoundary)
    (slim_M2 : (S.closedStagesAt B hT hεr A zero).cut.slimSet ∩
        (S.closedStagesAt B hT hεr A zero).cut.M₂ =
      ⋃ e : Rw.slimPieces.NewEnd, Rw.slimPieces.endSet e.1)
    (shared_removed : ∀ σ : SharedFace Rw.slimPieces,
      Rw.slimPieces.endSet σ.1 ⊆ Topology.relInterior (zeroCuspComplement (S.closedStagesAt B hT hεr A zero).A.zero
        (S.closedStagesAt B hT hεr A zero).A.cusp)
        (S.closedStagesAt B hT hεr A zero).cut.slimSet) :
    JunctionFaceFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut Rw where
  horizontal := horizontal
  horizontal_disk := horizontal_disk
  edge_faces := edge_faces
  frontier_M₂_eq_residualBoundary := frontier_M2
  region_boundary :=
    S.region_boundary_eq_frontier_diff_relInt B hT hεr A zero Htail Rw.edgeFacts hNb hcw _ frontier_M2
  slimSet_inter_M₂_eq_iUnion_endSet := slim_M2
  shared_removed := shared_removed

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
