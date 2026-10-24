import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeRegion
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRimSmooth
import DifferentialGeometry.Geometry.Fibration.StageChainEdgeFrontierRelInt
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageHorizontalDisks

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

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem frontier_image_openEmbedding {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {j : α → β} (hj : Topology.IsOpenEmbedding j) {s : Set α} (hs : IsClosed s)
    (hjs : IsClosed (j '' s)) {a : α} : j a ∈ frontier (j '' s) ↔ a ∈ frontier s := by
  have hint : interior (j '' s) = j '' interior s := by
    refine Subset.antisymm ?_ (hj.isOpenMap.image_interior_subset s)
    intro x hx
    have hxs : x ∈ j '' s := interior_subset hx
    obtain ⟨a', ha', rfl⟩ := hxs
    refine ⟨a', ?_, rfl⟩
    rw [mem_interior]
    refine ⟨j ⁻¹' interior (j '' s), fun y hy => ?_, isOpen_interior.preimage hj.continuous, hx⟩
    obtain ⟨y', hy', hyy⟩ := interior_subset hy
    rw [← hj.injective hyy]
    exact hy'
  rw [frontier, frontier, hjs.closure_eq, hs.closure_eq, hint]
  constructor
  · rintro ⟨⟨a', ha', haa'⟩, hn⟩
    rw [hj.injective haa'] at ha'
    exact ⟨ha', fun hi => hn ⟨a, hi, rfl⟩⟩
  · rintro ⟨ha, hn⟩
    exact ⟨⟨a, ha, rfl⟩, fun ⟨a', hi, haa'⟩ => hn (hj.injective haa' ▸ hi)⟩

theorem edgeBaseOpen_le :
    (S.goodCut B hT hεr).edgeBaseOpens ≤ S.chain.toGaf02ChainE.edgeBaseOpens :=
  fun _ hb => ((S.goodCut_bases B hT hεr).1 hb).2

variable {S B hT hεr} in
theorem mem_edgeC2_iff_JN74 {cc : S.chain.toGaf02ChainE.edgeBaseOpens} :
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

theorem horizontalDisks_at_JN74 (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)
    (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))
    (F : EdgeCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).horizontalDisks =
      M.ψ '' (S.chain.edgeHorizontalDisks (S.goodCut B hT hεr).K₃) := by
  have hE := R.edpE_numerics hT hNb hcw
  let _ := A.edgeChartedSpace1
  have := A.edge_isManifold1.1
  let j : (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base →
      S.chain.toGaf02ChainE.edgeBaseOpens :=
    TopologicalSpace.Opens.inclusion (S.edgeBaseOpen_le B hT hεr)
  have hjo : Topology.IsOpenEmbedding j :=
    TopologicalSpace.Opens.isOpenEmbedding_of_le (S.edgeBaseOpen_le B hT hεr)
  have hcb : j '' (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase =
      S.chain.edgeC2 (S.goodCut B hT hεr).K₃ := by
    ext cc
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine (mem_edgeC2_iff_JN74 (S := S) (B := B) (hT := hT) (hεr := hεr) (cc := j c)).2 ?_
      rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂]
      exact ⟨c.1, hc, rfl⟩
    · intro hcc
      have h := (mem_edgeC2_iff_JN74 (S := S) (B := B) (hT := hT) (hεr := hεr) (cc := cc)).1 hcc
      rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂] at h
      obtain ⟨b, hb, hbq⟩ := h
      exact ⟨⟨b, (S.closedStagesAt B hT hεr A zero).cut.C₂_sub hb⟩, hb,
        Subtype.ext (Subtype.ext hbq)⟩
  have hcl : IsClosed (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase := F.cbase_compact.isClosed
  have hjcl : IsClosed (j '' (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase) :=
    (F.cbase_compact.image hjo.continuous).isClosed
  have hfr : ∀ c : (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base,
      c ∈ frontier (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).cbase ↔
      j c ∈ frontier (S.chain.edgeC2 (S.goodCut B hT hεr).K₃) := fun c => by
    rw [← hcb]
    exact (frontier_image_openEmbedding hjo hcl hjcl (a := c)).symm
  have hcpt : IsCompact (S.chain.edgeM2 (S.goodCut B hT hεr).K₃ ∩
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
    hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le R.qe_le_thousandth
    (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2
    (S.goodCut B hT hεr).K₃ (S.goodCut B hT hεr).D₃ hD hKs hKF hDreg hdD hcpt
  rw [edgeBundle74_horizontalDisks_eq (S.closedStagesAt B hT hεr A zero).cut
    M.ψ.toEquiv (S.chain.toGaf02ChainE.cutQ 1)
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
        S.chain.toGaf02ChainE.edgeBaseOpens := S.edgeBaseOpen_le B hT hεr c.2
    have hR : S.chain.toGaf02ChainE.cutQ 1 y ∈
        edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections := by
      rw [hq]
      exact hcB
    have hysrc : y ∈ S.chain.edgeSource :=
      S.chain.toGaf02ChainE.mem_edgeSource R.two_le_Δ hR hyT
    have hxj : S.chain.edgeProj ⟨y, hysrc⟩ = j c := by
      apply Subtype.ext
      apply Subtype.ext
      exact hq
    exact (Set.ext_iff.1 hH y).2 ⟨⟨y, hysrc⟩, ⟨hyT, by rw [hxj]; exact (hfr c).1 hcF⟩, rfl⟩
  · rintro ⟨hyF, x, hxT, rfl⟩
    obtain ⟨x', ⟨hx'T, hx'F⟩, hx'y⟩ := (Set.ext_iff.1 hH x.1).1 ⟨hyF, ⟨x, hxT, rfl⟩⟩
    have hx'x : x' = x := Subtype.ext hx'y
    rw [hx'x] at hx'F
    have hx'F' : S.chain.edgeProj x ∈ frontier (j '' (edgeBundle74
        (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).cbase) := by
      rw [hcb]
      exact hx'F
    obtain ⟨c, -, hcj⟩ := hjcl.frontier_subset hx'F'
    have hcF := (hfr c).2 (Eq.subst (motive := fun v : S.chain.toGaf02ChainE.edgeBaseOpens =>
      v ∈ frontier (S.chain.edgeC2 (S.goodCut B hT hεr).K₃)) hcj.symm hx'F)
    have hq1 : S.chain.toGaf02ChainE.cutQ 1 x.1 =
        (S.closedStagesAt B hT hεr A zero).ιedge c.1 :=
      (congrArg (fun v : S.chain.toGaf02ChainE.edgeBaseOpens =>
        ((v : S.chain.toChain.finalBase 1) : S.blockSpace)) hcj).symm
    refine ⟨⟨c, hcF, hq1⟩, ?_⟩
    · rw [S.height_eq, (S.closedStagesAt B hT hεr A zero).edge_level,
        ClosedStaticRegister.edgeLevel]
      exact hxT

theorem region_boundary_at_JN74 (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)
    (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))
    (F : EdgeCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (Bd : Set W.Carrier)
    (hBd : frontier (S.closedStagesAt B hT hεr A zero).cut.M₂ = Bd) :
    (S.closedStagesAt B hT hεr A zero).cut.M₃ ∩ Bd =
      Bd \ relInt Bd (edgeBundle74 (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).horizontalDisks := by
  have hE := R.edpE_numerics hT hNb hcw
  have hg7 := R.numerics hT
  rw [← hBd, S.cut_M₃_at_JN74 B hT hεr A zero hNb hcw,
    S.horizontalDisks_at_JN74 B hT hεr A zero Htail F hNb hcw, S.M₂_at_OCL B hT hεr A zero,
    ← image_frontier M.ψ, relInt_image M.ψ,
    ← image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective,
    ← image_sdiff (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective]
  refine congrArg (Set.image M.ψ) ?_
  have hD := (S.goodCut B hT hεr).D₃_eq
  have hKs := (S.goodCut B hT hεr).K₃_req
  have hKF := (S.goodCut B hT hεr).K₃_faces
  have hDreg := S.goodCut_D₃_reg B hT hεr
  have hdD := S.goodCut_D₃_bdry B hT hεr
  have h := S.chain.frontier_inter_cutM3 A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1
    hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2
    (S.goodCut B hT hεr).K₃ (S.goodCut B hT hεr).D₃ hD hKs hKF hDreg hdD
  exact (inter_comm _ _).trans h

def junctionFaceFacts_ofPrimitives (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)
    (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Rw : StageCutRows74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (horizontal : Rw.edge.EdgeEnd → Rw.slimPieces.ResidualFace)
    (horizontal_disk : ∀ e, Rw.edge.disk e.1 ⊆ Rw.slimPieces.residualSet (horizontal e))
    (edge_faces : ∀ Fc, (S.closedStagesAt B hT hεr A zero).cut.edgeSet ∩
        Rw.slimPieces.residualSet Fc =
      ⋃ (e : Rw.edge.EdgeEnd) (_ : horizontal e = Fc), Rw.edge.disk e.1)
    (frontier_M2 : frontier (S.closedStagesAt B hT hεr A zero).cut.M₂ =
      Rw.slimPieces.boundaryM2)
    (slim_M2 : (S.closedStagesAt B hT hεr A zero).cut.slimSet ∩
        (S.closedStagesAt B hT hεr A zero).cut.M₂ =
      ⋃ e : Rw.slimPieces.NewEnd, Rw.slimPieces.endSet e.1)
    (shared_removed : ∀ σ : SharedFace Rw.slimPieces,
      Rw.slimPieces.endSet σ.1 ⊆ relInt (regionM1 (S.closedStagesAt B hT hεr A zero).A.zero
        (S.closedStagesAt B hT hεr A zero).A.cusp)
        (S.closedStagesAt B hT hεr A zero).cut.slimSet) :
    JunctionFaceFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut Rw where
  horizontal := horizontal
  horizontal_disk := horizontal_disk
  edge_faces := edge_faces
  frontier_M2 := frontier_M2
  region_boundary :=
    S.region_boundary_at_JN74 B hT hεr A zero Htail Rw.edgeFacts hNb hcw _ frontier_M2
  slim_M2 := slim_M2
  shared_removed := shared_removed

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
