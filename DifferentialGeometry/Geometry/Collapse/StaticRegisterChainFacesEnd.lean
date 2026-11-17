module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHorizontalDisks
public import DifferentialGeometry.Topology.Maps.Frontier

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

theorem edgeEnd_frontier
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (c : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base)
    (hc : c ∈ frontier (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase) :
    (TopologicalSpace.Opens.inclusion (S.edgeBaseOpen_le B hT hεr) c :
      S.chain.toStageChainWithPlanes.edgeBaseOpens) ∈
        frontier (S.chain.edgeC2 (S.goodCut B hT hεr).K₃) := by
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
  rw [← hcb]
  have hEq := DifferentialGeometry.Topology.frontier_image_eq_image_frontier_of_isOpenEmbedding
    hjo hcl hjcl
  exact (Iff.symm (Eq.to_iff (congrArg (fun t => j c ∈ t) hEq))).mp
    ((hjo.injective.mem_set_image (s := frontier (edgeBundleOfCut
      (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase)).mpr hc)

variable {S B hT hεr} in
theorem edge_hcpt (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    IsCompact (S.chain.edgeCarrier (S.goodCut B hT hεr).K₃ ∩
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

theorem edgeEnd_cases (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (c : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base)
    (hc : c ∈ frontier (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase) :
    (∃ k : S.ZeroCentreIndex, ∀ y : M.X, S.chain.toStageChainWithPlanes.cutQ 1 y =
        (S.closedStagesAt B hT hεr A zero).ιedge c.1 →
      S.toE.toRowsSource.height y ≤
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      y ∈ frontier (S.zeroDomain k) ∧
        S.chain.slimMap y ∉ (S.goodCut B hT hεr).K₃.carrier) ∨
    (∃ (k : Fin (S.chain.slimD₃ hεr).m) (b : Bool),
      (S.chain.slimD₃ hεr).arc k (iccEnd b) ∈ Subtype.val '' interior
        (Subtype.val ⁻¹' S.chain.slimC3 : Set S.chain.slimBs) ∧
      ∀ y : M.X, S.chain.toStageChainWithPlanes.cutQ 1 y =
          (S.closedStagesAt B hT hεr A zero).ιedge c.1 →
        S.toE.toRowsSource.height y ≤
          (S.closedStagesAt B hT hεr A zero).A.edge.level →
        S.chain.slimMap y = (S.chain.slimD₃ hεr).arc k (iccEnd b)) := by
  have hE := R.edpE_numerics hT hNb hcw
  let _ := A.edgeChartedSpace1
  have := A.edge_isManifold1.1
  have hcpt := edge_hcpt (S := S) (B := B) (hT := hT) (hεr := hεr) Htail
  have hD := (S.goodCut B hT hεr).D₃_eq
  have hKs := (S.goodCut B hT hεr).K₃_req
  have hKF := (S.goodCut B hT hεr).K₃_faces
  have hDreg := S.goodCut_D₃_reg B hT hεr
  have hdD := S.goodCut_D₃_bdry B hT hεr
  have hc₀ := S.edgeEnd_frontier B hT hεr A zero F c hc
  have hdisk := S.chain.edge_disk_in_face A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1
    hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.2 (S.goodCut B hT hεr).K₃ (S.goodCut B hT hεr).D₃ hD hKs hKF hDreg
    hdD hcpt hc₀
  have hconv : ∀ y : M.X, S.chain.toStageChainWithPlanes.cutQ 1 y =
        (S.closedStagesAt B hT hεr A zero).ιedge c.1 →
      S.toE.toRowsSource.height y ≤
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      ∃ hysrc : y ∈ S.chain.edgeSource,
        S.chain.edgeProj ⟨y, hysrc⟩ =
          TopologicalSpace.Opens.inclusion (S.edgeBaseOpen_le B hT hεr) c ∧
        S.chain.edgeHeight ⟨y, hysrc⟩ ≤ 4 * R.later.excl.Δ := by
    intro y hq hH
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
    refine ⟨hysrc, ?_, hyT⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hq
  obtain ⟨hcase, -⟩ := hdisk
  rcases hcase with ⟨k, hk⟩ | ⟨y, ⟨k, hy01⟩, hyC, hxy⟩
  · left
    refine ⟨k, fun y hq hH => ?_⟩
    obtain ⟨hysrc, hxj, hyT⟩ := hconv y hq hH
    exact hk ⟨y, hysrc⟩ hxj hyT
  · right
    have hb : ∃ b : Bool, y = (S.goodCut B hT hεr).D₃.arc k (iccEnd b) := by
      rcases hy01 with h | h
      · exact ⟨false, by simpa [iccEnd] using h⟩
      · exact ⟨true, by simpa [iccEnd] using h⟩
    obtain ⟨b, hyb⟩ := hb
    refine ⟨k, b, hyb ▸ hyC, fun y' hq hH => ?_⟩
    obtain ⟨hysrc, hxj, hyT⟩ := hconv y' hq hH
    exact (hxy ⟨y', hysrc⟩ hxj hyT).trans hyb

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
