module

public import DifferentialGeometry.Geometry.Collapse.CircleCutTrivialization
public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRimRelInt
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRimSmoothGen
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry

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

theorem edge_fibre_eq_circle_fibre (A : SmoothStageBases S) (hNb : T.Nb = maxNb)
    (hcw : T.cw = maxCw) {w : S.blockSpace} (hw : w ∈ (S.goodCut B hT hεr).C₂) :
    ∃ w₀ : S.blockSpace, w₀ ∈ range S.circleι ∧
      {y | S.chain.toStageChainWithPlanes.cutQ 1 y = w ∧
          S.toE.toRowsSource.height y = R.edgeLevel} =
        S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' {w₀} := by
  have hE := R.edpE_numerics hT hNb hcw
  have hg7 := R.numerics hT
  have hfacts := (S.goodCut_facts B hT hεr).2.2.2
  obtain ⟨x', hx'E, hx'w⟩ := hw
  have hx'reg : x' ∈ S.chain.toStageChainWithPlanes.edgeRegion := hx'E.2
  rw [S.chain.edgeRegion_eq] at hx'reg
  obtain ⟨⟨hW, hrat⟩, -⟩ := hx'reg
  let cc : S.chain.toStageChainWithPlanes.edgeBaseOpens := ⟨⟨_, hW⟩, hrat⟩
  obtain ⟨xs, hxs1, hxs2⟩ := S.chain.toStageChainWithPlanes.edge_rim_point R.two_le_Δ hE.2.2.1
    hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.2 cc
  have hq1 : S.chain.toStageChainWithPlanes.cutQ 1 xs.1 = S.chain.toStageChainWithPlanes.cutQ 1 x' :=
    congrArg (fun v : S.chain.toStageChainWithPlanes.edgeBaseOpens =>
      ((v : S.chain.toChain.finalBase 1) : S.blockSpace)) hxs1
  have hxT : S.chain.edgeHeightGlobal xs.1 = 4 * R.later.excl.Δ := hxs2
  have hhx : S.toE.toRowsSource.height xs.1 = R.edgeLevel := by
    rw [S.height_eq, ClosedStaticRegister.edgeLevel]
    exact hxT
  have hM2 : xs.1 ∈ (S.goodCut B hT hεr).M₂ :=
    S.goodCut_edge_saturated B hT hεr hNb hcw hx'E hq1 (le_of_eq hhx)
  have hxE : xs.1 ∈ S.chain.toStageChainWithPlanes.cutEdgeSet (S.goodCut B hT hεr).K₃.carrier :=
    ⟨hM2, S.chain.mem_edgeRegion_of_source xs.2 (le_of_eq hxT)⟩
  have hx3 : xs.1 ∈ (S.goodCut B hT hεr).M₃ :=
    S.chain.rim_mem_cutRemainder A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
      hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2
      (S.goodCut B hT hεr).K₃ (S.goodCut B hT hεr).D₃ (S.goodCut B hT hεr).D₃_eq
      (S.goodCut B hT hεr).K₃_req (S.goodCut B hT hεr).K₃_faces
      (S.goodCut_D₃_reg B hT hεr) (S.goodCut_D₃_bdry B hT hεr) hxE hxT
  have hxX : xs.1 ∈ S.chain.circleDomain :=
    S.chain.mem_circleDomain_of_projection_mem_base_and_circleRatio (hfacts hx3).1 (hfacts hx3).2
  have hX₁ : (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection (S.chain.toChain.E xs.1) ∈
      S.chain.toChain.circleBase := by
    have h := S.chain.circleDomain_eq hg7.1 hg7.2
    have hq : xs.1 ∈ (S.chain.circleDomain : Set M.X) := hxX
    rw [h] at hq
    exact hq
  have hrim := S.chain.rim_at_height_eq_whole_circle_fibre hg7.1 hg7.2 R.two_le_Δ hE.2.2.1
    hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.2 (q₀ := xs.1) (S.chain.toStageChainWithPlanes.edgeSource_mem xs.2).2 hxT hX₁
  refine ⟨S.chain.toStageChainWithPlanes.cutQ 0 xs.1, ?_, ?_⟩
  · rw [S.range_circleι]
    exact ⟨(hfacts hx3).2, (hfacts hx3).1⟩
  · ext y
    have hy := Set.ext_iff.1 hrim y
    rw [← hx'w, ← hq1]
    change (S.chain.toStageChainWithPlanes.cutQ 1 y = S.chain.toStageChainWithPlanes.cutQ 1 xs.1 ∧
      S.toE.toRowsSource.height y = R.edgeLevel) ↔ _
    rw [S.height_eq, ClosedStaticRegister.edgeLevel]
    exact hy

theorem exists_rimBase (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (G : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    ∃ rimBase : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).Base →
      (circleBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut G).Base,
      ∀ c ∈ (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).cbase,
        (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).rim c =
        (circleBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut G).fibre (rimBase c) := by
  refine Decomposition.exists_rimBase (S.closedStagesAt B hT hεr A zero).cut M.ψ.toEquiv
    (S.chain.toStageChainWithPlanes.cutQ 1) (S.chain.toStageChainWithPlanes.cutQ 0)
    (S.closedStagesAt B hT hεr A zero).ιedge (S.closedStagesAt B hT hεr A zero).ιcircle
    S.toE.toRowsSource.height F G
    (S.closedStagesAt B hT hεr A zero).edge_ident.proj_eq
    (S.closedStagesAt B hT hεr A zero).edge_ident.emb.injective ?_
    (S.closedStagesAt B hT hεr A zero).edge_height
    (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq
    (S.closedStagesAt B hT hεr A zero).circle_ident.emb.injective
    (S.closedStagesAt B hT hεr A zero).circle_ident.parent_pre ?_
  · intro y hy hH
    rw [(S.closedStagesAt B hT hεr A zero).cut_edgeOpen] at hy
    have hH' : S.toE.toRowsSource.height y ≤ R.edgeLevel := by
      rw [← (S.closedStagesAt B hT hεr A zero).edge_level]
      exact hH
    have hU := S.goodCut_edge_local B hT hεr hy hH'
    change M.ψ.toEquiv y ∈ ((S.closedStagesAt B hT hεr A zero).edge.parent : Set W.Carrier)
    rw [(S.closedStagesAt B hT hεr A zero).edge_ident.parent_eq]
    exact ⟨y, hU, rfl⟩
  · intro c hc
    have hw : (S.closedStagesAt B hT hεr A zero).ιedge c.1 ∈ (S.goodCut B hT hεr).C₂ := by
      rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂]
      exact ⟨c.1, hc, rfl⟩
    obtain ⟨w₀, ⟨b', hb'⟩, hset⟩ := S.edge_fibre_eq_circle_fibre B hT hεr A hNb hcw hw
    refine ⟨⟨b', trivial⟩, ?_⟩
    have hb'' : (S.closedStagesAt B hT hεr A zero).ιcircle b' = w₀ := hb'
    rw [(S.closedStagesAt B hT hεr A zero).edge_level]
    change {y | S.chain.toStageChainWithPlanes.cutQ 1 y =
        (S.closedStagesAt B hT hεr A zero).ιedge c.1 ∧
      S.toE.toRowsSource.height y = R.edgeLevel} =
      S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' {(S.closedStagesAt B hT hεr A zero).ιcircle b'}
    rw [hb'']
    exact hset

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

theorem exists_rim_point (A : SmoothStageBases S) (hNb : T.Nb = maxNb)
    (hcw : T.cw = maxCw) {w : S.blockSpace} (hw : w ∈ (S.goodCut B hT hεr).C₂) :
    ∃ xs : S.chain.toStageChainWithPlanes.edgeSource,
      S.chain.toStageChainWithPlanes.cutQ 1 xs.1 = w ∧
        S.chain.edgeHeightGlobal xs.1 = 4 * R.later.excl.Δ ∧
        xs.1 ∈ S.chain.circleDomain := by
  have hE := R.edpE_numerics hT hNb hcw
  have hfacts := (S.goodCut_facts B hT hεr).2.2.2
  obtain ⟨x', hx'E, hx'w⟩ := hw
  have hx'reg : x' ∈ S.chain.toStageChainWithPlanes.edgeRegion := hx'E.2
  rw [S.chain.edgeRegion_eq] at hx'reg
  obtain ⟨⟨hW, hrat⟩, -⟩ := hx'reg
  let cc : S.chain.toStageChainWithPlanes.edgeBaseOpens := ⟨⟨_, hW⟩, hrat⟩
  obtain ⟨xs, hxs1, hxs2⟩ := S.chain.toStageChainWithPlanes.edge_rim_point R.two_le_Δ hE.2.2.1
    hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.2 cc
  have hq1 : S.chain.toStageChainWithPlanes.cutQ 1 xs.1 = S.chain.toStageChainWithPlanes.cutQ 1 x' :=
    congrArg (fun v : S.chain.toStageChainWithPlanes.edgeBaseOpens =>
      ((v : S.chain.toChain.finalBase 1) : S.blockSpace)) hxs1
  have hxT : S.chain.edgeHeightGlobal xs.1 = 4 * R.later.excl.Δ := hxs2
  have hhx : S.toE.toRowsSource.height xs.1 = R.edgeLevel := by
    rw [S.height_eq, ClosedStaticRegister.edgeLevel]
    exact hxT
  have hM2 : xs.1 ∈ (S.goodCut B hT hεr).M₂ :=
    S.goodCut_edge_saturated B hT hεr hNb hcw hx'E hq1 (le_of_eq hhx)
  have hxE : xs.1 ∈ S.chain.toStageChainWithPlanes.cutEdgeSet (S.goodCut B hT hεr).K₃.carrier :=
    ⟨hM2, S.chain.mem_edgeRegion_of_source xs.2 (le_of_eq hxT)⟩
  have hx3 : xs.1 ∈ (S.goodCut B hT hεr).M₃ :=
    S.chain.rim_mem_cutRemainder A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1
      hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2
      (S.goodCut B hT hεr).K₃ (S.goodCut B hT hεr).D₃ (S.goodCut B hT hεr).D₃_eq
      (S.goodCut B hT hεr).K₃_req (S.goodCut B hT hεr).K₃_faces
      (S.goodCut_D₃_reg B hT hεr) (S.goodCut_D₃_bdry B hT hεr) hxE hxT
  exact ⟨xs, hq1.trans hx'w, hxT, S.chain.mem_circleDomain_of_projection_mem_base_and_circleRatio (hfacts hx3).1 (hfacts hx3).2⟩

theorem edge_parent_of_below (A : SmoothStageBases S) (zero : ZeroDomainExit S) :
    ∀ y, S.chain.toStageChainWithPlanes.cutQ 1 y ∈
        (S.closedStagesAt B hT hεr A zero).ιedge ''
          ((S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen : Set _) →
      S.toE.toRowsSource.height y ≤ (S.closedStagesAt B hT hεr A zero).A.edge.level →
      (M.ψ.toEquiv y) ∈ (S.closedStagesAt B hT hεr A zero).A.edge.parent := by
  intro y hy hH
  rw [(S.closedStagesAt B hT hεr A zero).cut_edgeOpen] at hy
  have hH' : S.toE.toRowsSource.height y ≤ R.edgeLevel := by
    rw [← (S.closedStagesAt B hT hεr A zero).edge_level]
    exact hH
  have hU := S.goodCut_edge_local B hT hεr hy hH'
  change M.ψ.toEquiv y ∈ ((S.closedStagesAt B hT hεr A zero).edge.parent : Set W.Carrier)
  rw [(S.closedStagesAt B hT hεr A zero).edge_ident.parent_eq]
  exact ⟨y, hU, rfl⟩

theorem contMDiffOn_rimBase (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (G : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (rimBase : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).Base →
      (circleBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut G).Base)
    (hrim : ∀ c ∈ (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).cbase,
        (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).rim c =
        (circleBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut G).fibre (rimBase c)) :
    ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase := by
  have hE := R.edpE_numerics hT hNb hcw
  have hg7 := R.numerics hT
  let _ := A.edgeChartedSpace1
  let _ := A.circleChartedSpace
  have := A.edge_isManifold1.1
  have hle : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen ≤
      S.chain.toStageChainWithPlanes.edgeBaseOpens := fun b hb =>
    ((S.goodCut_bases B hT hεr).1 hb).2
  let j : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base →
      S.chain.toStageChainWithPlanes.edgeBaseOpens := TopologicalSpace.Opens.inclusion hle
  let τ := Diffeomorph.opensTop (I := 𝓡 2)
    (N := (S.closedStagesAt B hT hεr A zero).A.circle.Base)
  have hj : ContMDiff (𝓡 1) (𝓡 1) ∞ j := contMDiff_inclusion (n := ∞) hle
  let rb : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base → S.chain.circleBaseOpens :=
    fun c => τ (rimBase c)
  have hX₁ : ∀ cc ∈ (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase,
      ∃ y : S.chain.toStageChainWithPlanes.edgeSource, S.chain.toStageChainWithPlanes.edgeProj y = j cc ∧
        S.chain.toStageChainWithPlanes.edgeHeight y = 4 * R.later.excl.Δ ∧
          (y : M.X) ∈ S.chain.circleDomain := by
    intro cc hcc
    have hw : (S.closedStagesAt B hT hεr A zero).ιedge cc.1 ∈ (S.goodCut B hT hεr).C₂ := by
      rw [← (S.closedStagesAt B hT hεr A zero).cut_C₂]
      exact ⟨cc.1, hcc, rfl⟩
    obtain ⟨xs, hq, hT', hX⟩ := S.exists_rim_point B hT hεr A hNb hcw hw
    refine ⟨xs, ?_, hT', hX⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hq
  have hrb : ∀ cc ∈ (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).cbase,
      ∀ y : S.chain.toStageChainWithPlanes.edgeSource, S.chain.toStageChainWithPlanes.edgeProj y = j cc →
        S.chain.toStageChainWithPlanes.edgeHeight y = 4 * R.later.excl.Δ →
        ∀ hy : (y : M.X) ∈ S.chain.circleDomain,
          S.chain.circleProj ⟨y.1, hy⟩ = rb cc := by
    intro cc hcc y hyj hyT hy
    have hq1 : S.chain.toStageChainWithPlanes.cutQ 1 y.1 =
        (S.closedStagesAt B hT hεr A zero).ιedge cc.1 :=
      congrArg (fun v : S.chain.toStageChainWithPlanes.edgeBaseOpens =>
        ((v : S.chain.toChain.finalBase 1) : S.blockSpace)) hyj
    have hhy : S.toE.toRowsSource.height y.1 =
        (S.closedStagesAt B hT hεr A zero).A.edge.level := by
      rw [S.height_eq, (S.closedStagesAt B hT hεr A zero).edge_level,
        ClosedStaticRegister.edgeLevel]
      exact hyT
    have hmem : M.ψ.toEquiv y.1 ∈ (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).rim cc := by
      rw [edgeBundle_rim_eq (S.closedStagesAt B hT hεr A zero).cut M.ψ.toEquiv
        (S.chain.toStageChainWithPlanes.cutQ 1) (S.closedStagesAt B hT hεr A zero).ιedge
        S.toE.toRowsSource.height F
        (S.closedStagesAt B hT hεr A zero).edge_ident.proj_eq
        (S.closedStagesAt B hT hεr A zero).edge_ident.emb.injective
        (S.edge_parent_of_below B hT hεr A zero)
        (S.closedStagesAt B hT hεr A zero).edge_height cc]
      exact ⟨y.1, ⟨hq1, hhy⟩, rfl⟩
    rw [hrim cc hcc, circleBundle_fibre_eq (S.closedStagesAt B hT hεr A zero).cut
      M.ψ.toEquiv (S.chain.toStageChainWithPlanes.cutQ 0)
      (S.closedStagesAt B hT hεr A zero).ιcircle G
      (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq
      (S.closedStagesAt B hT hεr A zero).circle_ident.emb.injective
      (S.closedStagesAt B hT hεr A zero).circle_ident.parent_pre (rimBase cc)] at hmem
    obtain ⟨y', hy', hψ⟩ := hmem
    have hyy : y' = y.1 := M.ψ.toEquiv.injective hψ
    rw [hyy] at hy'
    apply Subtype.ext
    apply Subtype.ext
    exact hy'
  have hsm := S.chain.rimBase_contMDiffOn_gen A hg7.1 hg7.2 R.two_le_Δ hE.2.2.1
    hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.2 j hj _ rb hrb hX₁
  have h2 : ContMDiffOn (𝓡 1) (𝓡 2) ∞ (fun c => τ.symm (rb c))
      (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).cbase :=
    τ.symm.contMDiff.comp_contMDiffOn hsm
  exact h2.congr fun c _ => (τ.symm_apply_apply (rimBase c)).symm

theorem exists_rimBase_contMDiffOn (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (G : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    ∃ rimBase : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).Base →
      (circleBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut G).Base,
      ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase (edgeBundleOfCut
        (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).cbase ∧
      ∀ c ∈ (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).cbase,
        (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut F).rim c =
        (circleBundleOfCut (S.closedStagesAt B hT hεr A zero).A
          (S.closedStagesAt B hT hεr A zero).cut G).fibre (rimBase c) := by
  obtain ⟨rimBase, hrim⟩ := S.exists_rimBase B hT hεr A zero hNb hcw F G
  exact ⟨rimBase, S.contMDiffOn_rimBase B hT hεr A zero hNb hcw F G rimBase hrim, hrim⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
