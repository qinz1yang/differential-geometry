module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Geometry.Fibration.EdgeRimFibre
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainHprimCore
public import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeZeroFaceExplicit
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunction
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRimSmooth
public import DifferentialGeometry.Topology.Attachment.ClosedCellConnected
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageHorizontalDisks

@[expose] public section

set_option autoImplicit false

noncomputable section

section CornerDescent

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

section AtCornerDescent

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem cornerT_const_on_fibre (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (x y : Rw.circle.domain) (hx : (x : W.Carrier) ∈ Rw.edge.source)
    (hy : (y : W.Carrier) ∈ Rw.edge.source) (hxy : Rw.circle.proj y = Rw.circle.proj x) :
    Rw.cornerT x = Rw.cornerT y := by
  have hπ0 := gafStageQ_zero_starProjection
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
  have hxp : (x : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.circle.parent :=
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent_le _ x.2
  have hyp : (y : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.circle.parent :=
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent_le _ y.2
  have hqx := (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq ⟨x, hxp⟩
  have hqy := (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq ⟨y, hyp⟩
  have hq : S.chain.toStageChainWithPlanes.cutQ 0 (M.ψ.symm y) =
      S.chain.toStageChainWithPlanes.cutQ 0 (M.ψ.symm x) :=
    hqy.symm.trans ((congrArg (fun v : (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen =>
      (S.closedStagesAt B hT hεr A zero).ιcircle v.1) hxy).trans hqx)
  have hE : S.chain.toChain.E (M.ψ.symm x) = S.chain.toChain.E (M.ψ.symm y) := by
    have h : (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
          (S.chain.toChain.E (M.ψ.symm y)) =
      (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
          (S.chain.toChain.E (M.ψ.symm x)) := hq
    rw [hπ0, hπ0] at h
    exact h.symm
  have hTT := (S.chain.toChain.edgeRim_data_eq_of_E_eq hE).2
  have hxe : (x : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.edge.parent :=
    (S.closedStagesAt B hT hεr A zero).A.edge.restrictParent_le _ hx
  have hye : (y : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.edge.parent :=
    (S.closedStagesAt B hT hεr A zero).A.edge.restrictParent_le _ hy
  have hhx := (S.closedStagesAt B hT hεr A zero).edge_height ⟨x, hxe⟩
  have hhy := (S.closedStagesAt B hT hεr A zero).edge_height ⟨y, hye⟩
  simp only [CutRows.cornerT, hx, hy, ↓reduceDIte]
  have hHx : (S.closedStagesAt B hT hεr A zero).A.edge.height ⟨x, hxe⟩ =
      (S.closedStagesAt B hT hεr A zero).A.edge.height ⟨y, hye⟩ := by
    rw [hhx, hhy, S.height_eq, S.height_eq]
    exact hTT
  exact sub_left_inj.2 hHx

theorem zero_ratio_fibreConst (zero : ZeroDomainExit S) (i : Fin zero.rows.count)
    {x y : W.Carrier} (hx : x ∈ (zero.rows.near i : Set W.Carrier))
    (hy : y ∈ (zero.rows.near i : Set W.Carrier))
    (hE : S.chain.toChain.E (M.ψ.toEquiv.symm x) = S.chain.toChain.E (M.ψ.toEquiv.symm y)) :
    zero.rows.ratio i x = zero.rows.ratio i y := by
  obtain ⟨σ, hσ⟩ := zero.link
  rw [(hσ i).2.2.2.2.1 x hx, (hσ i).2.2.2.2.1 y hy]
  unfold ClosedChainOrientedRowsSource.zero
  rw [hE]

end AtCornerDescent

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
end CornerDescent

section HprimZero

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

section AtHprimZero

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem zero_label_data
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (e : Rw.edge.EdgeEnd) (i : Fin zero.rows.count)
    (Fm : ModelBoundaryFace (zero.rows.piece i))
    (hdisk : Rw.edge.disk e.1 ⊆ (zero.rows.piece i).map '' Fm.1) :
    ∃ (k : S.ZeroCentreIndex) (z : Rw.edge.source), Rw.edge.proj z = e.1 ∧
      M.ψ.symm z.1 ∈ frontier (S.zeroDomain k) ∧
      ∀ x ∈ (zero.rows.near i : Set W.Carrier),
        zero.rows.ratio i x = S.zero k (M.ψ.symm x) := by
  obtain ⟨σ, hσ⟩ := zero.link
  obtain ⟨x₀, hx₀⟩ := Rw.disk_nonempty e.1
  have hx₀m := hdisk hx₀
  obtain ⟨z, ⟨hzc, -⟩, rfl⟩ := hx₀
  have hbd : (z : W.Carrier) ∈ pieceBoundary (zero.rows.piece i) := by
    obtain ⟨p, hp, hpx⟩ := hx₀m
    exact ⟨p, Fm.subset hp, hpx⟩
  rw [(hσ i).2.1] at hbd
  obtain ⟨y, hy, hyz⟩ := hbd
  have hyz' : M.ψ.symm (z : W.Carrier) = y := by
    rw [← hyz]
    exact M.ψ.toEquiv.symm_apply_apply y
  exact ⟨σ i, z, hzc, hyz' ▸ hy, (hσ i).2.2.2.2.1⟩

theorem zero_smooth
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (k : S.ZeroCentreIndex) (c₀ : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).Base)
    (z : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source)
    (hzc : (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).proj z = c₀)
    (hy : M.ψ.symm z.1 ∈ frontier (S.zeroDomain k)) :
    let _ := A.edgeChartedSpace1
    ∃ U₀ : TopologicalSpace.Opens (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).Base, c₀ ∈ U₀ ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun c => zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
        (S.edgeVal B hT hεr A zero F c)) U₀ := by
  intro _
  have hv := (S.chain.toStageChainWithPlanes.zero_face_ratio_aux hεr k hy).1
  let marker : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero := Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
  let Nset : Set S.blockSpace := {w | (w marker).snd ≠ 0}
  have hNo : IsOpen Nset :=
    (isClosed_singleton.isOpen_compl).preimage
      (blockMarkerCLM (V := fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => EuclideanSpace ℝ (Fin 2)) marker).continuous
  have hev := S.contMDiff_edgeVal B hT hεr A zero F
  refine ⟨⟨{c | S.edgeVal B hT hεr A zero F c ∈ Nset}, hNo.preimage hev.continuous⟩, ?_, ?_⟩
  · change (S.edgeVal B hT hεr A zero F c₀ marker).snd ≠ 0
    have hmarker : (S.edgeVal B hT hεr A zero F c₀ marker).snd =
        (S.chain.toChain.E (M.ψ.symm z.1) marker).snd := by
      calc
        (S.edgeVal B hT hεr A zero F c₀ marker).snd =
            (S.edgeVal B hT hεr A zero F
              ((edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
                (S.closedStagesAt B hT hεr A zero).cut F).proj z) marker).snd :=
          congrArg (fun c => (S.edgeVal B hT hεr A zero F c marker).snd) hzc.symm
        _ = (S.chain.toStageChainWithPlanes.edgeBlockProj (M.ψ.symm z.1) marker).snd :=
          congrArg (fun w : S.blockSpace => (w marker).snd)
            (S.edgeVal_proj B hT hεr A zero F z)
        _ = (S.chain.toChain.E (M.ψ.symm z.1) marker).snd :=
          congrArg (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) => w.snd)
            (gafStageQ_starProjection_zeroTag S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections 1 k
              (S.chain.toChain.E (M.ψ.symm z.1)))
    exact hmarker.symm ▸ hv.ne'
  · have hg : ContDiffOn ℝ ∞ (zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k) Nset :=
      fun w hw => (zero_base_function_smooth marker w hw).contDiffWithinAt
    exact hg.contMDiffOn.comp hev.contMDiffOn (fun c hc => hc)

theorem zero_eq_coordinate_ratio (k : S.ZeroCentreIndex) (z : M.X) :
    S.zero k z = ((S.chain.toChain.E z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).fst :
        EuclideanSpace ℝ (Fin 2)) 0 /
        (S.chain.toChain.E z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).snd - 2 / 5 := S.zero_eq_ratio k z

theorem zero_eq_baseFun_comp (k : S.ZeroCentreIndex) (z : M.X) :
    zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
      (S.chain.toStageChainWithPlanes.edgeBlockProj z) = S.zero k z := by
  have h := S.chain.toStageChainWithPlanes.zeroBaseComp_eq k z
  rw [S.zero_eq_coordinate_ratio k z]
  exact h

theorem zero_eq
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (k : S.ZeroCentreIndex) (x : W.Carrier) (hx : x ∈ (edgeBundleOfCut
      (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut F).source) :
    S.zero k (M.ψ.symm x) = zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
      (S.edgeVal B hT hεr A zero F ((edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).proj ⟨x, hx⟩)) := by
  rw [S.edgeVal_proj B hT hεr A zero F ⟨x, hx⟩]
  exact (S.zero_eq_baseFun_comp k (M.ψ.symm x)).symm

theorem exists_zeroEq
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (e : Rw.edge.EdgeEnd) (i : Fin zero.rows.count)
    (Fm : ModelBoundaryFace (zero.rows.piece i))
    (hdisk : Rw.edge.disk e.1 ⊆ (zero.rows.piece i).map '' Fm.1) :
    let _ := A.edgeChartedSpace1
    ∃ (b : Rw.edge.Base → ℝ) (U₀ : TopologicalSpace.Opens Rw.edge.Base), e.1 ∈ U₀ ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U₀ ∧
      ∀ x (hx : x ∈ Rw.edge.source), x ∈ (zero.rows.near i : Set W.Carrier) →
        zero.rows.ratio i x = b (Rw.edge.proj ⟨x, hx⟩) := by
  intro _
  obtain ⟨k, z, hzc, hy, hbuf⟩ := S.zero_label_data B hT hεr A zero Rw e i Fm hdisk
  obtain ⟨U₀, heU, hsm⟩ := S.zero_smooth B hT hεr A zero Rw.edgeFacts k e.1 z hzc hy
  refine ⟨fun c => zspBaseFun S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
    (S.edgeVal B hT hεr A zero Rw.edgeFacts c), U₀, heU, hsm, fun x hx hn => ?_⟩
  rw [hbuf x hn]
  exact S.zero_eq B hT hεr A zero Rw.edgeFacts k x hx

end AtHprimZero

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
end HprimZero

section RowsFromJunctionEdge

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

section AtRowsFromJunctionEdge

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

def edgeExitAt2
    (facts : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero) :=
  S.edgeExitAt B hT hεr A zero facts (S.goodCut_edgeSet_eq B hT hεr hNb hcw)

theorem closed_rows_of_cut_facts_and_junction_rims
    (X : SlimExit (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (facts : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (cf : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.slimCutExit B hT hεr A zero X) (S.edgeExitAt2 B hT hNb hcw hεr A zero facts)
      (S.circleCutExitOfFacts B hT hεr A zero (S.edgeExitAt2 B hT hNb hcw hεr A zero facts)
        cf))
    (rims : JunctionRimFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut
      ((S.closedStagesAt B hT hεr A zero).rows (S.slimCutExit B hT hεr A zero X)
        (S.edgeExitAt2 B hT hNb hcw hεr A zero facts)
        (S.circleCutExitOfFacts B hT hεr A zero
          (S.edgeExitAt2 B hT hNb hcw hεr A zero facts) cf)))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_gate B hT hεr A zero X facts (S.goodCut_edgeSet_eq B hT hεr hNb hcw) cf
    faces rims hdesc hrank

end AtRowsFromJunctionEdge

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
end RowsFromJunctionEdge

section SlimKey

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section AtSlimKey

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem slimPiece_eq_preimage :
    S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier =
      S.chain.slimMap ⁻¹' (S.goodCut B hT hεr).D₃.carrier :=
  ((S.goodCut B hT hεr).slimSet_eq).symm

theorem slimPiece_frontier_facts :
    S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier ∩
        frontier S.chain.zeroUnion =
      S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
        S.chain.slimFacePoints) ∧
    frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) =
      S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).D₃.carrier \ Subtype.val ''
        interior (Subtype.val ⁻¹' (S.goodCut B hT hεr).D₃.carrier :
          Set S.chain.slimBs)) := by
  have h := S.chain.slim_piece_facts hεr (S.goodCut B hT hεr).K₃
    (S.goodCut B hT hεr).D₃ (S.goodCut B hT hεr).D₃_eq (S.goodCut B hT hεr).K₃_req
    (S.goodCut B hT hεr).K₃_faces (S.goodCut_D₃_reg B hT hεr)
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem relFrontier_iff_arcEnd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Bs : Set H} {D : SmoothCompactOneDomain Bs} {y : H} :
    y ∈ D.carrier \ Subtype.val '' interior (Subtype.val ⁻¹' D.carrier : Set Bs) ↔
      ∃ (k : Fin D.m) (b : Bool), y = D.arc k (iccEnd b) := by
  rw [D.relFrontier_eq]
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    rcases hk with rfl | rfl
    · exact ⟨k, false, by simp [iccEnd]⟩
    · exact ⟨k, true, by simp [iccEnd]⟩
  · rintro ⟨k, b, rfl⟩
    refine mem_iUnion.2 ⟨k, ?_⟩
    cases b
    · exact Or.inl (by simp [iccEnd])
    · exact Or.inr (by simp [iccEnd])

theorem M₂_frontier_facts :
    frontier (S.goodCut B hT hεr).M₂ =
      (frontier (interior S.chain.zeroUnion)ᶜ \
          S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) ∪
        (frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) \
          frontier (interior S.chain.zeroUnion)ᶜ) ∧
    S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier ∩
        (S.goodCut B hT hεr).M₂ =
      frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) \
        frontier (interior S.chain.zeroUnion)ᶜ := by
  have hreg' : (S.goodCut B hT hεr).K₃.carrier ∩ S.chain.slimC3 ⊆
      closure (Subtype.val '' interior (Subtype.val ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
        S.chain.slimC3) : Set S.chain.slimBs)) :=
    (S.goodCut B hT hεr).D₃_eq ▸ S.goodCut_D₃_reg B hT hεr
  obtain ⟨-, -, -, -, -, -, hM⟩ := S.chain.slimPiece_spec hεr
    (S.goodCut B hT hεr).K₃.isCompact_carrier (S.goodCut B hT hεr).K₃.subset_base
    (subset_union_right.trans (S.goodCut B hT hεr).K₃_req) hreg'
  obtain ⟨-, -, hfr, -, hsm, -⟩ := hM
  exact ⟨hfr, hsm⟩

theorem frontier_M₁_eq_zero (hεr : εr < 1 / 2) :
    frontier (interior S.chain.zeroUnion)ᶜ = frontier S.chain.zeroUnion :=
  Subset.antisymm (by rw [frontier_compl]; exact frontier_interior_subset)
    (S.chain.slim_zero_domain hεr).2

theorem facePoint_arcEnd {x : M.X}
    (hxS : x ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier)
    (hxZ : x ∈ frontier S.chain.zeroUnion) :
    ∃ (k : Fin (S.chain.slimD₃ hεr).m) (b : Bool),
      S.chain.slimMap x = (S.chain.slimD₃ hεr).arc k (iccEnd b) ∧
        S.chain.slimMap x ∈ S.chain.slimFacePoints := by
  have h1 := (S.slimPiece_frontier_facts B hT hεr).1
  have hx : x ∈ S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
      S.chain.slimFacePoints) := h1 ▸ ⟨hxS, hxZ⟩
  obtain ⟨hK, hF⟩ := hx
  have hD : S.chain.slimMap x ∈ (S.goodCut B hT hεr).D₃.carrier := by
    have h2 : x ∈ S.chain.slimMap ⁻¹' (S.goodCut B hT hεr).D₃.carrier :=
      (S.slimPiece_eq_preimage B hT hεr) ▸ hxS
    exact h2
  have hrel : S.chain.slimMap x ∈ Subtype.val '' interior (Subtype.val ⁻¹'
      (S.goodCut B hT hεr).K₃.carrier : Set S.chain.slimBs) := by
    by_contra hn
    exact disjoint_left.1 (S.goodCut B hT hεr).K₃_faces ⟨hK, hn⟩ hF
  have hb : S.chain.slimMap x ∈ (S.goodCut B hT hεr).D₃.carrier \ Subtype.val ''
      interior (Subtype.val ⁻¹' (S.goodCut B hT hεr).D₃.carrier :
        Set S.chain.slimBs) := by
    rw [S.goodCut_D₃_bdry B hT hεr]
    exact Or.inr ⟨hrel, hF⟩
  obtain ⟨k, b, hkb⟩ := (relFrontier_iff_arcEnd (D := S.chain.slimD₃ hεr)).1 hb
  exact ⟨k, b, hkb, hF⟩

theorem frontier_slim_arcEnd {x : M.X}
    (hx : x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier)) :
    ∃ (k : Fin (S.chain.slimD₃ hεr).m) (b : Bool),
      S.chain.slimMap x = (S.chain.slimD₃ hεr).arc k (iccEnd b) := by
  rw [(S.slimPiece_frontier_facts B hT hεr).2] at hx
  exact (relFrontier_iff_arcEnd (D := S.chain.slimD₃ hεr)).1 hx

theorem mem_frontier_slim_of_arcEnd {x : M.X} (k : Fin (S.chain.slimD₃ hεr).m)
    (b : Bool)
    (hx : S.chain.slimMap x = (S.chain.slimD₃ hεr).arc k (iccEnd b)) :
    x ∈ frontier (S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier) ∧
      x ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier := by
  have hb := (relFrontier_iff_arcEnd (D := S.chain.slimD₃ hεr)).2 ⟨k, b, hx⟩
  refine ⟨?_, ?_⟩
  · rw [(S.slimPiece_frontier_facts B hT hεr).2]
    exact hb
  · have h2 : x ∈ S.chain.slimMap ⁻¹' (S.goodCut B hT hεr).D₃.carrier := hb.1
    exact (S.slimPiece_eq_preimage B hT hεr).symm ▸ h2

theorem facePoint_of_frontier_slim {x : M.X}
    (hxS : x ∈ S.chain.slimPiece (S.goodCut B hT hεr).K₃.carrier)
    (hxM : x ∈ frontier (interior S.chain.zeroUnion)ᶜ) :
    S.chain.slimMap x ∈ S.chain.slimFacePoints := by
  have h1 := (S.slimPiece_frontier_facts B hT hεr).1
  have hx : x ∈ S.chain.slimMap ⁻¹' ((S.goodCut B hT hεr).K₃.carrier ∩
      S.chain.slimFacePoints) := h1 ▸ ⟨hxS, (S.frontier_M₁_eq_zero hεr) ▸ hxM⟩
  exact hx.2

end AtSlimKey

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
end SlimKey

section ZeroLabel

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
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

section AtZeroLabel

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem exists_unmatched_zero_boundary_face_of_edge_disk (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (e : Rw.edge.EdgeEnd) (k : S.ZeroCentreIndex)
    (hk : ∀ y : M.X, S.chain.toStageChainWithPlanes.cutQ 1 y =
        (S.closedStagesAt B hT hεr A zero).ιedge e.1.1 →
      S.toE.toRowsSource.height y ≤
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      y ∈ frontier (S.zeroDomain k) ∧
        S.chain.slimMap y ∉ (S.goodCut B hT hεr).K₃.carrier) :
    ∃ (i : Fin (S.closedStagesAt B hT hεr A zero).A.zero.count)
      (Fm : ModelBoundaryFace ((S.closedStagesAt B hT hεr A zero).A.zero.piece i)),
      Rw.edge.disk e.1 ⊆ ((S.closedStagesAt B hT hεr A zero).A.zero.piece i).map '' Fm.1 ∧
      ∀ e' : Rw.slimPieces.End, Rw.slimPieces.endKind e' ≠ some (Sum.inl ⟨i, Fm⟩) := by
  classical
  obtain ⟨σ, hσ⟩ := zero.link
  have hdisk : ∀ z, z ∈ Rw.edge.disk e.1 → ∃ y : M.X,
      S.chain.toStageChainWithPlanes.cutQ 1 y = (S.closedStagesAt B hT hεr A zero).ιedge e.1.1 ∧
        S.toE.toRowsSource.height y ≤
          (S.closedStagesAt B hT hεr A zero).A.edge.level ∧ M.ψ.toEquiv y = z := by
    intro z hz
    have hz' := (Set.ext_iff.1 (edgeBundle_disk_eq
      (S.closedStagesAt B hT hεr A zero).cut M.ψ.toEquiv (S.chain.toStageChainWithPlanes.cutQ 1)
      (S.closedStagesAt B hT hεr A zero).ιedge S.toE.toRowsSource.height
      Rw.edgeFacts (S.closedStagesAt B hT hεr A zero).edge_ident.proj_eq
      (S.closedStagesAt B hT hεr A zero).edge_ident.emb.injective
      (S.edge_parent_of_below B hT hεr A zero)
      (S.closedStagesAt B hT hεr A zero).edge_height e.1) z).1 hz
    obtain ⟨y, ⟨h1, h2⟩, hy⟩ := hz'
    exact ⟨y, h1, h2, hy⟩
  let i : Fin zero.rows.count := σ.symm k
  have hσi : σ i = k := σ.apply_symm_apply k
  have hbd : pieceBoundary (zero.rows.piece i) = M.ψ '' frontier (S.zeroDomain k) := by
    have h := (hσ i).2.1
    rw [hσi] at h
    exact h
  have hdiskb : Rw.edge.disk e.1 ⊆ pieceBoundary (zero.rows.piece i) := by
    intro z hz
    obtain ⟨y, h1, h2, rfl⟩ := hdisk z hz
    rw [hbd]
    exact ⟨y, (hk y h1 h2).1, rfl⟩
  obtain ⟨φ, hφe, hφ⟩ := Rw.edgeFacts.fibre_disk e.1
  have hdisk_eq : Rw.edge.disk e.1 = range φ := hφ.symm
  have hφc : Continuous φ := hφe.isEmbedding.continuous
  obtain ⟨hpre, z₀, hz₀⟩ :=
    DifferentialGeometry.Topology.isPreconnected_range_closedCell hφc
  have hz₀d : z₀ ∈ Rw.edge.disk e.1 := hdisk_eq ▸ hz₀
  have hfemb : Topology.IsClosedEmbedding (zero.rows.piece i).map :=
    (zero.rows.piece i).isClosedEmbedding_map
  have hdiskr : Rw.edge.disk e.1 ⊆ range (zero.rows.piece i).map := fun z hz => by
    obtain ⟨p, -, hp⟩ := hdiskb hz
    exact ⟨p, hp⟩
  have hQpre : IsPreconnected ((zero.rows.piece i).map ⁻¹' Rw.edge.disk e.1) := by
    refine hfemb.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset hdiskr]
    exact hdisk_eq ▸ hpre
  have hQsub : (zero.rows.piece i).map ⁻¹' Rw.edge.disk e.1 ⊆
      (𝓡∂ 3).boundary (zero.rows.piece i).Piece := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := hdiskb hp
    rw [← hfemb.injective hqp]
    exact hq
  obtain ⟨p₀, hp₀b, hp₀z⟩ := hdiskb hz₀d
  have hp₀Q : p₀ ∈ (zero.rows.piece i).map ⁻¹' Rw.edge.disk e.1 := by
    rw [mem_preimage, hp₀z]
    exact hz₀d
  let Fm : ModelBoundaryFace (zero.rows.piece i) := Component.of hp₀b
  have hdiskF : Rw.edge.disk e.1 ⊆ (zero.rows.piece i).map '' Fm.1 := fun z hz => by
    obtain ⟨p, hpb, hpz⟩ := hdiskb hz
    refine ⟨p, ?_, hpz⟩
    have hpQ : p ∈ (zero.rows.piece i).map ⁻¹' Rw.edge.disk e.1 := by
      rw [mem_preimage, hpz]
      exact hz
    exact hQpre.subset_connectedComponentIn hp₀Q hQsub hpQ
  refine ⟨i, Fm, hdiskF, fun e' hkind => ?_⟩
  have hsh := Rw.slim.shared_eq e' _ hkind
  have hz₀n : z₀ ∈ Rw.slimPieces.endSet e' := by
    rw [hsh]
    exact hdiskF hz₀d
  obtain ⟨p, -, hpz⟩ := hz₀n
  have hr : z₀ ∈ range (Rw.slimPieces.piece e'.1.1).map := ⟨p, hpz⟩
  rw [Rw.slim.piece_range e'.1.1] at hr
  obtain ⟨hpar, hcomp⟩ := hr
  obtain ⟨y, h1, h2, hyz⟩ := hdisk z₀ hz₀d
  have hD := (S.closedStagesAt B hT hεr A zero).slim_ident.proj_eq ⟨z₀, hpar⟩
  have hDmem : S.chain.slimMap (M.ψ.symm z₀) ∈ (S.goodCut B hT hεr).D₃.carrier := by
    have h0 : S.chain.slimMap (M.ψ.symm z₀) ∈
        (S.closedStagesAt B hT hεr A zero).ιslim ''
          (S.closedStagesAt B hT hεr A zero).cut.D₃ :=
      ⟨_, ((Rw.slim.componentEquiv e'.1.1).subset) hcomp, hD⟩
    rw [(S.closedStagesAt B hT hεr A zero).cut_D₃] at h0
    exact h0
  have hK3 : S.chain.slimMap y ∈ (S.goodCut B hT hεr).K₃.carrier := by
    have : M.ψ.symm z₀ = y := by
      rw [← hyz]
      exact M.ψ.toEquiv.symm_apply_apply y
    rw [this] at hDmem
    have h3 := (S.goodCut B hT hεr).D₃_eq ▸ hDmem
    exact h3.1
  exact (hk y h1 h2).2 hK3

end AtZeroLabel

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
end ZeroLabel
