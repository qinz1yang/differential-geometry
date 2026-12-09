module

public import DifferentialGeometry.Geometry.Collapse.CircleCutTrivialization
public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeRimRelInt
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

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem goodCut_M₃_saturated (A : SmoothStageBases S) (hNb : T.Nb = maxNb)
    (hcw : T.cw = maxCw) :
    (S.goodCut hT hεr).M₃ =
      S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' (S.goodCut hT hεr).C₁ := by
  have hE := R.edpE_numerics hT hNb hcw
  have hg7 := R.numerics hT
  have hfacts := (S.goodCut_facts hT hεr).2.2.2
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', hxx'⟩
    have hx'X : x' ∈ S.chain.circleDomain :=
      S.chain.mem_circleDomain_of_projection_mem_base_and_circleRatio (hfacts hx').1 (hfacts hx').2
    exact S.chain.cutRemainder_saturated A hg7.1 hg7.2 hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1
      hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2
      (S.goodCut hT hεr).K₃ (S.goodCut hT hεr).D₃
      (S.goodCut hT hεr).D₃_eq (S.goodCut hT hεr).K₃_req
      (S.goodCut hT hεr).K₃_faces (S.goodCut_D₃_reg hT hεr)
      (S.goodCut_D₃_bdry hT hεr) hx' hx'X hxx'.symm

theorem cut_M₃_eq_circleRegion (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    (S.closedStagesAt hT hεr A zero).cut.M₃ =
      (S.closedStagesAt hT hεr A zero).cut.circleRegion := by
  have hE := S.goodCut_edgeSet_eq hT hεr hNb hcw
  have hM3 : (S.closedStagesAt hT hεr A zero).cut.M₃ =
      M.ψ '' (S.goodCut hT hεr).M₃ := by
    change (S.closedStagesAt hT hεr A zero).cut.M₂ \
      Topology.relInterior (S.closedStagesAt hT hεr A zero).cut.M₂
        (S.closedStagesAt hT hεr A zero).cut.edgeSet = _
    refine (congrArg₂ (fun s t : Set W.Carrier => s \ Topology.relInterior s t)
      (S.cut_M₂_eq_image hT hεr A zero)
      (S.cut_edgeSet_eq_image hT hεr A zero hE)).trans ?_
    rw [DifferentialGeometry.Topology.relInterior_image_diffeomorph M.ψ,
      ← image_sdiff (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective]
    rfl
  have hR : (S.closedStagesAt hT hεr A zero).cut.circleRegion =
      M.ψ '' (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' (S.goodCut hT hεr).C₁) := by
    change {x | ∃ hx : x ∈ (S.closedStagesAt hT hεr A zero).A.circle.parent,
      (S.closedStagesAt hT hεr A zero).A.circle.proj ⟨x, hx⟩ ∈
        (S.closedStagesAt hT hεr A zero).cut.C₁} = _
    rw [stageSet (S.closedStagesAt hT hεr A zero).circle_ident,
      (S.closedStagesAt hT hεr A zero).cut_C₁]
    rfl
  exact hM3.trans ((congrArg (fun s : Set M.X => M.ψ '' s)
    (S.goodCut_M₃_saturated hT hεr A hNb hcw)).trans hR.symm)

def circleCutFactsAt2 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut hT hεr)) :
    CircleCutFacts (S.closedStagesAt hT hεr A zero).A
      (S.closedStagesAt hT hεr A zero).cut :=
  S.circleCutFactsOfSaturation hT hεr A zero Htail
    (S.cut_M₃_eq_circleRegion hT hεr A zero hNb hcw)

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
