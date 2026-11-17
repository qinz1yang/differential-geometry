module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutBaseDomain
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeRankTwoKernels
public import DifferentialGeometry.Analysis.LinearAlgebra.RankTwoSurjective
public import DifferentialGeometry.Geometry.Manifold.Submersion.Criteria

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

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem edge_cut_facts_rank_two (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    ∀ x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource,
      (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
        (mfderiv W.model (𝓡 1) ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
            (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) x v,
          mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x v) := by
  intro x hx
  obtain ⟨hp, hx'⟩ := S.rim_point_symm B hT hεr A zero x hx
  have hn := R.edpE_numerics hT hNb hcw
  obtain ⟨k, hk⟩ := S.chain.toStageChainWithPlanes.edge_coord_height_surj R.two_le_Δ
    hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1
    hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2 ⟨_, hp⟩ hx'
  have hG₁ : ContMDiff W.model 𝓘(ℝ, ℝ) ∞
      (S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm) :=
    (S.chain.toStageChainWithPlanes.contMDiff_edgeCoordG k).comp M.ψ.symm.contMDiff
  have hG₂ : ContMDiff W.model 𝓘(ℝ, ℝ) ∞
      (S.chain.toStageChainWithPlanes.edgeHeightGlobal ∘ M.ψ.symm) :=
    S.chain.toStageChainWithPlanes.contMDiff_edgeHeightGlobal.comp M.ψ.symm.contMDiff
  have hW := DifferentialGeometry.Geometry.Manifold.pair_realized_of_comp (I₂ := W.model)
    (φ := M.ψ) (p := M.ψ.symm (x : W.Carrier)) (q := (x : W.Carrier))
    (G₁ := S.chain.toStageChainWithPlanes.edgeCoordG k ∘ M.ψ.symm)
    (G₂ := S.chain.toStageChainWithPlanes.edgeHeightGlobal ∘ M.ψ.symm)
    (f₁ := S.chain.toStageChainWithPlanes.edgeCoordG k)
    (f₂ := S.chain.toStageChainWithPlanes.edgeHeightGlobal) (M.ψ.apply_symm_apply _)
    (M.ψ.mdifferentiable (by simp) (M.ψ.symm (x : W.Carrier)))
    (hG₁.contMDiffAt.mdifferentiableAt (by simp)) (hG₂.contMDiffAt.mdifferentiableAt (by simp))
    (funext fun q => congrArg (S.chain.toStageChainWithPlanes.edgeCoordG k) (M.ψ.symm_apply_apply q))
    (funext fun q => congrArg S.chain.toStageChainWithPlanes.edgeHeightGlobal
      (M.ψ.symm_apply_apply q)) hk
  obtain ⟨u, hu⟩ := S.exists_descended_functional_W A
    (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen k x
  have hB : Module.finrank ℝ (TangentSpace (𝓡 1)
      ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
        (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen x)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  refine DifferentialGeometry.Analysis.LinearAlgebra.surjective_pair_of_comp hB
    (mfderiv W.model (𝓡 1) ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
      (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) x).toLinearMap
    (mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x).toLinearMap
    u ?_
  intro r s
  obtain ⟨w, hw1, hw2⟩ := hW r s
  exact ⟨w, (hu w).trans hw1, (S.edgeHeight_mfderiv B hT hεr A zero x w).trans hw2⟩

theorem edgeCutFactsAt3 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut :=
  S.edgeCutFactsAt2 B hT hεr A zero hNb hcw Htail
    (S.edge_cut_facts_rank_two B hT hεr A zero hNb hcw)

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
