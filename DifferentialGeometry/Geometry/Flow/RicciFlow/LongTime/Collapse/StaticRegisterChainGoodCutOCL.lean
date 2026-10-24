import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutChoiceRegister74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdpE
import DifferentialGeometry.Geometry.Fibration.StageChainGoodCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCutOCL
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutChoiceRegister74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedStaticRegister

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}

end ClosedStaticRegister

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainEZRowsSource

theorem register_yields_goodCut (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ∃ hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)),
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ,
        ∃ hεr : εr < 1 / 2, ∀ m, R.later.tail ≤ m →
          ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            S.chain.zeroUnion ∪ (S.goodCut S.bases74 hT hεr).slimSet ∪
              (S.goodCut S.bases74 hT hεr).M₂ = univ ∧
            (∀ w ∈ (S.goodCut S.bases74 hT hεr).edgeBaseOpen,
              ∃ φ : ClosedCell 2 → M.X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
                range φ = {x | S.chain.toGaf02ChainE.cutQ 1 x = w ∧
                  S.toE.toRowsSource.height x ≤ R.edgeLevel}) ∧
            (∀ w ∈ (S.goodCut S.bases74 hT hεr).circleBaseOpen,
              ∃ f : Circle → M.X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
                range f = S.chain.toGaf02ChainE.cutQ 0 ⁻¹' {w}) := by
  obtain ⟨T, hTU, hNb, hcw, hR⟩ :=
    register_yields_cutChoice K hK A hA Wseq gseq hf hg
  have hb : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)) :=
    hTU.below
  refine ⟨T, hb, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, hεr0, hεr14, ht⟩ := hR R
  have hεr : εr < 1 / 2 := by linarith
  refine ⟨εr, δ, Λz, hεr, fun m hm => ?_⟩
  obtain ⟨M, hM, hS⟩ := ht m hm
  refine ⟨M, hM, fun x₀ => ?_⟩
  obtain ⟨S, hSx, D, hD⟩ := hS x₀
  refine ⟨S, hSx, (S.goodCut_facts S.bases74 hb hεr).2.2.1, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨φ, hφ, hr, -⟩ := S.goodCut_edge_disk S.bases74 hb hNb hcw hεr hw
    exact ⟨φ, hφ, hr⟩
  · exact S.goodCut_circle_fibre S.bases74 hb hεr hw

end DifferentialGeometry.Geometry.Collapse
