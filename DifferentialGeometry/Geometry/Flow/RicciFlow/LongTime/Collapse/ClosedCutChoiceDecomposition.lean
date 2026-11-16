module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainLinkValues
public import DifferentialGeometry.Geometry.Collapse.CutChoiceErrorBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedOrientedRealization
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainE

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem register_yields_cutChoice (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ D : ClosedCutChoice S S.bases74,
              M.ψ '' D.edgeSet = M.ψ '' D.M₂ ∩ (S.stageProjW 1 ⁻¹'
                (S.chain.toChain.finalBase 1 ∩
                  edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
                {x | S.edgeHeightW x ≤ R.edgeLevel}) ∧
              M.ψ '' D.M₃ ⊆ S.stageProjW 0 ⁻¹' (S.chain.toChain.finalBase 0 ∩
                circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) ∧
              M.ψ '' S.chain.zeroUnion ∪ M.ψ '' D.slimSet ∪ M.ψ '' D.M₂ = univ ∧
              ∀ j x, S.stageProjW j x =
                S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x)) := by
  obtain ⟨U', hU'U, hchain⟩ :=
    exists_chainEStrategy K (closedStrategyCompleteC (earlyDataShared K))
  obtain ⟨T, hTU', -, -, hfam⟩ :=
    exists_oriented_closed_realization K hK A hA Wseq gseq hf hg U'
  have hTU := hTU'.trans hU'U
  have hbU' : ClosedStrategyBelow T U' := hTU'.below
  have hb : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)) :=
    hTU.below
  obtain ⟨-, -, hgram, -⟩ := hb.complete_caps
  refine ⟨T, hTU, hTU.Nb_eq, hTU.cw_eq, fun R => ?_⟩
  obtain ⟨hγ0, hγ1, -⟩ := R.gram_request_of_below hgram
  obtain ⟨εrF, δ'F, ΛzF, hF⟩ := hfam
  obtain ⟨hεr0, hεr14, hεrε₀, -, -, hΛz, δc, -, -, ht⟩ := hF R
  refine ⟨εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
      R.later.split.β₁, δc, ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁, hεr0, hεr14, fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -, -⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  refine ⟨M, ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩, fun x₀ => ?_⟩
  obtain ⟨C, hCx⟩ := hchain T hbU' R F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections hεr0.le hεrε₀ hΛz x₀
  obtain ⟨D, hD⟩ := closed_link_values ⟨F, C⟩ (ClosedChainOrientedRowsSource.bases74 ⟨F, C⟩)
    (by linarith only [hεr14]) R.later.qe_le_half hγ0.le (by linarith only [hγ1])
  exact ⟨⟨F, C⟩, hCx, D, hD⟩

end DifferentialGeometry.Geometry.Collapse
