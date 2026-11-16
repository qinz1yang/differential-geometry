module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.CircleSlimFibrePropertiesSlim
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedOrientedChainRealization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem StageChainWithAdjustmentBound.circle_slim_chart_bounds {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K) :
    type_of% (StageChainWithAdjustmentBound.circle_and_slim_rows C hβ hd hK oM) :=
  by exact C.circle_and_slim_rows hβ hd hK oM

theorem exists_closedChainRowsSource_of_closedCollapseHypotheses (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        (R.β 2 ≤ 1 / 10000000 ∧ R.later.circle.γ + R.β 2 < 1 / 10) ∧
        ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
            ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ := by
  obtain ⟨T, hv, hTU, -, -, -, hR⟩ := exists_oriented_stage_chain_with_scale_bounds_of_density K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, fun R => ?_⟩
  obtain ⟨⟨-, -, -, -, ⟨-, hγ1, hβγ, hβ7⟩, -⟩, εr, -, Λz, δc, -, -, ht⟩ := hR R
  refine ⟨⟨by norm_num at hβ7 ⊢; exact hβ7, by linarith⟩, εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, -, -, -, -, -, -, hchain⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  refine ⟨M, ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩, fun x₀ => ?_⟩
  obtain ⟨C, hC, -⟩ := hchain x₀
  exact ⟨⟨F, C⟩, hC⟩

theorem eventually_exists_chain_with_circle_slim_chart_bounds (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ᶠ m in atTop,
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ (hβ : R.β 2 ≤ 1 / 10000000) (hd : R.later.circle.γ + R.β 2 < 1 / 10) (h5 : 5 ≤ K),
              type_of% (StageChainWithAdjustmentBound.circle_and_slim_rows S.chain hβ hd h5 M.orientation) := by
  have key := exists_closedChainRowsSource_of_closedCollapseHypotheses K hK A hA Wseq gseq hf hg
  have h5 : 5 ≤ K := by omega
  refine key.imp fun T hT => ⟨hT.1, hT.2.1, fun R => ?_⟩
  exact (hT.2.2 R).2.imp fun εr h => h.imp fun δ h => h.imp fun Λz ht =>
    eventually_atTop.mpr ⟨R.later.tail, fun m hm => (ht m hm).imp fun M hM =>
      ⟨hM.1, fun x₀ => (hM.2 x₀).imp fun S hS =>
        ⟨hS, (hT.2.2 R).1.1, (hT.2.2 R).1.2, h5,
          by exact S.chain.circle_and_slim_rows (hT.2.2 R).1.1 (hT.2.2 R).1.2 h5 M.orientation⟩⟩⟩

end DifferentialGeometry.Geometry.Collapse
