import DifferentialGeometry.Geometry.Fibration.CircleSlimFibrePropertiesApplications
import DifferentialGeometry.Geometry.Fibration.DihedralTinyCharts
import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreIsotopy
import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreIsotopyApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.CircleSlimChartBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.CircleSlimLocalTriviality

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

theorem row_strong {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K) :
    type_of% (StageChainWithAdjustmentBound.circle_slim_local_triviality C hβ hd hK oM) :=
  by exact C.circle_slim_local_triviality hβ hd hK oM

theorem eventually_exists_chain_with_circle_slim_local_triviality (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ᶠ m in atTop,
        ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ (hβ : R.β 2 ≤ 1 / 10000000) (hd : R.later.circle.γ + R.β 2 < 1 / 10) (h5 : 5 ≤ K),
              type_of% (StageChainWithAdjustmentBound.circle_slim_local_triviality S.chain hβ hd h5
                M.orientation) := by
  have key := exists_closedChainEZRowsSource_tcp01 K hK A hA Wseq gseq hf hg
  have h5 : 5 ≤ K := by omega
  refine key.imp fun T hT => ⟨hT.1, hT.2.1, fun R => ?_⟩
  exact (hT.2.2 R).2.imp fun εr h => h.imp fun δ h => h.imp fun Λz ht =>
    eventually_atTop.mpr ⟨R.later.tail, fun m hm => (ht m hm).imp fun M hM =>
      ⟨hM.1, fun x₀ => (hM.2 x₀).imp fun S hS =>
        ⟨hS, (hT.2.2 R).1.1, (hT.2.2 R).1.2, h5,
          by
            exact S.chain.circle_slim_local_triviality (hT.2.2 R).1.1 (hT.2.2 R).1.2 h5
              M.orientation⟩⟩⟩

section Dihedral

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_chain_with_circle_slim_local_triviality (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        ∃ (hβ : dihedralTinyRowBeta β₂ 2 ≤ 1 / 10000000)
          (hd : (0 : ℝ) + dihedralTinyRowBeta β₂ 2 < 1 / 10) (h5 : 5 ≤ 5),
          type_of% (StageChainWithAdjustmentBound.circle_slim_local_triviality C hβ hd h5
            dihedralTinyOrientation) := by
  exact (exists_dihedralTiny_zero_sublevel_chain Kj).imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun C hC => ⟨rfl, rfl, rfl, (dihedralTinyRowBeta_two _).trans_le hC.2.1,
      by rw [zero_add, dihedralTinyRowBeta_two]; linarith [hC.2.1], le_rfl,
      by
        exact C.circle_slim_local_triviality ((dihedralTinyRowBeta_two _).trans_le hC.2.1)
          (by rw [zero_add, dihedralTinyRowBeta_two]; linarith [hC.2.1]) le_rfl
          dihedralTinyOrientation⟩

end Dihedral

end DifferentialGeometry.Geometry.Collapse
