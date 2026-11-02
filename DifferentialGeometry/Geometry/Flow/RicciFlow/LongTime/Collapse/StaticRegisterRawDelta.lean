import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Collapse.StaticRegisterRawDelta
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Out

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

end Out

theorem exists_closed_realization_rawBuffer (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ∃ T : ClosedStaticThresholds D, ClosedStaticStrategyRefines T U.withRawβ₂ ∧
      ClosedStrategyBelow T U ∧ closedFamilyAtDensity K Wseq gseq T ∧
      ∀ R : ClosedStaticRegister D T,
        (0 < R.later.circle.δ ∧ R.later.circle.δ < R.later.circle.θ₂ ^ 2 / 10 ^ 8 ∧
          3 * R.later.excl.β₂ < R.later.circle.δ) ∧
        ∃ εr δ'cone Λz : ℝ, 0 < δ'cone ∧ 0 < εr ∧ εr < R.later.err.co.ε₀ ∧ 0 < Λz ∧
          ∃ δcone : ℝ, 0 < δcone ∧ δcone < δ'cone ∧ ∀ m, R.later.tail ≤ m →
            ∃ M : ClosedModel (Wseq m) (gseq m),
              ∃ F : ClosedFamilyInstanceDensity K R M δcone εr Λz,
                circleChartsRawBuffer F.family.toLocalChartAtlas R.later.circle.δ := by
  obtain ⟨T, hTU, -, -, hfam⟩ :=
    exists_closed_realization_density K hK A hA Wseq gseq hf hg U.withRawβ₂
  have hb : ClosedStrategyBelow T U.withRawβ₂ := hTU.below
  exact ⟨T, hTU, hb.transitive U.withRawβ₂_below, hfam,
    fun R => hfam.three_deltas hb R⟩

end DifferentialGeometry.Geometry.Collapse
