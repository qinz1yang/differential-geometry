import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Collapse.StaticRegisterGram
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

theorem exists_closed_realization_gram (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ∃ T : ClosedStaticThresholds D, ClosedStaticStrategyRefines T U.withGram ∧
      ClosedStrategyBelow T U ∧ closedFamilyAtDensity K Wseq gseq T ∧
      ∀ R : ClosedStaticRegister D T, ∃ εr δ' Λz : ℝ, ∃ δ : ℝ, δ < δ' ∧ ∀ m, R.later.tail ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m), ∃ F : ClosedFamilyInstanceDensity K R M δ εr Λz,
          circleCoordGramQuadBound F.family.toLocalChartAtlas (3 * R.later.circle.γ) := by
  obtain ⟨T, hTU, -, -, hfam⟩ :=
    exists_closed_realization_density K hK A hA Wseq gseq hf hg U.withGram
  have hb : ClosedStrategyBelow T U.withGram := hTU.below
  refine ⟨T, hTU, hb.transitive U.withGram_below, hfam, fun R => ?_⟩
  obtain ⟨εrF, δ'F, ΛzF, hF⟩ := hfam
  obtain ⟨-, -, -, -, -, -, δc, -, hδc, ht⟩ := hF R
  refine ⟨εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
    R.later.split.β₁, δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁, ΛzF R.stage R.later.circle R.later.excl R.later.err
    R.later.scale R.later.split.b R.later.split.β₁, δc, hδc, fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -, -⟩ := ht m hm
  exact ⟨M, F, (F.gram hb).1⟩

end DifferentialGeometry.Geometry.Collapse
