module

public import DifferentialGeometry.Geometry.Fibration.ActiveSupportBound
public import DifferentialGeometry.Geometry.Fibration.SlimComparisonList

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNSA_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNSA_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCSA_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem slim_and_zero_active_count_le
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (i : X) :
    ((sgpSlimList P.slim i).ncard : ℝ) +
        (zeroMeetingList P.zero i (95 / 100 * (1000000 * Δ))).ncard ≤ slimChartCountBound + 1 := by
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hT0, hℓ, hsmall⟩ := zero_smallness hΔ hLΛ hT
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hsmall' : 2 * (95 / 100 * (1000000 * Δ) / T) +
      2 * (95 / 100 * (1000000 * Δ) * ((Real.toNNReal Λ : NNReal) : ℝ)) ≤ 1 / 40 := by
    rwa [hc]
  have hz := ncard_zeroMeetingList_le_one P.zero P.lipschitz_scale he hT0 i hℓ hsmall'
  have hz' : ((zeroMeetingList P.zero i (95 / 100 * (1000000 * Δ))).ncard : ℝ) ≤ 1 := by
    exact_mod_cast hz
  have hS := sgpSlimList_ncard_le P.toLocalChartFamily hΔ0 hΛ hLΛ i
  linarith

end DifferentialGeometry.Geometry.Collapse
