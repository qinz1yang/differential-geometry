module

public import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem BoundaryParameterThresholds.chain (Θ : BoundaryParameterThresholds) :
    ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ Θ.a₂ ∧ (β₀ = Θ.betaTwoUpperBound γ ∧
    ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ (σ₀ = Θ.S0 ⟨γ, βc, γc⟩ ∧ Δ₀ = Θ.deltaLowerBound ⟨γ, βc, γc⟩ ∧
    ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧ (τ₀ = Θ.T0 ⟨⟨γ, βc, γc⟩, β₂, Δ⟩ ∧
      bc₀ = Θ.bScaleUpperBound ⟨⟨γ, βc, γc⟩, β₂, Δ⟩ ∧
    ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ →
      μ ≤ 1 / 1000000 → 0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 → ε ≤ 1 / 10 ^ 8 →
      μ ≤ 1 / 10 ^ 8 →
    ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
      b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
      b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ Θ.a₂ → σ ≤ threeSplittingExclusionThreshold.{0, 0} → σ ≤ a₀ →
      (a₀ = Θ.sigmaEdgeUpperBound ⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩ ∧
      b₁ = Θ.bEdgeUpperBound ⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩ ∧
    ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
      100 * Δ * Λ ≤ 1 / 1000000 →
      2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
      Λ < s' / (100000000 * Δ ^ 2) → 100 * Δ * Λ ≤ 1 / 10 ^ 8 →
    ∃ w₀ : ℝ, 0 < w₀ ∧ (w₀ = Θ.wUpperBound ⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩ ∧
    ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 → ∃ bd₀ : ℝ, 0 < bd₀ ∧
      (bd₀ = Θ.bVolumeUpperBound ⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, w⟩ ∧
    ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → b < bd₀ →
    ∀ σs vs : ℝ, 0 < σs → σs ≤ 1 / 100 → 0 < vs → ∃ b₀ : ℝ, 0 < b₀ ∧
      (b₀ = Θ.betaOneSlimUpperBound ⟨⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, w⟩, b, σs, vs⟩ ∧
    ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ → β 1 < 1 →
      β 3 ≤ threeSplittingExclusionThreshold.{0, 0} →
    ∀ ζ cap : ℝ, β 1 < ζ → ζ < 1 → 0 < cap →
    ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ εr < cap ∧ 0 < δ' ∧ 0 < Λ' ∧
      (εr = Θ.epsilonRUpperBound ⟨⟨⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, w⟩, b, σs, vs⟩, β, ζ,
        cap⟩ ∧
      δ' = Θ.DP ⟨⟨⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, w⟩, b, σs, vs⟩, β, ζ,
        cap⟩ ∧
      Λ' = Θ.lambdaZUpperBound ⟨⟨⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, w⟩, b, σs, vs⟩, β, ζ,
        cap⟩)))))))) := by
  intro γ _ _
  refine ⟨Θ.betaTwoUpperBound γ, Θ.betaTwoUpperBound_pos γ, Θ.betaTwoUpperBound_le γ, rfl, fun βc γc _ _ _ _ => ?_⟩
  refine ⟨Θ.S0 ⟨γ, βc, γc⟩, Θ.S0_pos _, Θ.deltaLowerBound ⟨γ, βc, γc⟩, Θ.deltaLowerBound_pos _, rfl, rfl,
    fun β₂ Δ _ _ _ _ _ => ?_⟩
  refine ⟨Θ.T0 ⟨⟨γ, βc, γc⟩, β₂, Δ⟩, Θ.T0_pos _, Θ.bScaleUpperBound ⟨⟨γ, βc, γc⟩, β₂, Δ⟩, Θ.bScaleUpperBound_pos _, rfl, rfl,
    fun σc ε μ τ _ _ _ _ _ _ _ _ _ _ _ _ s b' s' _ _ _ _ _ _ _ _ => ?_⟩
  refine ⟨Θ.sigmaEdgeUpperBound ⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩,
    Θ.bEdgeUpperBound ⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, Θ.sigmaEdgeUpperBound_pos _, Θ.bEdgeUpperBound_pos _,
    fun σ _ _ _ _ => ⟨rfl, rfl, fun Λ _ _ _ _ _ _ _ => ?_⟩⟩
  refine ⟨Θ.wUpperBound ⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, Θ.wUpperBound_pos _, rfl,
    fun w _ _ _ => ?_⟩
  refine ⟨Θ.bVolumeUpperBound ⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, w⟩, Θ.bVolumeUpperBound_pos _, rfl,
    fun b _ _ _ _ _ _ σs vs _ _ _ => ?_⟩
  refine ⟨Θ.betaOneSlimUpperBound ⟨⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s, b', s'⟩, σ, Λ⟩, w⟩, b, σs, vs⟩,
    Θ.betaOneSlimUpperBound_pos _, rfl, fun β _ _ _ _ _ ζ cap _ _ hcap => ?_⟩
  exact ⟨_, _, _, Θ.epsilonRUpperBound_pos _, Θ.epsilonRUpperBound_lt _, Θ.epsilonRUpperBound_lt_cap ⟨⟨⟨⟨⟨⟨⟨γ, βc, γc⟩, β₂, Δ⟩, σc, ε, μ, τ, s,
    b', s'⟩, σ, Λ⟩, w⟩, b, σs, vs⟩, β, ζ, cap⟩ hcap, Θ.DP_pos _, Θ.lambdaZUpperBound_pos _, rfl, rfl, rfl⟩

theorem c14_stage_zero_dep (p : LocalChartFamilyBetaParameters) {r : ℝ} (hr : 0 < r)
    {Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ cap : ℝ, 0 < cap → ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ εr < cap ∧ 0 < δ' ∧
      0 < Λ' ∧ Q cap εr δ' Λ') :
    ∃ q : LocalChartFamilyZeroParameters, q.toLocalChartFamilyBetaParameters = p ∧ q.cap ≤ r ∧ Q q.cap q.εr q.δ' q.Λz := by
  have hcap : 0 < min r (1 / 100) := by positivity
  obtain ⟨εr, δ', Λz, hεr, hεr4, hεrcap, hδ', hΛz, hQ⟩ := h _ hcap
  exact ⟨{
    toLocalChartFamilyBetaParameters := p
    cap := min r (1 / 100)
    εr := εr
    δ' := δ'
    Λz := Λz
    cap_pos := hcap
    cap_le := min_le_right _ _
    εr_pos := hεr
    εr_lt := hεr4
    εr_lt_cap := hεrcap
    δ'_pos := hδ'
    Λz_pos := hΛz }, rfl, min_le_left _ _, hQ⟩

def LocalChartFamilyParameters.toBdryParams (P : LocalChartFamilyParameters) : BoundaryEarlyParams :=
  ⟨⟨⟨⟨⟨⟨⟨⟨P.γ, P.βc, P.γc⟩, P.β₂, P.Δ⟩, P.σc, P.ε, P.μ, P.τ, P.s, P.b', P.s'⟩, P.σ, P.Λ⟩, P.w⟩,
    P.b, P.σs, P.vs⟩, P.β, P.ζ, P.cap⟩, P.T, P.e⟩

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

open Set Function Filter

attribute [local instance] BoundaryStandingSequence.conn

structure BoundaryStratumThresholds extends BoundaryParameterThresholds where
  σC : ℝ
  ηC : ℝ
  sigmaEdge : BdryParamsScale → ℝ
  etaEdge : BdryParamsScale → ℝ
  sigmaSlim : BdryParamsScale → ℝ
  etaSlim : BdryParamsScale → ℝ
  σC_pos : 0 < σC
  ηC_pos : 0 < ηC
  sigmaEdge_pos : ∀ p, 0 < sigmaEdge p
  etaEdge_pos : ∀ p, 0 < etaEdge p
  sigmaSlim_pos : ∀ p, 0 < sigmaSlim p
  etaSlim_pos : ∀ p, 0 < etaSlim p

structure BoundaryEarlyScale (Θ : BoundaryStratumThresholds) (θ ν : ℝ) extends
    BoundaryEarlyOver Θ.toBoundaryParameterThresholds where
  γ_le_θ : γ ≤ θ ^ 2 / 10000000
  three_β₂_le_σC : 3 * β₂ ≤ Θ.σC
  β₂_le_θ : β₂ ≤ θ ^ 2 / 10000000
  μΔ_le_θ : μ * Δ ≤ θ / 4
  σc_le_θ : σc ≤ θ ^ 2 / 10000000
  three_b_le_σE : 3 * b ≤ Θ.sigmaEdge toBdryParamsScale
  b_mul_le : b * (2 * (421 * Δ + 1)) ≤ 1
  b_le_θ : b ≤ θ ^ 2 / 10000000
  vs_le_θ : vs ≤ θ / 4
  σs_le_θ : σs ≤ θ ^ 2 / 10000000
  three_ν_le : 3 * ν ≤ β 3
  two_β₁_le_ηC : 2 * β 1 ≤ Θ.ηC
  two_β₁_le_ηE : 2 * β 1 ≤ Θ.etaEdge toBdryParamsScale
  two_β₁_le_ηS : 2 * β 1 ≤ Θ.etaSlim toBdryParamsScale
  Δβ₁_lt : 1000000 * Δ * β 1 ^ 3 < 1
  three_β₁_le_σS : 3 * β 1 ≤ Θ.sigmaSlim toBdryParamsScale
  β₁_mul_le : β 1 * (2 * (1950002 * Δ + 1)) ≤ 1
  β₁_le_θ : β 1 ≤ θ ^ 2 / 10000000

end DifferentialGeometry.Geometry.Collapse
