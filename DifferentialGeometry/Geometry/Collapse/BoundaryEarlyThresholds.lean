import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
import DifferentialGeometry.Geometry.Collapse.BoundaryCollarLinearCompletion

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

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
