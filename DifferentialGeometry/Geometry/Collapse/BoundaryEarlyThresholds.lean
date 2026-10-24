import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyThresholdsBSTD1
import DifferentialGeometry.Geometry.Collapse.BoundaryPacketsOutBASeq

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence.conn

structure BoundaryProducerThresholdsBA extends BoundaryProducerThresholds where
  σC : ℝ
  ηC : ℝ
  SE : BdryParamsScale → ℝ
  HE : BdryParamsScale → ℝ
  SS : BdryParamsScale → ℝ
  HS : BdryParamsScale → ℝ
  σC_pos : 0 < σC
  ηC_pos : 0 < ηC
  SE_pos : ∀ p, 0 < SE p
  HE_pos : ∀ p, 0 < HE p
  SS_pos : ∀ p, 0 < SS p
  HS_pos : ∀ p, 0 < HS p

structure BoundaryEarlyOverBA (Θ : BoundaryProducerThresholdsBA) (θ ν : ℝ) extends
    BoundaryEarlyOver Θ.toBoundaryProducerThresholds where
  γ_le_θ : γ ≤ θ ^ 2 / 10000000
  three_β₂_le_σC : 3 * β₂ ≤ Θ.σC
  β₂_le_θ : β₂ ≤ θ ^ 2 / 10000000
  μΔ_le_θ : μ * Δ ≤ θ / 4
  σc_le_θ : σc ≤ θ ^ 2 / 10000000
  three_b_le_σE : 3 * b ≤ Θ.SE toBdryParamsScale
  b_mul_le : b * (2 * (421 * Δ + 1)) ≤ 1
  b_le_θ : b ≤ θ ^ 2 / 10000000
  vs_le_θ : vs ≤ θ / 4
  σs_le_θ : σs ≤ θ ^ 2 / 10000000
  three_ν_le : 3 * ν ≤ β 3
  two_β₁_le_ηC : 2 * β 1 ≤ Θ.ηC
  two_β₁_le_ηE : 2 * β 1 ≤ Θ.HE toBdryParamsScale
  two_β₁_le_ηS : 2 * β 1 ≤ Θ.HS toBdryParamsScale
  Δβ₁_lt : 1000000 * Δ * β 1 ^ 3 < 1
  three_β₁_le_σS : 3 * β 1 ≤ Θ.SS toBdryParamsScale
  β₁_mul_le : β 1 * (2 * (1950002 * Δ + 1)) ≤ 1
  β₁_le_θ : β 1 ≤ θ ^ 2 / 10000000

end DifferentialGeometry.Geometry.Collapse
