import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopStageSlim
import DifferentialGeometry.Geometry.Fibration.StageCloudTestsReordered

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.MetricGeometry Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87
attribute [local instance] instMetricNC14_FXC2 instChartedNC14_FXC2 instMetricCC14_FXC2

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem loopSmall {θt θs c₁ Δ : ℝ} (hθt : 0 < θt) (hθs : 0 < θs) (hc₁ : 0 < c₁)
    (hΔ : 0 < Δ) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 / 100 ∧ m ≤ θt ^ 2 / 1000 ∧ m ≤ c₁ ^ 2 / 10 ^ 8 ∧
      m < θs ^ 2 / 10 ^ 6 ∧ m ≤ θt / 100 ∧ m < c₁ / 100 ∧ m < θs / 100 ∧
      m ≤ 1 / (1000 * (1000000 * Δ)) ∧ m < 1 / (100 * (1000000 * Δ)) := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 / 100 ∧ x < θt ^ 2 / 1000 ∧ x < c₁ ^ 2 / 10 ^ 8 ∧
      x < θs ^ 2 / 10 ^ 6 ∧ x < θt / 100 ∧ x < c₁ / 100 ∧ x < θs / 100 ∧
      x < 1 / (1000 * (1000000 * Δ)) ∧ x < 1 / (100 * (1000000 * Δ)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num),
      Ioo_mem_nhdsGT (show (0 : ℝ) < θt ^ 2 / 1000 by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < c₁ ^ 2 / 10 ^ 8 by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < θs ^ 2 / 10 ^ 6 by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < θt / 100 by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < c₁ / 100 by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < θs / 100 by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (1000 * (1000000 * Δ)) by positivity),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (100 * (1000000 * Δ)) by positivity)]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2⟩
  obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨x, h0, h1.le, h2.le, h3.le, h4, h5.le, h6, h7, h8.le, h9⟩

theorem loopLmax {σ L₁ L₂ Δ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hΔ : 0 < Δ) :
    ∃ L : ℝ, 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ L ∧ σ⁻¹ ≤ L ∧ L₁ ≤ L ∧ L₂ ≤ L := by
  have hA : 0 < 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) := by positivity
  have hσ' : 0 < σ⁻¹ := inv_pos.mpr hσ
  refine ⟨4 * (10 + 2 * (2000000 * Δ) + Δ / 3) + σ⁻¹ + L₁ + L₂, ?_, ?_, ?_, ?_⟩ <;> linarith

end DifferentialGeometry.Geometry.Collapse
