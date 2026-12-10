module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeCenterSplittingExclusion

public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}

theorem EdgeFamily.mem_stratum_one_of_not_zero
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    {j : X} (hj : j ∈ F.centres)
    (h3 : ¬ @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, 0} X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) j 3 (β 3))
    (h0 : j ∉ scaledSplittingStratum.{u, 0} ρ hρ β 0) :
    j ∈ scaledSplittingStratum.{u, 0} ρ hρ β 1 := by
  have h2 : scaledSplittingRank.{u, 0} ρ hρ β j ≠ 2 :=
    DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_ne_two_of_scaled_edge.{u, 0, 0} ρ hρ β (F.strong j hj) hb hs hβ2
  have hle : scaledSplittingRank.{u, 0} ρ hρ β j ≤ 2 :=
    @DifferentialGeometry.Geometry.Metric.Approximation.splittingRank_le_two_of_no_three.{u, 0} X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) j β h3
  have hne : scaledSplittingRank.{u, 0} ρ hρ β j ≠ 0 := fun h => h0 h
  change scaledSplittingRank.{u, 0} ρ hρ β j = 1
  omega

end DifferentialGeometry.Geometry.Collapse
