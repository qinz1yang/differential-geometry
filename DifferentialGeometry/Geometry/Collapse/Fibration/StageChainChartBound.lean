module

public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateLowerBound
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRoughData

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem os_small
    (R : RoughStratumCharts P Ξ S eg cw) (st : Fin 3) : 8 * eg st * (1 + gafGraphOmega) ≤ 1 := by
  have hΩ := one_le_gafGraphOmega
  have h := (R.os st).2.2
  rw [lt_div_iff₀ (by positivity)] at h
  rcases le_or_gt 0 (eg st) with he | he
  · nlinarith [mul_nonneg he (sub_nonneg.mpr hΩ)]
  · nlinarith [mul_nonneg (neg_pos.mpr he).le (sub_nonneg.mpr hΩ)]

end StageChain

end DifferentialGeometry.Geometry.Collapse
