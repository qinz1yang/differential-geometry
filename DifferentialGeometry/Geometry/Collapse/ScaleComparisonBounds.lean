module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithScaleComparison
public import DifferentialGeometry.Geometry.Metric.ScaleComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace LocalChartAtlasWithResidual

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricSpaceN
    (L : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (L.N a) :=
  L.instMetricN a

local instance instChartedSpaceN
    (L : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (L.N a) :=
  L.instChartedN a

local instance instMetricSpaceC
    (L : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (L.C a) :=
  L.instMetricC a

theorem dist_lt_of_norm_coord_le
    (L : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {j : X} (hj : j ∈ L.circle.centres) {x : X} (hx : dist x j < 200 * ρ j)
    (h8 : let c := L.circle.chart j hj
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      ‖c.coord x‖ ≤ 8) :
    dist x j < 10 * ρ j := by
  have hres := L.circle_residual j hj
  have hx' : (ρ j)⁻¹ * dist x j < 200 := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  have h10 : (ρ j)⁻¹ * dist x j < 10 := hres x hx' h8
  have h := (inv_mul_lt_iff₀ (hρ j)).mp h10
  linarith

theorem zero_ratio_of_meets
    (L : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hT : 20 ≤ T) (hΛ : Λ ≤ 1 / 20) {c : X} (hc : c ∈ L.zero.centres) {p : X}
    (hmeet : (ball c (L.zero.zero c hc).radius ∩ ball p (10 * ρ p)).Nonempty) :
    T / 20 ≤ (L.zero.zero c hc).radius / ρ p := by
  have hTρ : T * ρ c ≤ (L.zero.zero c hc).radius := (L.zero.radius_mem c hc).1
  have hcp : dist c p ≤ 10 * (L.zero.zero c hc).radius :=
    DifferentialGeometry.Geometry.Metric.dist_le_ten_mul_of_lipschitz_scale_of_ball_inter
      (ρ := ρ) (Λ := Λ) (T := T) (r := (L.zero.zero c hc).radius) (c := c) (p := p)
      hρ L.lipschitz_scale hΛ hT hTρ hmeet
  exact L.zero_local_comparison c hc p hcp

end LocalChartAtlasWithResidual

end DifferentialGeometry.Geometry.Collapse
