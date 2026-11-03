module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithCircleAndZeroModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBallApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace LocalChartAtlas

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN_packets
    (L : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (L.N a) :=
  L.instMetricN a

local instance instChartedN_packets
    (L : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (L.N a) :=
  L.instChartedN a

local instance instMetricC_packets
    (L : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (L.C a) :=
  L.instMetricC a

theorem exhaustion_four_kinds
    (L : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 0 < Δ) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (x : X) :
    (∃ i, ∃ hi : i ∈ L.zero.centres, x ∈ ball i ((L.zero.zero i hi).radius / 10)) ∨
      (∃ j ∈ L.circle.centres, L.circle.cutoff j x = 1) ∨
      (∃ j ∈ L.slim.centres, L.slim.cutoff j x = 1) ∨
      ∃ j ∈ L.edge.centres, L.edge.cutoff j x = 1 := by
  rcases L.exists_cutoff_eq_one hΔ hσs hσs1 x with h0 | h
  · exact Or.inl (L.zero.exists_mem_tenth_ball h0)
  · exact Or.inr h

end LocalChartAtlas

end DifferentialGeometry.Geometry.Collapse
