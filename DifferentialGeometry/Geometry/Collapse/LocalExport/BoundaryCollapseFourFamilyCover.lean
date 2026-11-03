module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamiliesOn
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData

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

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem LocalChartFamilyWithZeroModelsOn.four_family_cover {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ} {U₁ U₂ : Set X}
    (F : LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      U₁ U₂)
    {x : X} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) :
    (letI := F.instMetricN
     letI := F.instChartedN
     letI := F.instMetricC
     ∃ z, ∃ hz : z ∈ F.zero.centres, x ∈ ball z ((F.zero.zero z hz).radius / 10)) ∨
    (∃ j ∈ F.circle.centres, x ∈ ball j (2 * ρ j)) ∨
    (∃ j ∈ F.slim.centres, x ∈ ball j (2 * (Δ * ρ j))) ∨
    ∃ j ∈ F.edge.centres, dist x j < 2 * Δ * ρ j := by
  rcases F.exhaustion x hx₂ with h0 | h
  · left
    let _ := F.instMetricN
    let _ := F.instChartedN
    let _ := F.instMetricC
    obtain ⟨z, hz⟩ := mem_iUnion.mp (F.zero.covers_stratum ⟨hx₁, h0⟩)
    obtain ⟨hz, hx⟩ := mem_iUnion.mp hz
    exact ⟨z, hz, hx⟩
  · exact Or.inr h

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

end DifferentialGeometry.Geometry.Collapse
