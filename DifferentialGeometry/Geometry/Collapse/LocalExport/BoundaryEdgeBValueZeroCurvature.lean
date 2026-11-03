module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem edgeB_value_of_zeroCurvatureChartFamily {θ ν Δ : ℝ} (hθ : 0 < θ) (hν : 0 < ν)
    (hν1 : ν < 1 / 1000000) (hΔ : 1 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
        T V vs ζ Λz),
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 → b < 1 / 1000000 →
      s < 1 / 1000000 → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
      μ * Δ < θ / 100 →
      ∀ (i : X) (hi : i ∈ P.edge.centres) (j : X) (hj : j ∈ P.edge.centres),
      (tsupport ((LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.ofClosed P).edgeB.cutoff j) ∩
        ball i (20 * Δ * ρ i)).Nonempty →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * (LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.ofClosed P).edgeB.coordOfMem j hj x -
          (a * (LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.ofClosed P).edgeB.coordOfMem i hi x +
            ρ j / ρ i * (LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.ofClosed P).edgeB.coordOfMem j hj i)| < θ := by
  obtain ⟨σ, hσ, hσ1, η, hη, h⟩ := edgeB_value hθ hν hν1 hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
  exact h (LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.ofClosed P).toLocalChartFamilyWithEdgeFamilyOn

end DifferentialGeometry.Geometry.Collapse
