module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem not_hasEuclideanSplitting_three_of_rank_le_two {X : Type} [mX : MetricSpace X]
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {x : X}
    (h : scaledSplittingRank.{0, 0} ρ hρ β x ≤ 2) :
    ¬ @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x 3 (β 3) :=
  fun h3 => by
    have h' := @le_splittingRank.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x β 3 3 le_rfl
      h3
    change @splittingRank.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x β 3 ≤ 2 at h
    omega

section Final

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem LocalChartFamilyWithRankBoundOn.edgeB_domain_no_three
    (F : LocalChartFamilyWithRankBoundOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) :
    ∀ j ∈ F.edgeB.centres, ∀ x, dist x j < 1000 * Δ * ρ j → x ∈ U₁ ∧
      ¬ @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x 3 (β 3) :=
  fun j hj x hx =>
    ⟨F.edgeB_domain j hj (mem_ball.mpr hx),
      not_hasEuclideanSplitting_three_of_rank_le_two
        (F.rank_le_two x (F.edgeB_domain j hj (mem_ball.mpr hx)))⟩

theorem LocalChartFamilyWithRankBoundOn.edgeB_collar_no_three
    (F : LocalChartFamilyWithRankBoundOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ F.edgeB.centres) {x : X}
    (hx : dist x j < 100 * Δ * ρ j) :
    ¬ @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x 3 (β 3) := by
  have hd := dist_nonneg (x := x) (y := j)
  exact (F.edgeB_domain_no_three j hj x (by linarith)).2

end Final

end DifferentialGeometry.Geometry.Collapse
