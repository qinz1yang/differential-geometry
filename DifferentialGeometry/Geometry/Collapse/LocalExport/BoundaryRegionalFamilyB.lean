import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalCircleResidual
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalEdgeDisk
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalFamily
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalSlimValue

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem four_family_cover_of_rank_le_two {X : Type} [mX : MetricSpace X]
    [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (circle : CircleFamilyOn 𝓘(ℝ, E3) X ρ hρ β U₁ U₂)
    (slim : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂)
    (E : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc Ue₁ Ue₂) (hΔ : 0 < Δ)
    {x : X} (hx1 : x ∈ U₁) (hx2 : x ∈ Ue₂) (hrank : scaledSplittingRank.{0, 0} ρ hρ β x ≤ 2) :
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 0 ∨
      (∃ j ∈ circle.centres, x ∈ ball j (2 * ρ j)) ∨
      (∃ j ∈ slim.centres, x ∈ ball j (2 * (Δ * ρ j))) ∨
      ∃ j ∈ E.centres, dist x j < 2 * Δ * ρ j := by
  rcases Nat.lt_or_ge (scaledSplittingRank.{0, 0} ρ hρ β x) 1 with h0 | h1
  · left
    change scaledSplittingRank.{0, 0} ρ hρ β x = 0
    omega
  rcases Nat.lt_or_ge (scaledSplittingRank.{0, 0} ρ hρ β x) 2 with h1' | h2
  · have hZ1 : x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1 := by
      change scaledSplittingRank.{0, 0} ρ hρ β x = 1
      omega
    by_cases hsl : (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
        Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
          (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) _ x (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))
    · obtain ⟨j, hj, hsub⟩ := slim.covers x ⟨hx1, hZ1⟩ hsl
      exact Or.inr (Or.inr (Or.inl ⟨j, hj, hsub (mem_ball_self (mul_pos hΔ (hρ x)))⟩))
    · exact Or.inr (Or.inr (Or.inr (E.covers_nonslim x ⟨hx2, hZ1⟩ hsl)))
  · have hZ2 : x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 2 := by
      change scaledSplittingRank.{0, 0} ρ hρ β x = 2
      omega
    obtain ⟨j, hj, hsub⟩ := circle.covers x ⟨hx1, hZ2⟩
    exact Or.inr (Or.inl ⟨j, hj, hsub (mem_ball_self (hρ x))⟩)

end DifferentialGeometry.Geometry.Collapse
