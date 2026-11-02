import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithZeroCurvature
import DifferentialGeometry.Geometry.Metric.BallComparison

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

namespace LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricSpaceN
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (L.N a) :=
  L.instMetricN a

local instance instChartedSpaceN
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (L.N a) :=
  L.instChartedN a

local instance instMetricSpaceC
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (L.C a) :=
  L.instMetricC a

theorem zero_ratio_of_meets
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hT : 20 ≤ T) (hΛ : Λ ≤ 1 / 20) {c : X} (hc : c ∈ L.zero.centres) {p : X}
    (hmeet : (ball c (L.zero.zero c hc).radius ∩ ball p (10 * ρ p)).Nonempty) :
    T / 20 ≤ (L.zero.zero c hc).radius / ρ p := by
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := L.lipschitz_scale
  have hlip : ∀ x y : X, |ρ x - ρ y| ≤ max Λ 0 * dist x y := by
    intro x y
    have h := hρL.dist_le_mul x y
    rw [Real.dist_eq, Real.coe_toNNReal'] at h
    exact h
  have hdist := DifferentialGeometry.Geometry.Metric.dist_lt_three_mul_of_ball_inter_ball_of_lipschitz
    (hρ := hρ) hlip hT (max_le hΛ (by norm_num))
    (L.zero.zero c hc).radius_pos (L.zero.radius_mem c hc).1 hmeet
  exact L.zero_local_comparison c hc p (by
    have hr : 0 < (L.zero.zero c hc).radius := (L.zero.zero c hc).radius_pos
    nlinarith)

end LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn

end DifferentialGeometry.Geometry.Collapse
