module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithScaleComparison
public import DifferentialGeometry.Geometry.Fibration.EdgeComparisonList

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_ZERO
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zero_meeting_clauses
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (he : e < 1 / 40) (hT : 0 < T) (p : X) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) :
    (∀ k₁ (hk₁ : k₁ ∈ P.zero.centres) k₂ (hk₂ : k₂ ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₁ hk₁).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty →
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₂ hk₂).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty → k₁ = k₂) ∧
    ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty →
      (∀ x ∈ ball p (ℓ * ρ p),
        3 / 20 * (P.zero.zero k hk).radius < dist k x ∧
          dist k x < 19 / 20 * (P.zero.zero k hk).radius ∧
          (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
          dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
          T / 20 ≤ (P.zero.zero k hk).radius / ρ x) ∧
      ∃ O : Set X, IsOpen O ∧ ball p (ℓ * ρ p) ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.zero.zero k hk).radial O := by
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := P.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hsmall' : 2 * (ℓ / T) + 2 * (ℓ * ((Real.toNNReal Λ : NNReal) : ℝ)) ≤ 1 / 40 := by
    rwa [hc]
  obtain ⟨huniq, hshell⟩ := zero_supports_meeting_ball_shell P.zero hρL he hT p hℓ hsmall'
  refine ⟨huniq, fun k hk hmeet => ?_⟩
  obtain ⟨hball, hO⟩ := hshell k hk hmeet
  refine ⟨fun x hx => ?_, hO⟩
  have hr := (P.zero.zero k hk).radius_pos
  obtain ⟨h1, h2⟩ := hball x hx
  refine ⟨h1, h2, by linarith, by linarith, ?_⟩
  exact P.zero_local_comparison k hk x (by linarith)

theorem zero_smallness {Δ Λ T : ℝ} (hΔ : 1 ≤ Δ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hT : 1600 * (1000000 * Δ) ≤ T) :
    0 < T ∧ 0 < 95 / 100 * (1000000 * Δ) ∧
      2 * (95 / 100 * (1000000 * Δ) / T) + 2 * (95 / 100 * (1000000 * Δ) * Λ) ≤ 1 / 40 := by
  have hL : 0 < 1000000 * Δ := by positivity
  have hT0 : 0 < T := by linarith
  refine ⟨hT0, by positivity, ?_⟩
  have hq : 95 / 100 * (1000000 * Δ) / T ≤ 1 / 1600 := by
    rw [div_le_iff₀ hT0]
    linarith
  have hΛL : 95 / 100 * (1000000 * Δ) * Λ ≤ 1 / 100000 := by nlinarith
  linarith

theorem zero_clauses
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (i : X) :
    (∀ k₁ (hk₁ : k₁ ∈ P.zero.centres) k₂ (hk₂ : k₂ ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₁ hk₁).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k₂ hk₂).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      k₁ = k₂) ∧
    ∀ k (hk : k ∈ P.zero.centres),
      (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
      T / 20 ≤ (P.zero.zero k hk).radius / ρ i ∧
      (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
        3 / 20 * (P.zero.zero k hk).radius < dist k x ∧
          dist k x < 19 / 20 * (P.zero.zero k hk).radius ∧
          (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
          dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
          T / 20 ≤ (P.zero.zero k hk).radius / ρ x) ∧
      ∃ O : Set X, IsOpen O ∧ ball i (95 / 100 * (1000000 * Δ) * ρ i) ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.zero.zero k hk).radial O := by
  obtain ⟨hT0, hℓ, hsmall⟩ := zero_smallness hΔ hLΛ hT
  obtain ⟨huniq, hcl⟩ := zero_meeting_clauses P hΛ he hT0 i hℓ hsmall
  refine ⟨huniq, fun k hk hmeet => ?_⟩
  obtain ⟨hball, hO⟩ := hcl k hk hmeet
  have hi : i ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i) := mem_ball_self (mul_pos hℓ (hρ i))
  exact ⟨(hball i hi).2.2.2.2, hball, hO⟩

end DifferentialGeometry.Geometry.Collapse
