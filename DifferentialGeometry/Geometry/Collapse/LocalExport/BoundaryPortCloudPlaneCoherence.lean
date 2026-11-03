module

public import DifferentialGeometry.Geometry.Collapse.BoundaryMarkerCloud

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

section Clouds

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem circleCoreSet_mono {θ θ' : ℝ} (h : θ ≤ θ') : circleCoreSet L Z θ ⊆ circleCoreSet L Z
    θ' := by
  rintro p ⟨j, hj, hη⟩
  exact ⟨j, hj, hη.trans h⟩

theorem edgeCoreSet_mono (hΔ : 0 ≤ Δ) {θ θ' : ℝ} (h : θ ≤ θ') :
    edgeCoreSet L θ ⊆ edgeCoreSet L θ' := by
  rintro p ⟨j, hj, hη, ht⟩
  exact ⟨j, hj, hη.trans (mul_le_mul_of_nonneg_right h hΔ),
    ht.trans (mul_le_mul_of_nonneg_right h hΔ)⟩

theorem slimCoreSet_mono (hΔ : 0 ≤ Δ) {θ θ' : ℝ} (h : θ ≤ θ') :
    slimCoreSet L θ ⊆ slimCoreSet L θ' := by
  rintro p ⟨j, hj, hη⟩
  refine ⟨j, hj, hη.trans ?_⟩
  have h5 : (0 : ℝ) ≤ 10 ^ 5 * Δ := by positivity
  nlinarith

end Clouds

end DifferentialGeometry.Geometry.Collapse
