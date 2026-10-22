import DifferentialGeometry.Geometry.Fibration.ActualStagePlaneZeroBlock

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance instMetricNC14_PLNy {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNy {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNy {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem FirstStagePlanes_PLN.zsp01_input
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : FirstStagePlanes_PLN P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr)
    {εc σ : ℝ} (hε : 0 < εc) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (k : P.zero.finite_centres.toFinset) {p : X} {x :
        BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 0)
    (hρp : 200 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T < ρ p) :
    ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 0,
      (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
        ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty →
      (LinearMap.ker ((blockProjCLM_PLN (V
          := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)))ᗮ.starProjection y = 0 ∧
      A.plane y ≤ (LinearMap.ker ((blockProjCLM_PLN (V
          := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨h1, h2⟩ := A.zero_block hΔ hΛ hLΛ hT he hεr hε hσε x₀ k hpx hx hρp hy hmeet
  exact zeroBlock_input_PLN _ _ h1 h2

theorem EdgeStagePlanes_PLN.zsp01_input
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : EdgeStagePlanes_PLN P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr)
    {εc σ : ℝ} (hε : 0 < εc) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (k : P.zero.finite_centres.toFinset) {p : X} {x :
        BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 1)
    (hρp : 200 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T < ρ p) :
    ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 1,
      (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
        ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty →
      (LinearMap.ker ((blockProjCLM_PLN (V
          := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)))ᗮ.starProjection y = 0 ∧
      A.plane y ≤ (LinearMap.ker ((blockProjCLM_PLN (V
          := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨h1, h2⟩ := A.zero_block hΔ hΛ hLΛ hT he hεr hε hσε x₀ k hpx hx hρp hy hmeet
  exact zeroBlock_input_PLN _ _ h1 h2

theorem SlimStagePlanes_PLN.zsp01_input
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : SlimStagePlanes_PLN P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr)
    {εc σ : ℝ} (hε : 0 < εc) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (k : P.zero.finite_centres.toFinset) {p : X} {x :
        BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2)
    (hρp : 200 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T < ρ p) :
    ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 2,
      (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
        ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty →
      (LinearMap.ker ((blockProjCLM_PLN (V
          := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)))ᗮ.starProjection y = 0 ∧
      A.plane y ≤ (LinearMap.ker ((blockProjCLM_PLN (V
          := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨h1, h2⟩ := A.zero_block hΔ hΛ hLΛ hT he hεr hε hσε x₀ k hpx hx hρp hy hmeet
  exact zeroBlock_input_PLN _ _ h1 h2

end C14

end DifferentialGeometry.Geometry.Collapse
