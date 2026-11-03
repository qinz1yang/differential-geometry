module

public import DifferentialGeometry.Geometry.Fibration.StagePlaneTypes
public import DifferentialGeometry.Geometry.Fibration.CloudSmoothingRows
import all Mathlib.Geometry.Manifold.Submersion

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

local instance instMetricNC14A_CFSA {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14A_CFSA {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14A_CFSA {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem exists_firstStageSmoothing_of_tendsto_zero_scale (Kj : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
        1000000 * Δ * Λ < 1 / 100000 →
        ∀ sg eg : ℝ, 0 < sg → sg ≤ Ξ Γ / 640 →
        ∀ (A : FirstStagePlanes P Γ sg eg) (x₀ : X),
        Nonempty (CloudManifold (gafStageDim 0) Kj (Ξ Γ) cw
          (gafCloud P.toLocalChartFamily P.zero 0) (gafCloudEnlarged P.toLocalChartFamily P.zero 0)
          (fun x => sg * ρ (A.rsel x₀ x)) A.plane) := by
  obtain ⟨θ₁, hθ₁, Ξ, hΞ, h⟩ := exists_smoothing_modulus 0 Kj
  refine ⟨θ₁, hθ₁, Ξ, hΞ, fun Γ hΓ hΓθ => ?_⟩
  have hcw := (h Γ hΓ hΓθ).2.2
  refine ⟨hcw.choose, hcw.choose_spec.1, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sg eg hsg hsgΞ A x₀
  have hsel := A.rsel_spec x₀
    (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0))
    (fun x => (A.rpre_spec x).2)
  exact hcw.choose_spec.2 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs ζ Λz P hΛ hΔ hμ hτ he hLΛ (A.rsel x₀) hsel sg hsg hsgΞ A.plane
    (fun x hx => (A.dimension x hx).1) (A.cloudy (A.rsel x₀) hsel)

theorem exists_edgeStageSmoothing_of_tendsto_zero_scale (Kj : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
        1000000 * Δ * Λ < 1 / 100000 →
        ∀ sg eg : ℝ, 0 < sg → sg ≤ Ξ Γ / 640 →
        ∀ (A : EdgeStagePlanes P Γ sg eg) (x₀ : X),
        Nonempty (CloudManifold (gafStageDim 1) Kj (Ξ Γ) cw
          (gafCloud P.toLocalChartFamily P.zero 1) (gafCloudEnlarged P.toLocalChartFamily P.zero 1)
          (fun x => sg * ρ (A.rsel x₀ x)) A.plane) := by
  obtain ⟨θ₁, hθ₁, Ξ, hΞ, h⟩ := exists_smoothing_modulus 1 Kj
  refine ⟨θ₁, hθ₁, Ξ, hΞ, fun Γ hΓ hΓθ => ?_⟩
  have hcw := (h Γ hΓ hΓθ).2.2
  refine ⟨hcw.choose, hcw.choose_spec.1, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sg eg hsg hsgΞ A x₀
  have hsel := A.rsel_spec x₀
    (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1))
    (fun x => (A.rpre_spec x).2)
  exact hcw.choose_spec.2 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs ζ Λz P hΛ hΔ hμ hτ he hLΛ (A.rsel x₀) hsel sg hsg hsgΞ A.plane
    (fun x hx => (A.dimension x hx).1) (A.cloudy (A.rsel x₀) hsel)

theorem exists_slimStageSmoothing_of_tendsto_zero_scale (Kj : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
        1000000 * Δ * Λ < 1 / 100000 →
        ∀ sg eg : ℝ, 0 < sg → sg ≤ Ξ Γ / 640 →
        ∀ (A : SlimStagePlanes P Γ sg eg) (x₀ : X),
        Nonempty (CloudManifold (gafStageDim 2) Kj (Ξ Γ) cw
          (gafCloud P.toLocalChartFamily P.zero 2) (gafCloudEnlarged P.toLocalChartFamily P.zero 2)
          (fun x => sg * ρ (A.rsel x₀ x)) A.plane) := by
  obtain ⟨θ₁, hθ₁, Ξ, hΞ, h⟩ := exists_smoothing_modulus 2 Kj
  refine ⟨θ₁, hθ₁, Ξ, hΞ, fun Γ hΓ hΓθ => ?_⟩
  have hcw := (h Γ hΓ hΓθ).2.2
  refine ⟨hcw.choose, hcw.choose_spec.1, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sg eg hsg hsgΞ A x₀
  have hsel := A.rsel_spec x₀
    (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2))
    (fun x => (A.rpre_spec x).2)
  exact hcw.choose_spec.2 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs ζ Λz P hΛ hΔ hμ hτ he hLΛ (A.rsel x₀) hsel sg hsg hsgΞ A.plane
    (fun x hx => (A.dimension x hx).1) (A.cloudy (A.rsel x₀) hsel)

theorem exists_firstStageSmoothing_of_tolerance (Kj : ℕ) (εa : ℝ) (hεa : 0 < εa) (hεa10 : εa ≤ 1 / 10) :
    ∃ dstar : ℝ, 0 < dstar ∧ ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
        1000000 * Δ * Λ < 1 / 100000 →
        ∀ Γ sg eg : ℝ, 0 < Γ → Γ ≤ dstar → 0 < sg → 128 * εa⁻¹ * sg ≤ 1 / 5 →
        ∀ (A : FirstStagePlanes P Γ sg eg) (x₀ : X),
        Nonempty (CloudManifold (gafStageDim 0) Kj εa cw
          (gafCloud P.toLocalChartFamily P.zero 0) (gafCloudEnlarged P.toLocalChartFamily P.zero 0)
          (fun x => sg * ρ (A.rsel x₀ x)) A.plane) := by
  obtain ⟨dstar, hdstar, cw, hcw, h⟩ := exists_smoothing_on_cloud 0 Kj εa hεa hεa10
  refine ⟨dstar, hdstar, cw, hcw, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ Γ sg eg hΓ hΓd hsg hmo A x₀
  have hsel := A.rsel_spec x₀
    (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0))
    (fun x => (A.rpre_spec x).2)
  have hO := h X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ (A.rsel x₀) hsel sg hsg hmo A.plane (fun x hx => (A.dimension x hx).1) Γ hΓ
    hΓd (A.cloudy (A.rsel x₀) hsel)
  exact hO.elim fun O _ => ⟨O⟩

end DifferentialGeometry.Geometry.Collapse
