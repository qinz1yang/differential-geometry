module

public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeZeroComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.OverlapBindingZeroRows
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroOverlapBinding
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroConstantComparison
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimZeroComparison

public section

section OverlapBindingZeroComparisonSource

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem zero_radial_comparison {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ : ℝ, 0 < η₂ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}
      (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
        T V ζ Λz),
      0 ≤ Λ → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → β 1 ≤ η₁ → 0 < ζ →
      ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres), ∀ k (hk : k ∈ P.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
        (Λz ≤ (P.zero.zero k hk).radius / ρ i ∧
          ∀ x ∈ ball i (10 * ρ i),
            (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
              dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
            ∀ ξ : ℝ², ‖ξ‖ = 1 →
            ∃ (y : X) (w₀ : TangentSpace 𝓘(ℝ, E3) x), g.inner x w₀ w₀ = 1 ∧
              ScaledGeodesicReaches g hmetric x w₀ y ∧
              397 * ρ i ≤ dist x y ∧ dist x y ≤ (400 + 3 * β 2) * ρ i ∧
              ‖circleRaw
                  P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i y -
                circleRaw
                  P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i x -
                (400 : ℝ) • ξ‖ < 2 * β 2 ∧
              x ∈ ball i (200 * ρ i) ∧ y ∈ ball i (201 * 10000 * ρ i) ∧ 201 * ρ i < dist x y ∧
              y ∈ ball i (1000 * ρ i) ∧ ρ i < dist x y ∧ ζ * dist x y < ρ i) ∧
        ∃ A₀ : ℝ² →L[ℝ] ℝ¹,
          A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
          (∀ x, dist x i < 1000 * ρ i →
            ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * (dist k x - dist k i)) -
              A₀ (circleRaw
                P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i x)‖ <
              θ ^ 2 / 2000) ∧
          ∀ x ∈ ball i (10 * ρ i),
            ‖EuclideanSpace.single 0 ((P.zero.zero k hk).radius / ρ i *
                  ((P.zero.zero k hk).radial x - (P.zero.zero k hk).radial i)) -
                A₀ (cgpCircleCoord P.toLocalChartFamily i hi x)‖ ≤ θ / 2 ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖EuclideanSpace.single 0 ((P.zero.zero k hk).radius / ρ i *
                    mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w) -
                  A₀ (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
                θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  obtain ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, η₁, hη₁, hrow⟩ := exists_coisometric_zero_comparison hθ hθ1 hν hν1
  refine ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz P hΛ
    hΔ hLΛ he hT hν3 hβ3 hβ2σ hβ2 hγ hβ1 hζ hζθ hεr hΛz hσL i hi k hk hmeet
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  have hζ1 : ζ ≤ 1 / 1000 := by linarith
  have hβ1000 : β 2 ≤ 1 / 1000 := by linarith
  exact ⟨zero_overlap_radius_and_circle_reach P hΛ hΔ hLΛ he hT hΛz hζ hζ1 hβ1000 hi hk hmeet,
    hrow P hΛ hΔ hLΛ he hT hν3 hβ3 hβ2σ hβ2 hγ hβ1 hζ hζθ hεr hΛz hσL i hi k hk hmeet⟩

theorem zero_edge_comparison {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz oM),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        σc ≤ θ ^ 2 / 10 ^ 8 → μ * Δ < θ / 100 → 0 < ζ → ζ ≤ θ ^ 2 / 10 ^ 8 →
        ζ ≤ 1 / (1000 * (1000000 * Δ)) → εr < θ / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edge.centres, ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
            (|(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
                (a₀ * P.edge.coord i x +
                  (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                |(P.zero.zero k hk).radius / ρ i *
                    mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
                  a₀ * mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w| < θ) ∧
            (99 / 100 * ρ i < ρ x ∧ ρ x < 101 / 100 * ρ i) ∧
            ((P.zero.zero k hk).radius / 10 ≤ dist k x ∧
              dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
              Λz ≤ (P.zero.zero k hk).radius / ρ x) ∧
            ∃ (y : X) (w₀ : TangentSpace 𝓘(ℝ, E3) x), g.inner x w₀ w₀ = 1 ∧
              ScaledGeodesicReaches g hmetric x w₀ y ∧
              |egpRaw P.edge i y - egpRaw P.edge i x - 400 * Δ * a₀| < 2 * b ∧
              (400 * Δ - 3 * b) * ρ i < dist x y ∧ dist x y < (400 * Δ + 3 * b) * ρ i ∧
              x ∈ ball i (100 * Δ * ρ i) ∧ y ∈ ball i (1000 * Δ * ρ i) ∧
              100 * Δ * ρ i < dist x y ∧
              x ∈ ball i (600 * Δ * ρ i) ∧ y ∈ ball i (600 * Δ * ρ i) ∧
              ρ x < dist x y ∧ dist x y < ζ⁻¹ * ρ x := by
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ := zero_row hΔ hβ₂ hβ₂1 hθ hθ1
  have hΔ0 : 0 < Δ := by linarith
  refine ⟨Lc, min η₀ (1 / (1000 * (1000000 * Δ))), hLc, lt_min hη₀ (by positivity), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hb hs hβ1 hLmax hΛ hLΛ he hT hTz hσc hμΔ hζ0 hζθ hζL hεr i hi k hk hmeet
  obtain ⟨a₀, ha₀, hal⟩ := h X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    ζ Λz P.toLocalChartAtlasWithZeroShell (hb.trans (min_le_left _ _)) hs (hβ1.trans (min_le_left _ _))
    hLmax hΛ hLΛ he hT hTz hσc hμΔ hζ0 (hζθ) hζL hεr i hi k hk hmeet
  refine ⟨a₀, ha₀, fun x hx => ⟨hal x hx, ?_⟩⟩
  obtain ⟨hρx, hshell, htest⟩ := edgeFamily_zero_comparison P hΛ (hΔ) hLΛ he hT hTz
    (hb.trans (min_le_right _ _)) hζ0 hζL hi x hx
  exact ⟨hρx, hshell k hk hmeet, htest a₀ ha₀⟩

theorem zero_slim_comparison {Δ β₂ θ E δr : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) (hδr : 0 < δr)
    (hδ1 : δr < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        ∀ i (hi : i ∈ P.slim.centres), ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧
            (∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
              |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * sgpRaw P.slim i x| < E) ∧
            (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              |(P.zero.zero k hk).radius / ρ i *
                  mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
                a₀ * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| ≤
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
            (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
              |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
                (a₀ * (P.slim.centre i hi).coord x +
                  (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ) ∧
            ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
              (99 / 100 * ρ i < ρ x ∧ ρ x < 101 / 100 * ρ i) ∧
              ((P.zero.zero k hk).radius / 10 ≤ dist k x ∧
                dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
                Λz ≤ (P.zero.zero k hk).radius / ρ x) ∧
              ∃ (y : X) (w₀ : TangentSpace 𝓘(ℝ, E3) x), g.inner x w₀ w₀ = 1 ∧
                ScaledGeodesicReaches g hmetric x w₀ y ∧
                |(ρ i)⁻¹ * dist x y - 10 * (1000000 * Δ)| < 2 * δr ∧
                10 * (1000000 * Δ) - δr < a₀ * (sgpRaw P.slim i y - sgpRaw P.slim i x) ∧
                x ∈ ball i (10 ^ 6 * Δ * ρ i) ∧ y ∈ ball i (10 ^ 6 * Δ / σs * ρ i) ∧
                10 ^ 6 * Δ * ρ i < dist x y ∧
                x ∈ ball i (30 * (1000000 * Δ) * ρ i) ∧ y ∈ ball i (30 * (1000000 * Δ) * ρ i) ∧
                ρ x < dist x y ∧ dist x y < ζ⁻¹ * ρ x := by
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ := zero_derivative_value_comparison_row hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  have hΔ0 : 0 < Δ := by linarith
  refine ⟨Lc, min η₀ (min (1 / (1000 * (1000000 * Δ))) (δr / 100)), hLc,
    lt_min hη₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hβ2 hβ1 hLmax hΛ hLΛ he hT hTz hσs hσθ hvs hζ hζθ hζL hεr i hi k hk hmeet
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  obtain ⟨a₀, ha₀, hRA, hder, hval⟩ := h X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ
    γ δ εr e T V vs ζ Λz P.toLocalChartAtlasWithSlimValueAndZeroShell hβ2 (hβ1.trans (min_le_left _ _)) hLmax hΛ hLΛ
    he hT hTz hσs hσθ hvs hζ hζθ hζL hεr i hi k hk hmeet
  refine ⟨a₀, ha₀, hRA, hder, hval, fun x hx => ?_⟩
  obtain ⟨hρx, hshell, htest⟩ := slimFamily_zero_comparison P hΛ hΔ hLΛ he hT hTz hδ1
    (hβ1.trans (min_le_right _ _)) hσs (by nlinarith) hζ hζL hi x hx
  exact ⟨hρx, hshell k hk hmeet, htest a₀ ha₀⟩

theorem zero_radial_comparison_far {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ : ℝ, 0 < η₂ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}
      (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
        T V ζ Λz),
      0 ≤ Λ → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → β 1 ≤ η₁ → 0 < ζ →
      ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      ∀ i ∈ P.circle.centres, ∀ k (hk : k ∈ P.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
        ∀ x ∈ ball i (10 * ρ i), ∀ ξ : ℝ², ‖ξ‖ = 1 →
          (∃ y : X, ρ i < dist x y) ∧
          ∃ A₀ : ℝ² →L[ℝ] ℝ¹,
            A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
            ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * (dist k x - dist k i)) -
              A₀ (circleRaw
                P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i x)‖ <
              θ ^ 2 / 2000 := by
  obtain ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, η₁, hη₁, hrow⟩ := zero_radial_comparison hθ hθ1 hν hν1
  refine ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz P hΛ
    hΔ hLΛ he hT hν3 hβ3 hβ2σ hβ2 hγ hβ1 hζ hζθ hεr hΛz hσL i hi k hk hmeet x hx ξ hξ
  obtain ⟨⟨-, hitems⟩, A₀, hA₀, hTR, -⟩ := hrow P hΛ hΔ hLΛ he hT hν3 hβ3 hβ2σ hβ2 hγ hβ1 hζ hζθ
    hεr hΛz hσL i hi k hk hmeet
  obtain ⟨-, -, hξrow⟩ := hitems x hx
  obtain ⟨y, -, -, -, -, -, -, -, -, -, -, hfar, -⟩ := hξrow ξ hξ
  exact ⟨⟨y, hfar⟩, A₀, hA₀, hTR x (by have := mem_ball.mp hx; linarith [(hρ i)])⟩

end DifferentialGeometry.Geometry.Collapse
end
end OverlapBindingZeroComparisonSource

section SlimStrictComparisonPackageSource

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem half_tolerance_bounds {θ E : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) :
    0 < θ / 2 ∧ θ / 2 < 1 ∧ θ / 2 < θ ∧ 0 < min (E / 2) ((θ / 2) ^ 2 / (2 * 10 ^ 6)) ∧
      min (E / 2) ((θ / 2) ^ 2 / (2 * 10 ^ 6)) < E ∧
      min (E / 2) ((θ / 2) ^ 2 / (2 * 10 ^ 6)) < (θ / 2) ^ 2 / 10 ^ 6 := by
  have h2 : 0 < (θ / 2) ^ 2 := by positivity
  refine ⟨by positivity, by linarith, by linarith, lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt ?_⟩
  apply div_lt_div_of_pos_left h2 (by positivity) (by norm_num)

theorem strict_slim_comparison {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < (θ / 2) ^ 2 / 10 ^ 6 → vs < θ / 2 / 100 →
        0 < ζ → ζ < (θ / 2) ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / 2 / (100 * (1000000 * Δ)) →
        ∀ i (hi : i ∈ P.slim.centres),
          (∀ j (hj : j ∈ sgpSlimList P.slim i), ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            (∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
              |ρ j / ρ i * sgpRaw P.slim j x - a * sgpRaw P.slim i x -
                ρ j / ρ i * sgpRaw P.slim j i| < E) ∧
            (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), x ∈ ball j (1000000 * Δ * ρ j) →
              ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj.1).coord x w -
                  a * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| ≤
                  θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) ∧
                (w ≠ 0 → |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj.1).coord x w -
                  a * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| <
                  θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))) ∧
            (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
              slimCutoffProfile ((a * (P.slim.centre i hi).coord x +
                ρ j / ρ i * sgpRaw P.slim j i) / (ρ j / ρ i * (100000 * Δ))) ≠ 0 →
              x ∈ ball j (91 / 100 * (1000000 * Δ) * ρ j)) ∧
            ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), x ∈ ball j (1000000 * Δ * ρ j) →
              |ρ j / ρ i * (P.slim.centre j hj.1).coord x -
                (a * (P.slim.centre i hi).coord x + ρ j / ρ i * sgpRaw P.slim j i)| < θ / 2) ∧
          ∀ k (hk : k ∈ P.zero.centres),
            (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
              ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
            ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧
              (∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
                |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * sgpRaw P.slim i x| < E) ∧
              (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                |(P.zero.zero k hk).radius / ρ i *
                    mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
                  a₀ * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| ≤
                  θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) ∧
                (w ≠ 0 → |(P.zero.zero k hk).radius / ρ i *
                    mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
                  a₀ * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| <
                  θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))) ∧
              ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
                |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
                  (a₀ * (P.slim.centre i hi).coord x +
                    (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ / 2 := by
  obtain ⟨hθ'0, hθ'1, -, hE'0, hE'E, hE'θ⟩ := half_tolerance_bounds hθ hθ1 hE
  set E' := min (E / 2) ((θ / 2) ^ 2 / (2 * 10 ^ 6)) with hE'def
  obtain ⟨L₁, η₁, hL₁, hη₁, h1⟩ := slim_affine_comparison hΔ hβ₂ hβ₂1 hθ'0 hθ'1 hE'0 hE'θ
  obtain ⟨L₂, η₂, hL₂, hη₂, h2⟩ := zero_derivative_value_comparison_row hΔ hβ₂ hβ₂1 hθ'0 hθ'1 hE'0 hE'θ
  refine ⟨max L₁ L₂, min η₁ η₂, lt_max_of_lt_left hL₁, lt_min hη₁ hη₂, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hβ2 hβ1 hLmax hΛ hLΛ he hT hTz hσs hσθ hvθ hζ0 hζθ hζL hεr i hi
  have hq : ∀ x (w : TangentSpace 𝓘(ℝ, E3) x), w ≠ 0 → 0 < (ρ i)⁻¹ ^ 2 * g.inner x w w :=
    fun x w hw => mul_pos (by have := hρ i; positivity) (g.pos x w hw)
  refine ⟨fun j hj => ?_, fun k hk hmeet => ?_⟩
  · obtain ⟨a, ha, hRA, hD, hM, hV⟩ := h1 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ
      γ δ εr e T V vs P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithSlimValue hβ2
      (hβ1.trans (min_le_left _ _)) ((le_max_left _ _).trans hLmax) hΛ hLΛ hσs hσθ hvθ i hi j hj
    refine ⟨a, ha, fun x hx => (hRA x hx).trans hE'E, fun x hxi hxj w =>
      ⟨hD x hxi hxj w, fun hw => DifferentialGeometry.Analysis.Real.lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) (hD x hxi hxj w)⟩,
      hM, hV⟩
  · obtain ⟨a₀, ha₀, hR0, hD, hV⟩ := h2 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ
      δ εr e T V vs ζ Λz P.toLocalChartAtlasWithSlimValueAndZeroShell hβ2 (hβ1.trans (min_le_right _ _))
      ((le_max_right _ _).trans hLmax) hΛ hLΛ he hT hTz hσs hσθ hvθ hζ0 hζθ hζL hεr i hi k hk
      hmeet
    refine ⟨a₀, ha₀, fun x hx => (hR0 x hx).trans hE'E, fun x hx w =>
      ⟨hD x hx w, fun hw => DifferentialGeometry.Analysis.Real.lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) (hD x hx w)⟩, hV⟩

theorem strict_slim_value_comparison {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < (θ / 2) ^ 2 / 10 ^ 6 → vs < θ / 2 / 100 →
        0 < ζ → ζ < (θ / 2) ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / 2 / (100 * (1000000 * Δ)) →
        ∀ i (hi : i ∈ P.slim.centres), ∀ j (hj : j ∈ sgpSlimList P.slim i), ∃ a : ℝ,
          (a = 1 ∨ a = -1) ∧
          ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), x ∈ ball j (1000000 * Δ * ρ j) →
            |ρ j / ρ i * (P.slim.centre j hj.1).coord x -
              (a * (P.slim.centre i hi).coord x + ρ j / ρ i * sgpRaw P.slim j i)| < θ ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x, w ≠ 0 →
              |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj.1).coord x w -
                a * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| <
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := strict_slim_comparison hΔ hβ₂ hβ₂1 hθ hθ1 hE
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hβ2 hβ1 hLmax hΛ hLΛ he hT hTz hσs hσθ hvθ hζ0 hζθ hζL hεr i hi j hj
  obtain ⟨a, ha, -, hD, -, hV⟩ := (hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz oM P hβ2 hβ1 hLmax hΛ hLΛ he hT hTz hσs hσθ hvθ hζ0 hζθ hζL hεr i hi).1 j hj
  exact ⟨a, ha, fun x hxi hxj => ⟨(hV x hxi hxj).trans (by linarith),
    fun w hw => (hD x hxi hxj w).2 hw⟩⟩

end DifferentialGeometry.Geometry.Collapse
end
end SlimStrictComparisonPackageSource
