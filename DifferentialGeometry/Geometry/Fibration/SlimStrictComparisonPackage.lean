module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Fibration.SlimZeroComparison

@[expose] public section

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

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

theorem lt_mul_sqrt_of_le_half_mul_sqrt {d θ q : ℝ} (hθ : 0 < θ) (hq : 0 < q)
    (h : d ≤ θ / 2 * Real.sqrt q) : d < θ * Real.sqrt q := by
  have hs := Real.sqrt_pos.mpr hq
  nlinarith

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
      ⟨hD x hxi hxj w, fun hw => lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) (hD x hxi hxj w)⟩,
      hM, hV⟩
  · obtain ⟨a₀, ha₀, hR0, hD, hV⟩ := h2 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ
      δ εr e T V vs ζ Λz P.toLocalChartAtlasWithSlimValueAndZeroShell hβ2 (hβ1.trans (min_le_right _ _))
      ((le_max_right _ _).trans hLmax) hΛ hLΛ he hT hTz hσs hσθ hvθ hζ0 hζθ hζL hεr i hi k hk
      hmeet
    refine ⟨a₀, ha₀, fun x hx => (hR0 x hx).trans hE'E, fun x hx w =>
      ⟨hD x hx w, fun hw => lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) (hD x hx w)⟩, hV⟩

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
