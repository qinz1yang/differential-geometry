module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Fibration.RawAlignmentZeroApplications
public import DifferentialGeometry.Analysis.Normed.LinearMap.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem single_mul_sub_clm_sub_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] E1) (r a c : ℝ) (u : F) :
    EuclideanSpace.single (0 : Fin 1) (r * a) - A u - EuclideanSpace.single 0 (r * c) =
      EuclideanSpace.single 0 (r * (a - c)) - A u := by
  rw [sub_right_comm, single_zero_sub, ← mul_sub]

theorem exists_zero_distance_alignment_parameters {E₀ ν : ℝ} (hE : 0 < E₀) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
      (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
        e T V vs ζ Λz oM),
      0 ≤ Λ → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 1 ≤ η₁ → σ⁻¹ ≤ Lmax →
      ∀ i ∈ P.circle.centres, ∀ k (hk : k ∈ P.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A₀ : ℝ² →L[ℝ] E1, A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x, dist x i < 1000 * ρ i →
            ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k x) -
                A₀ (circleRaw P.toLocalChartAtlas i x) -
                EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k i)‖ < E₀ := by
  obtain ⟨σ, hσ, hσ1, η₁, hη₁, hzero⟩ := exists_circle_zero_distance_alignment hE hν hν1
  refine ⟨σ, hσ, hσ1, η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM
    P hΛ hΔ hLΛ he hT hν3 hβ3 hβ2σ hβ1 hσL i hi k hk hmeet
  obtain ⟨A₀, hA₀, hal⟩ := hzero P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithZeroShell hΛ hΔ hLΛ he hT hν3
    hβ3 hβ2σ hβ1 hσL i hi k hk hmeet
  refine ⟨A₀, hA₀, fun x hx => ?_⟩
  rw [single_mul_sub_clm_sub_single]
  exact hal x hx

theorem exists_raw_alignment_parameters_all_markers {E₀ ν : ℝ} (hE : 0 < E₀) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ Δ : ℝ, 1 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
      (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
        e T V vs ζ Λz oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → β 1 ≤ η₁ → b ≤ η₁ → σ⁻¹ ≤ Lmax →
      ∀ i ∈ P.circle.centres,
        (∀ j ∈ P.circle.centres, (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] ℝ², A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x, dist x i < 1000 * ρ i →
              ‖(ρ j / ρ i) • circleRaw P.toLocalChartAtlas j x -
                A (circleRaw P.toLocalChartAtlas i x) -
                (ρ j / ρ i) • circleRaw P.toLocalChartAtlas j i‖ < E₀) ∧
        (∀ j ∈ P.slim.centres, (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x, dist x i < 1000 * ρ i →
              ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawFirstCoord P.toLocalChartFamily j x) -
                A (circleRaw P.toLocalChartAtlas i x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawFirstCoord P.toLocalChartFamily j i)‖ <
                E₀) ∧
        (∀ j ∈ P.edge.centres, (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x, dist x i < 1000 * ρ i →
              ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRaw P.toLocalChartFamily j x) -
                A (circleRaw P.toLocalChartAtlas i x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRaw P.toLocalChartFamily j i)‖ <
                E₀) ∧
        ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A₀ : ℝ² →L[ℝ] E1,
            A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x, dist x i < 1000 * ρ i →
              ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k x) -
                  A₀ (circleRaw P.toLocalChartAtlas i x) -
                  EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k i)‖ < E₀ := by
  obtain ⟨σ, hσ, hσ1, η₂, hη₂, hrow⟩ := rowZ hE hν hν1
  refine ⟨σ, hσ, hσ1, η₂, hη₂, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, hrow'⟩ := hrow Δ hΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hΛ hμ hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hβ2 hβ1 hb hσL i hi
  obtain ⟨hc, hsl, hed, hz⟩ := hrow' P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithZeroShell hΛ hμ hτ hLΛ
    hLmax he hT hν3 hβ3 hβ2σ hβ2 hβ1 hb hσL i hi
  refine ⟨hc, hsl, hed, fun k hk hmeet => ?_⟩
  obtain ⟨A₀, hA₀, hal⟩ := hz k hk hmeet
  refine ⟨A₀, hA₀, fun x hx => ?_⟩
  rw [single_mul_sub_clm_sub_single]
  exact hal x hx

theorem exists_zero_difference_alignment_parameters {E₀ ν : ℝ} (hE : 0 < E₀) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ Δ : ℝ, 1 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
      (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
        e T V vs ζ Λz oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → β 1 ≤ η₁ → b ≤ η₁ → σ⁻¹ ≤ Lmax →
      ∀ i ∈ P.circle.centres, ∀ k (hk : k ∈ P.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A₀ : ℝ² →L[ℝ] E1,
          A₀.comp (ContinuousLinearMap.adjoint A₀) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x y, dist x i < 1000 * ρ i → dist y i < 1000 * ρ i →
            ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * (dist k x - dist k y)) -
              A₀ (circleRaw P.toLocalChartAtlas i x -
                circleRaw P.toLocalChartAtlas i y)‖ < 2 * E₀ := by
  obtain ⟨σ, hσ, hσ1, η₂, hη₂, hrow⟩ := exists_raw_alignment_parameters_all_markers hE hν hν1
  refine ⟨σ, hσ, hσ1, η₂, hη₂, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, hrow'⟩ := hrow Δ hΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hΛ hμ hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hβ2 hβ1 hb hσL i hi k hk hmeet
  obtain ⟨A₀, hA₀, hal⟩ := (hrow' P hΛ hμ hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hβ2 hβ1 hb hσL i
    hi).2.2.2 k hk hmeet
  refine ⟨A₀, hA₀, fun x y hx hy => ?_⟩
  have h := norm_sub_sub_lt_of_affine A₀ (s := 1)
    (c := EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k i))
    (a := EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k x))
    (a' := EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k y))
    (by rw [one_smul]; exact hal x hx) (by rw [one_smul]; exact hal y hy)
  rw [one_smul, single_zero_sub, ← mul_sub] at h
  exact h

end DifferentialGeometry.Geometry.Collapse
