module

public import DifferentialGeometry.Geometry.Collapse.Fibration.ConstantComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeConstantComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.HeightComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimConstantComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimDerivativeComparison

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem opNorm_lt_of_pointwise {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) {R : ℝ} (hR : 0 < R)
    {x : X} {k : ℕ} (F : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] EuclideanSpace ℝ (Fin k)) {c θ : ℝ}
    (hc : 0 ≤ c) (hcθ : c < θ) (hF : ∀ w, ‖F w‖ ≤ c * Real.sqrt (R⁻¹ ^ 2 * g.inner x w w)) :
    letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
    ‖F‖ < θ := by
  let _ := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
  have hle : ‖F‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
    have h := isMetricNorm_of_riemannianBundle (I := 𝓘(ℝ, E3)) (M := X)
      (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g) x w
    rw [scaleMetric_inner, ← ofReal_norm] at h
    rw [(ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (Real.sqrt_nonneg _)).mp h]
    exact hF w
  exact hle.trans_lt hcθ

theorem circle_chart_comparison_strict {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ : ℝ, 0 < η₂ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
      (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
        V),
      0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres) j (hj : j ∈ P.circle.centres),
        (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A : ℝ² →L[ℝ] ℝ², A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x ∈ ball i (10 * ρ i),
            ‖(ρ j / ρ i) • cgpCircleCoord P.toLocalChartFamily j hj x -
                A (cgpCircleCoord P.toLocalChartFamily i hi x) -
                (ρ j / ρ i) • circleRaw P j i‖ < θ ∧
            letI := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr (hρ i))
            ‖(ρ j / ρ i) • mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x -
                A.comp (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x)‖ < θ := by
  obtain ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, hrow⟩ := circle_row hθ hθ1 hν hν1
  refine ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V P hΛ hΔ
    hμ hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hβ2 hγ hσL i hi j hj hmeet
  obtain ⟨A, hA, -, htc⟩ := hrow P hΛ hΔ hμ hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hβ2 hγ hσL i hi j hj
    hmeet
  refine ⟨A, hA, fun x hx => ⟨(htc x hx).1.trans_lt (by linarith), ?_⟩⟩
  exact opNorm_lt_of_pointwise g (hρ i) _ (by linarith) (by linarith) (htc x hx).2

section EdgeConstantComparisonApplications

theorem edge_coord_c1_approximation_at_circle_centre {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Δ : ℝ, 3 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
      (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
        V),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → γ ≤ γ₀ → b ≤ η₁ → σc ≤ θ ^ 2 / 1000 →
      μ * Δ ≤ θ / 100 → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres), ∀ j ∈ P.edge.centres,
        (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A : ℝ² →L[ℝ] ℝ¹, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x ∈ ball i (10 * ρ i),
            ‖(ρ j / ρ i) • EuclideanSpace.single 0 (P.edge.coord j x) -
                A (cgpCircleCoord P.toLocalChartFamily i hi x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRaw P.toLocalChartFamily j i)‖ < θ ∧
            letI := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr (hρ i))
            ‖(ρ j / ρ i) • (mvfderiv 𝓘(ℝ, E3) (P.edge.coord j) x).smulRight
                  (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) -
                A.comp (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x)‖ < θ := by
  obtain ⟨σ, hσ, hσ1, γ₀, hγ₀, hrow⟩ := exists_edge_chart_comparison_of_circle_centre hθ hθ1 hν hν1
  refine ⟨σ, hσ, hσ1, γ₀, hγ₀, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, hrow'⟩ := hrow Δ hΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V P hΛ hμ hτ
    hLΛ hLmax he hT hν3 hβ3 hβ2σ hγ hb hσc hμΔ hσL i hi j hj hmeet
  obtain ⟨A, hA, -, htc⟩ := hrow' P hΛ hμ hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hγ hb hσc hμΔ hσL i hi
    j hj hmeet
  refine ⟨A, hA, fun x hx => ⟨(htc x hx).1.trans_lt (by linarith), ?_⟩⟩
  refine opNorm_lt_of_pointwise g (hρ i) _ (c := θ / 2) (by linarith) (by linarith) fun w => ?_
  have h := (htc x hx).2 w
  rw [sub_apply, smul_apply]
  convert h using 4
  · ext k
    fin_cases k
    simp
  · rfl

end EdgeConstantComparisonApplications

section HeightComparisonApplications

theorem edge_height_c1_approximation_at_circle_centre {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ : ℝ, 0 < η₂ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ ηc : ℝ, 0 < ηc ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
      (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
        V),
      0 ≤ Λ → 1200 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ 1 → 3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ →
      γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres),
        (∃ j ∈ P.edge.centres, (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty) →
        (∃ x ∈ ball i (10 * ρ i), 3 * Δ / 20 ≤ P.edge.smoothing x / ρ x) →
        ∃ B : ℝ² →L[ℝ] ℝ¹, B.comp (ContinuousLinearMap.adjoint B) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x ∈ ball i (10 * ρ i),
            ‖EuclideanSpace.single 0 (P.edge.smoothing x / ρ x - P.edge.smoothing i / ρ i) -
                B (cgpCircleCoord P.toLocalChartFamily i hi x -
                  cgpCircleCoord P.toLocalChartFamily i hi i)‖ < θ ∧
            letI := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr (hρ i))
            ‖(mvfderiv 𝓘(ℝ, E3) (fun y => P.edge.smoothing y / ρ y) x).smulRight
                  (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) -
                B.comp (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x)‖ < θ ∧
            ‖(mvfderiv 𝓘(ℝ, E3) (fun y => P.edge.smoothing y / ρ y) x).smulRight
                  (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ < 3 := by
  obtain ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, ηc, hηc, hrow⟩ := height_comparison hθ hθ1 hν hν1
  refine ⟨σ, hσ, hσ1, η₂, hη₂, γ₀, hγ₀, ηc, hηc, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V P hΛ hΔ
    hμ hτ hLΛ hLmax he hT hε hε1 hσc0 hσc1 hν3 hβ3 hβ2σ hβ2 hγ hγc hγcθ hβc hσL i hi hmeet
    ⟨x₀, hx₀, hx₀t⟩
  rcases (hrow P hΛ hΔ hμ hτ hLΛ hLmax he hT hε hε1 hσc0 hσc1 hν3 hβ3 hβ2σ hβ2 hγ hγc hγcθ hβc
    hσL i hi).2 hmeet with hlow | ⟨B, hB, hhigh⟩
  · exact absurd (hlow x₀ hx₀).1 (not_lt.mpr hx₀t)
  refine ⟨B, hB, fun x hx => ⟨(hhigh x hx).2.2.2.1.trans_lt (by linarith), ?_, ?_⟩⟩
  · refine opNorm_lt_of_pointwise g (hρ i) _ (c := θ / 20) (by positivity) (by linarith)
      fun w => ?_
    have h := ((hhigh x hx).2.2.2.2 w).1
    rw [sub_apply]
    convert h using 3
    · ext k
      fin_cases k
      simp
    · rfl
  · refine opNorm_lt_of_pointwise g (hρ i) _ (c := 2) (by norm_num) (by norm_num) fun w => ?_
    have h := ((hhigh x hx).2.2.2.2 w).2
    have e : (mvfderiv 𝓘(ℝ, E3) (fun y => P.edge.smoothing y / ρ y) x w) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        EuclideanSpace.single 0 (mvfderiv 𝓘(ℝ, E3) (fun y => P.edge.smoothing y / ρ y) x w) := by
      ext k
      fin_cases k
      simp
    conv_lhs => change ‖(mvfderiv 𝓘(ℝ, E3) (fun y => P.edge.smoothing y / ρ y) x w) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖
    rw [e, PiLp.norm_single, Real.norm_eq_abs]
    exact h

end HeightComparisonApplications

section SlimConstantComparisonApplications

theorem exists_slim_circle_first_derivative_approximation_parameters {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ Δ : ℝ, 1 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ}
      (P : LocalChartAtlasWithSlimValue X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
        T V vs),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → γ ≤ γ₀ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 →
      vs ≤ θ / 100 → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres), ∀ j (hj : j ∈ P.slim.centres),
        (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
        ∃ A : ℝ² →L[ℝ] ℝ¹, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x ∈ ball i (10 * ρ i),
            ‖(ρ j / ρ i) • EuclideanSpace.single 0 ((P.slim.centre j hj).coord x) -
                A (cgpCircleCoord P.toLocalChartFamily i hi x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawFirstCoord P.toLocalChartFamily j i)‖ < θ ∧
            letI := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr (hρ i))
            ‖(ρ j / ρ i) • (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x).smulRight
                  (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) -
                A.comp (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x)‖ < θ := by
  obtain ⟨σ, hσ, hσ1, γ₀, hγ₀, hrow⟩ := slim_constant_comparison hθ hθ1 hν hν1
  refine ⟨σ, hσ, hσ1, γ₀, hγ₀, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, hrow'⟩ := hrow Δ hΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs P hΛ hμ
    hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hγ hb hσs hσsθ hvs hσL i hi j hj hmeet
  obtain ⟨A, hA, -, htc⟩ := hrow' P hΛ hμ hτ hLΛ hLmax he hT hν3 hβ3 hβ2σ hγ hb hσs hσsθ hvs hσL
    i hi j hj hmeet
  refine ⟨A, hA, fun x hx => ⟨(htc x hx).1.trans_lt (by linarith), ?_⟩⟩
  refine opNorm_lt_of_pointwise g (hρ i) _ (c := θ / 2) (by linarith) (by linarith) fun w => ?_
  have h := (htc x hx).2 w
  rw [sub_apply, smul_apply]
  convert h using 4
  · ext k
    fin_cases k
    simp
  · rfl

end SlimConstantComparisonApplications

section SlimDerivativeComparisonApplications

theorem exists_slim_coordinate_comparison_parameters {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ)
        (P : LocalChartAtlasWithSlimValue X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
          e T V vs),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        ∀ i (hi : i ∈ P.slim.centres), ∀ j (hj : j ∈ sgpSlimList P.slim i), ∃ a : ℝ,
          (a = 1 ∨ a = -1) ∧
          ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
            (P.slim.cutoff j x ≠ 0 ∨
              slimCutoffProfile ((a * (P.slim.centre i hi).coord x +
                ρ j / ρ i * sgpRaw P.slim j i) / (ρ j / ρ i * (100000 * Δ))) ≠ 0) →
            (∀ w : TangentSpace 𝓘(ℝ, E3) x,
              |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj.1).coord x w -
                a * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| ≤
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
            |ρ j / ρ i * (P.slim.centre j hj.1).coord x -
              (a * (P.slim.centre i hi).coord x + ρ j / ρ i * sgpRaw P.slim j i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ := slim_affine_comparison hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs P hβ2
    hβ1 hLmax hΛ hLΛ hσs hσθ hvθ i hi j hj
  obtain ⟨a, ha, -, hD, hM, hV⟩ := h X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
    e T V vs P hβ2 hβ1 hLmax hΛ hLΛ hσs hσθ hvθ i hi j hj
  have hrj := hρ j
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hlt : 91 / 100 * (10 ^ 6 * Δ) * ρ j < 1000000 * Δ * ρ j := by
    have : 0 < Δ * ρ j := mul_pos hΔ0 hrj
    nlinarith only [this]
  refine ⟨a, ha, fun x hxi hcut => ?_⟩
  have hxj : x ∈ ball j (1000000 * Δ * ρ j) := by
    rcases hcut with hc | hc
    · have hc' : (P.slim.centre j hj.1).cutoff x ≠ 0 := by
        unfold SlimFamily.cutoff at hc
        rwa [dite_eq_left hj.1] at hc
      have hx := (P.slim.centre j hj.1).tsupport_cutoff_subset (subset_tsupport _ hc')
      rw [mem_closedBall] at hx
      rw [mem_ball]
      exact lt_of_le_of_lt hx hlt
    · have hle : 91 / 100 * (1000000 * Δ) * ρ j ≤ 1000000 * Δ * ρ j :=
        calc 91 / 100 * (1000000 * Δ) * ρ j
            = 91 / 100 * (10 ^ 6 * Δ) * ρ j := by norm_num
          _ ≤ 1000000 * Δ * ρ j := le_of_lt hlt
      exact _root_.Metric.ball_subset_ball hle (hM x hxi hc)
  exact ⟨hD x hxi hxj, hV x hxi hxj⟩

end SlimDerivativeComparisonApplications

end DifferentialGeometry.Geometry.Collapse
