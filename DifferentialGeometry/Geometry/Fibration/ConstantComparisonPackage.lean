module

public import DifferentialGeometry.Geometry.Fibration.RawAlignmentFullPackage
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Fibration.SlimConstantComparison
public import DifferentialGeometry.Geometry.Fibration.SlimStrictComparisonPackage
public import DifferentialGeometry.Geometry.Fibration.ZeroConstantComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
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

theorem chart_comparison_family {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
    ∀ Δ : ℝ, 3 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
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
      σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → b ≤ η₁ → β 1 ≤ η₁ → 0 < σs →
      σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ → ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 →
      20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres),
        (∀ j (hj : j ∈ P.circle.centres),
          (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] ℝ², A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            (∀ x, dist x i < 1000 * ρ i →
              ‖(ρ j / ρ i) • circleRaw P.toLocalChartAtlas j x -
                A (circleRaw P.toLocalChartAtlas i x) -
                (ρ j / ρ i) • circleRaw P.toLocalChartAtlas j i‖ < θ ^ 2 / 1000) ∧
            ∀ x ∈ ball i (10 * ρ i),
              ‖(ρ j / ρ i) • cgpCircleCoord P.toLocalChartFamily j hj x -
                  A (cgpCircleCoord P.toLocalChartFamily i hi x) -
                  (ρ j / ρ i) • circleRaw P.toLocalChartAtlas j i‖ ≤ θ / 2 ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                ‖(ρ j / ρ i) • mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x w -
                    A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
                  θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        (∀ j (hj : j ∈ P.slim.centres), (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            (∀ x, dist x i < 1000 * ρ i →
              ‖(ρ j / ρ i) • EuclideanSpace.single 0 (slimRawFirstCoord P.toLocalChartFamily j x) -
                A (circleRaw P.toLocalChartAtlas i x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawFirstCoord P.toLocalChartFamily j i)‖ <
                θ ^ 2 / 1000) ∧
            ∀ x ∈ ball i (10 * ρ i),
              ‖(ρ j / ρ i) • EuclideanSpace.single 0 ((P.slim.centre j hj).coord x) -
                  A (cgpCircleCoord P.toLocalChartFamily i hi x) -
                  (ρ j / ρ i) • EuclideanSpace.single 0 (slimRawFirstCoord P.toLocalChartFamily j i)‖ ≤
                θ / 2 ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                ‖(ρ j / ρ i) • EuclideanSpace.single 0
                      (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w) -
                    A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
                  θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        (∀ j ∈ P.edge.centres, (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            (∀ x, dist x i < 1000 * ρ i →
              ‖(ρ j / ρ i) • EuclideanSpace.single 0 (edgeRaw P.toLocalChartFamily j x) -
                A (circleRaw P.toLocalChartAtlas i x) -
                (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRaw P.toLocalChartFamily j i)‖ <
                θ ^ 2 / 1000) ∧
            ∀ x ∈ ball i (10 * ρ i),
              ‖(ρ j / ρ i) • EuclideanSpace.single 0 (P.edge.coord j x) -
                  A (cgpCircleCoord P.toLocalChartFamily i hi x) -
                  (ρ j / ρ i) • EuclideanSpace.single 0 (edgeRaw P.toLocalChartFamily j i)‖ ≤
                θ / 2 ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                ‖(ρ j / ρ i) • EuclideanSpace.single 0
                      (mvfderiv 𝓘(ℝ, E3) (P.edge.coord j) x w) -
                    A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
                  θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            (∀ x, dist x i < 1000 * ρ i →
              ‖EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k x) -
                A (circleRaw P.toLocalChartAtlas i x) -
                EuclideanSpace.single 0 ((ρ i)⁻¹ * dist k i)‖ < θ ^ 2 / 1000) ∧
            ∀ x ∈ ball i (10 * ρ i),
              ‖EuclideanSpace.single 0
                    ((P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x) -
                  A (cgpCircleCoord P.toLocalChartFamily i hi x) -
                  EuclideanSpace.single 0
                    ((P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)‖ ≤ θ / 2 ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                ‖EuclideanSpace.single 0 ((P.zero.zero k hk).radius / ρ i *
                      mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w) -
                    A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ ≤
                  θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hθ2 : θ ^ 2 / 2000 < θ ^ 2 / 1000 := by
    have : 0 < θ ^ 2 := by positivity
    linarith
  obtain ⟨σ1, hσ1, hσ11, η21, hη21, γ01, hγ01, hcirc⟩ := circle_row hθ hθ1 hν hν1
  obtain ⟨σ2, hσ2, -, γ02, hγ02, hslim⟩ := slim_constant_comparison hθ hθ1 hν hν1
  obtain ⟨σ3, hσ3, -, γ03, hγ03, hedge⟩ := exists_edge_chart_comparison_of_circle_centre hθ hθ1 hν hν1
  obtain ⟨σ4, hσ4, -, η24, hη24, γ04, hγ04, η14, hη14, hzero⟩ := exists_coisometric_zero_comparison hθ hθ1 hν hν1
  set σ := min σ1 (min σ2 (min σ3 σ4)) with hσdef
  have hσ0 : 0 < σ := lt_min hσ1 (lt_min hσ2 (lt_min hσ3 hσ4))
  have hσle1 : σ ≤ σ1 := min_le_left _ _
  have hσle2 : σ ≤ σ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσle3 : σ ≤ σ3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσle4 : σ ≤ σ4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨σ, hσ0, hσle1.trans hσ11, min η21 η24, min γ01 (min γ02 (min γ03 γ04)),
    lt_min hη21 hη24, lt_min hγ01 (lt_min hγ02 (lt_min hγ03 hγ04)), fun Δ hΔ => ?_⟩
  have hΔ1 : (1 : ℝ) ≤ Δ := le_trans (by norm_num) hΔ
  obtain ⟨η12, hη12, hslimΔ⟩ := hslim Δ hΔ1
  obtain ⟨η13, hη13, hedgeΔ⟩ := hedge Δ hΔ
  refine ⟨min η12 (min η13 η14), lt_min hη12 (lt_min hη13 hη14), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hΛ hμ hτ hLΛ hLmax he hT hσcθ hμΔ hν3 hβ3 h3β2 hβ2 hγ hb hβ1 hσs hσsθ hvs hζ hζθ hεr hΛz hσL
    i hi
  have hinv : ∀ σ' : ℝ, σ ≤ σ' → σ'⁻¹ ≤ Lmax := fun σ' h => (inv_anti₀ hσ0 h).trans hσL
  have hCrow := hcirc P.toLocalChartAtlas hΛ hΔ1 hμ hτ hLΛ hLmax he hT hν3 hβ3
    (h3β2.trans hσle1) (hβ2.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) (hinv _ hσle1)
    i hi
  have hSrow := hslimΔ P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithSlimValue hΛ hμ hτ hLΛ hLmax he hT hν3
    hβ3 (h3β2.trans hσle2) (hγ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hβ1.trans (min_le_left _ _)) hσs hσsθ hvs (hinv _ hσle2) i hi
  have hErow := hedgeΔ P.toLocalChartAtlas hΛ hμ hτ hLΛ hLmax he hT hν3 hβ3 (h3β2.trans hσle3)
    (hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hb.trans ((min_le_right _ _).trans (min_le_left _ _))) hσcθ hμΔ (hinv _ hσle3) i hi
  have hZrow := hzero P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithZeroShell hΛ hΔ1 hLΛ he hT hν3 hβ3
    (h3β2.trans hσle4) (hβ2.trans (min_le_right _ _))
    (hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    (hβ1.trans ((min_le_right _ _).trans (min_le_right _ _))) hζ hζθ hεr hΛz (hinv _ hσle4) i hi
  refine ⟨fun j hj hm => hCrow j hj hm, fun j hj hm => ?_, fun j hj hm => ?_,
    fun k hk hm => ?_⟩
  · obtain ⟨A, hA, hR, hTC⟩ := hSrow j hj hm
    exact ⟨A, hA, fun x hx => (hR x hx).trans hθ2, hTC⟩
  · obtain ⟨A, hA, hR, hTC⟩ := hErow j hj hm
    exact ⟨A, hA, fun x hx => (hR x hx).trans hθ2, hTC⟩
  · obtain ⟨A, hA, hR, hTC⟩ := hZrow k hk hm
    refine ⟨A, hA, fun x hx => ?_, fun x hx => ?_⟩
    · rw [EuclideanSpace.single_zero_mul_sub_clm_sub_single_zero_mul]
      exact (hR x hx).trans hθ2
    · obtain ⟨hv, hd⟩ := hTC x hx
      refine ⟨?_, hd⟩
      rw [EuclideanSpace.single_zero_mul_sub_clm_sub_single_zero_mul]
      exact hv

theorem chart_comparison_family_strict {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
    ∀ Δ : ℝ, 3 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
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
      σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → b ≤ η₁ → β 1 ≤ η₁ → 0 < σs →
      σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ → ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 →
      20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      ∀ i (hi : i ∈ P.circle.centres),
        (∀ j (hj : j ∈ P.circle.centres),
          (tsupport (P.circle.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] ℝ², A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x ∈ ball i (10 * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x, w ≠ 0 →
              ‖(ρ j / ρ i) • mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x w -
                  A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ <
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        (∀ j (hj : j ∈ P.slim.centres), (tsupport (P.slim.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x ∈ ball i (10 * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x, w ≠ 0 →
              ‖(ρ j / ρ i) • EuclideanSpace.single 0
                    (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w) -
                  A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ <
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        (∀ j ∈ P.edge.centres, (tsupport (P.edge.cutoff j) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x ∈ ball i (10 * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x, w ≠ 0 →
              ‖(ρ j / ρ i) • EuclideanSpace.single 0
                    (mvfderiv 𝓘(ℝ, E3) (P.edge.coord j) x w) -
                  A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ <
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
        ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty →
          ∃ A : ℝ² →L[ℝ] E1, A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
            ∀ x ∈ ball i (10 * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x, w ≠ 0 →
              ‖EuclideanSpace.single 0 ((P.zero.zero k hk).radius / ρ i *
                    mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w) -
                  A (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily i hi) x w)‖ <
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, hη₂, hγ₀, hrow⟩ := chart_comparison_family hθ hθ1 hν hν1
  refine ⟨σ, hσ, hσ1, η₂, γ₀, hη₂, hγ₀, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, hrow'⟩ := hrow Δ hΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hΛ hμ hτ hLΛ hLmax he hT hσcθ hμΔ hν3 hβ3 h3β2 hβ2 hγ hb hβ1 hσs hσsθ hvs hζ hζθ hεr hΛz hσL
    i hi
  have hq : ∀ x (w : TangentSpace 𝓘(ℝ, E3) x), w ≠ 0 → 0 < (ρ i)⁻¹ ^ 2 * g.inner x w w :=
    fun x w hw => mul_pos (by have := hρ i; positivity) (g.pos x w hw)
  obtain ⟨hC, hS, hE, hZ⟩ := hrow' P hΛ hμ hτ hLΛ hLmax he hT hσcθ hμΔ hν3 hβ3 h3β2 hβ2 hγ hb hβ1
    hσs hσsθ hvs hζ hζθ hεr hΛz hσL i hi
  refine ⟨fun j hj hm => ?_, fun j hj hm => ?_, fun j hj hm => ?_, fun k hk hm => ?_⟩
  · obtain ⟨A, hA, -, hTC⟩ := hC j hj hm
    exact ⟨A, hA, fun x hx w hw =>
      DifferentialGeometry.Analysis.Real.lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) ((hTC x hx).2 w)⟩
  · obtain ⟨A, hA, -, hTC⟩ := hS j hj hm
    exact ⟨A, hA, fun x hx w hw =>
      DifferentialGeometry.Analysis.Real.lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) ((hTC x hx).2 w)⟩
  · obtain ⟨A, hA, -, hTC⟩ := hE j hj hm
    exact ⟨A, hA, fun x hx w hw =>
      DifferentialGeometry.Analysis.Real.lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) ((hTC x hx).2 w)⟩
  · obtain ⟨A, hA, -, hTC⟩ := hZ k hk hm
    exact ⟨A, hA, fun x hx w hw =>
      DifferentialGeometry.Analysis.Real.lt_mul_sqrt_of_le_half_mul_sqrt hθ (hq x w hw) ((hTC x hx).2 w)⟩

end DifferentialGeometry.Geometry.Collapse
