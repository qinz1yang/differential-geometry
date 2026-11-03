module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Fibration.OverlapBindingLift

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem scale_ratio_of_mem_ball
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {i x : X}
    (hx : x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i)) :
    99 / 100 * ρ i < ρ x ∧ ρ x < 101 / 100 * ρ i := by
  have hlip : |ρ x - ρ i| ≤ Λ * dist x i := by
    have h := L.lipschitz_scale.dist_le_mul x i
    rwa [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h
  exact rho_ratio (hρ i) hΛ hlip (mem_ball.mp hx) hLΛ

omit [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] in
theorem edge_ball_subset_enlarged_ball (hΔ : 1 ≤ Δ) {i : X} (hri : 0 < ρ i) :
    ball i (20 * Δ * ρ i) ⊆ ball i (95 / 100 * (1000000 * Δ) * ρ i) :=
  _root_.Metric.ball_subset_ball (by nlinarith)

theorem edgeFamily_zero_comparison
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hΛz : 20 * Λz ≤ T)
    (hbL : b ≤ 1 / (1000 * (1000000 * Δ))) (hζ0 : 0 < ζ)
    (hζL : ζ ≤ 1 / (1000 * (1000000 * Δ))) {i : X} (hi : i ∈ P.edge.centres) :
    ∀ x ∈ ball i (20 * Δ * ρ i),
      (99 / 100 * ρ i < ρ x ∧ ρ x < 101 / 100 * ρ i) ∧
      (∀ k (hk : k ∈ P.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
        (P.zero.zero k hk).radius / 10 ≤ dist k x ∧ dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
          Λz ≤ (P.zero.zero k hk).radius / ρ x) ∧
      ∀ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) →
      ∃ (y : X) (w₀ : TangentSpace 𝓘(ℝ, E3) x), g.inner x w₀ w₀ = 1 ∧
        ScaledGeodesicReaches g hmetric x w₀ y ∧
        |egpRaw P.edge i y - egpRaw P.edge i x - 400 * Δ * a₀| < 2 * b ∧
        (400 * Δ - 3 * b) * ρ i < dist x y ∧ dist x y < (400 * Δ + 3 * b) * ρ i ∧
        x ∈ ball i (100 * Δ * ρ i) ∧ y ∈ ball i (1000 * Δ * ρ i) ∧ 100 * Δ * ρ i < dist x y ∧
        x ∈ ball i (600 * Δ * ρ i) ∧ y ∈ ball i (600 * Δ * ρ i) ∧
        ρ x < dist x y ∧ dist x y < ζ⁻¹ * ρ x := by
  intro x hx
  have hΔ0 : 0 < Δ := by linarith
  have hT0 : 0 < T := by
    have : (0 : ℝ) < 1600 * (1000000 * Δ) := by positivity
    linarith
  have hsmall : 2 * (20 * Δ / T) + 2 * (20 * Δ * Λ) ≤ 1 / 40 := by
    have h1 : 20 * Δ / T ≤ 1 / 80000 := by
      rw [div_le_iff₀ hT0]
      linarith
    have h2 : 20 * Δ * Λ ≤ 1 / 5000000 := by nlinarith
    linarith
  obtain ⟨hρ1, hρ2⟩ := scale_ratio_of_mem_ball P.toLocalChartFamily hΛ hLΛ
    (edge_ball_subset_enlarged_ball hΔ (hρ i) hx)
  refine ⟨⟨hρ1, hρ2⟩, fun k hk hmeet => ?_, fun a₀ ha₀ => ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ := zero_adapted_ratio P.toLocalChartAtlasWithZeroShell hΛ he hT0 hΛz i
      (by positivity : (0 : ℝ) < 20 * Δ) hsmall hk hmeet x hx
    exact ⟨h1, h2, h4⟩
  · exact edgeFamily_exists_scaled_geodesic_edge_offset_far P.edge hΔ hbL hζ0 hζL hi hx hρ1 hρ2 ha₀

theorem slimFamily_zero_comparison
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hΛz : 20 * Λz ≤ T) {δr : ℝ} (hδ1 : δr < 1)
    (hβ : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δr / 100)) (hσs : 0 < σs)
    (hσs24 : σs * 24 ≤ 1) (hζ : 0 < ζ) (hζL : ζ < 1 / (100 * (1000000 * Δ))) {i : X}
    (hi : i ∈ P.slim.centres) :
    ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
      (99 / 100 * ρ i < ρ x ∧ ρ x < 101 / 100 * ρ i) ∧
      (∀ k (hk : k ∈ P.zero.centres),
        (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
        (P.zero.zero k hk).radius / 10 ≤ dist k x ∧ dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
          Λz ≤ (P.zero.zero k hk).radius / ρ x) ∧
      ∀ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) →
      ∃ (y : X) (w₀ : TangentSpace 𝓘(ℝ, E3) x), g.inner x w₀ w₀ = 1 ∧
        ScaledGeodesicReaches g hmetric x w₀ y ∧
        |(ρ i)⁻¹ * dist x y - 10 * (1000000 * Δ)| < 2 * δr ∧
        10 * (1000000 * Δ) - δr < a₀ * (sgpRaw P.slim i y - sgpRaw P.slim i x) ∧
        x ∈ ball i (10 ^ 6 * Δ * ρ i) ∧ y ∈ ball i (10 ^ 6 * Δ / σs * ρ i) ∧
        10 ^ 6 * Δ * ρ i < dist x y ∧
        x ∈ ball i (30 * (1000000 * Δ) * ρ i) ∧ y ∈ ball i (30 * (1000000 * Δ) * ρ i) ∧
        ρ x < dist x y ∧ dist x y < ζ⁻¹ * ρ x := by
  intro x hx
  obtain ⟨hT0, hℓ, hsmall⟩ := zero_smallness hΔ hLΛ hT
  obtain ⟨hρ1, hρ2⟩ := scale_ratio_of_mem_ball P.toLocalChartFamily hΛ hLΛ hx
  refine ⟨⟨hρ1, hρ2⟩, fun k hk hmeet => ?_, fun a₀ ha₀ => ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ := zero_adapted_ratio P.toLocalChartAtlasWithZeroShell hΛ he hT0 hΛz i hℓ
      hsmall hk hmeet x hx
    exact ⟨h1, h2, h4⟩
  · exact slimFamily_exists_scaled_geodesic_offset_far P.slim hΔ hδ1 hβ hσs hσs24 hζ hζL hi hx hρ1 hρ2 ha₀

theorem exists_zero_comparison_constants :
    ∃ Λ Δ e T Λz b ζ δr β₁ σs : ℝ, 0 ≤ Λ ∧ 1 ≤ Δ ∧ 1000000 * Δ * Λ < 1 / 100000 ∧ e < 1 / 40 ∧
      1600 * (1000000 * Δ) ≤ T ∧ 20 * Λz ≤ T ∧ b ≤ 1 / (1000 * (1000000 * Δ)) ∧ 0 < ζ ∧
      ζ ≤ 1 / (1000 * (1000000 * Δ)) ∧ ζ < 1 / (100 * (1000000 * Δ)) ∧ δr < 1 ∧
      β₁ ≤ min (1 / (1000 * (1000000 * Δ))) (δr / 100) ∧ 0 < σs ∧ σs * 24 ≤ 1 :=
  ⟨0, 1, 1 / 80, 1600 * 1000000, 0, 1 / 1000000000, 1 / 10000000000, 1 / 2, 1 / 10000000000,
    1 / 100, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    le_min (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem edgeFamily_zero_comparison_far
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hΛz : 20 * Λz ≤ T)
    (hbL : b ≤ 1 / (1000 * (1000000 * Δ))) (hζ0 : 0 < ζ)
    (hζL : ζ ≤ 1 / (1000 * (1000000 * Δ))) {i : X} (hi : i ∈ P.edge.centres) {x : X}
    (hx : x ∈ ball i (20 * Δ * ρ i)) {a₀ : ℝ} (ha₀ : a₀ = 1 ∨ a₀ = -1) :
    ∃ y : X, ρ i / 2 < dist x y := by
  obtain ⟨⟨hρ1, -⟩, -, htest⟩ :=
    edgeFamily_zero_comparison P hΛ hΔ hLΛ he hT hΛz hbL hζ0 hζL hi x hx
  obtain ⟨y, -, -, -, -, -, -, -, -, -, -, -, hfar, -⟩ := htest a₀ ha₀
  have := hρ i
  exact ⟨y, by linarith⟩

end DifferentialGeometry.Geometry.Collapse
