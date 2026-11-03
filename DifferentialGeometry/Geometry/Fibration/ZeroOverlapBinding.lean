module

public import DifferentialGeometry.Geometry.Fibration.OverlapBinding
public import DifferentialGeometry.Geometry.Fibration.ZeroMeetingClausesApplications
public import DifferentialGeometry.Geometry.Fibration.ZeroAdaptedPhysicalTest

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ}

local instance instMetricNZ_RFC23
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNZ_RFC23
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCZ_RFC23
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zero_overlap_radius_and_circle_reach
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hΛz : 20 * Λz ≤ T) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 1000)
    (hβ2 : β 2 ≤ 1 / 1000) {i : X} (hi : i ∈ P.circle.centres) {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty) :
    Λz ≤ (P.zero.zero k hk).radius / ρ i ∧
    ∀ x ∈ ball i (10 * ρ i),
      (P.zero.zero k hk).radius / 10 ≤ dist k x ∧ dist k x ≤ 10 * (P.zero.zero k hk).radius ∧
      ∀ ξ : ℝ², ‖ξ‖ = 1 →
      ∃ (y : X) (w₀ : TangentSpace 𝓘(ℝ, E3) x), g.inner x w₀ w₀ = 1 ∧
        ScaledGeodesicReaches g hmetric x w₀ y ∧
        397 * ρ i ≤ dist x y ∧ dist x y ≤ (400 + 3 * β 2) * ρ i ∧
        ‖circleRaw P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i y -
          circleRaw P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas i x -
          (400 : ℝ) • ξ‖ < 2 * β 2 ∧
        x ∈ ball i (200 * ρ i) ∧ y ∈ ball i (201 * 10000 * ρ i) ∧ 201 * ρ i < dist x y ∧
        y ∈ ball i (1000 * ρ i) ∧ ρ i < dist x y ∧ ζ * dist x y < ρ i := by
  let P' := P.toLocalChartAtlasWithResidual.toLocalChartAtlasWithEdgeDisk.toLocalChartAtlas
  have hri := hρ i
  have hin := circle_zero_shell_inputs P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ he hT hΛz i hk hmeet
  obtain ⟨-, -, hΛi⟩ := hin i (mem_ball_self (by positivity))
  refine ⟨hΛi, fun x hx => ?_⟩
  obtain ⟨h1, h2, -⟩ := hin x hx
  refine ⟨h1, h2, fun ξ hξ => ?_⟩
  have hs : ρ i / ρ i ∈ Ioo (99 / 100 : ℝ) (101 / 100) := by
    rw [div_self hri.ne']
    norm_num
  obtain ⟨y, w₀, hw₀, hgy, hD1, hD2, hlift, hxi, hyi, -, hsep, -, hTR⟩ :=
    circle_tests P' hi hs (by rw [dist_self]; positivity) hx hβ2 ξ hξ
  have hβ0 : 0 ≤ β 2 := by
    let Ai := P'.circleAdapted i hi
    let _ := Ai.instY
    exact (@KleinerLottApprox.error_pos X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ _ _
      Ai.split).le
  have hfar : ζ * dist x y < ρ i := by
    have hD : dist x y ≤ 401 * ρ i := by nlinarith
    have hζD : ζ * dist x y ≤ 1 / 1000 * (401 * ρ i) :=
      mul_le_mul hζ1 hD dist_nonneg (by norm_num)
    linarith
  exact ⟨y, w₀, hw₀, hgy, hD1, hD2, hlift, hxi, hyi, hsep, hTR, by linarith, hfar⟩

theorem zero_radial_mvfderiv_approx_dist_quotient
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hΛz : 20 * Λz ≤ T) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 1000)
    (hβ2 : β 2 ≤ 1 / 1000) {i : X} (hi : i ∈ P.circle.centres) {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball i (10 * ρ i)).Nonempty)
    {x : X} (hx : x ∈ ball i (10 * ρ i)) (ξ : ℝ²) (hξ : ‖ξ‖ = 1) :
    ∃ (y : X) (w₀ : TangentSpace 𝓘(ℝ, E3) x), g.inner x w₀ w₀ = 1 ∧
      |(P.zero.zero k hk).radius * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w₀ -
        (dist k y - dist k x) / dist x y| < ζ := by
  obtain ⟨hΛi, hrow⟩ := zero_overlap_radius_and_circle_reach P hΛ hΔ hLΛ he hT hΛz hζ hζ1 hβ2 hi hk hmeet
  obtain ⟨h1, h2, hξrow⟩ := hrow x hx
  obtain ⟨y, w₀, hw₀, hgy, -, -, -, -, -, -, -, hsep, hfar⟩ := hξrow ξ hξ
  exact ⟨y, w₀, hw₀, zero_adapted_test_phys P hk h1 h2 (hρ i) hΛi hζ hsep hfar w₀ hw₀ hgy⟩

end DifferentialGeometry.Geometry.Collapse
