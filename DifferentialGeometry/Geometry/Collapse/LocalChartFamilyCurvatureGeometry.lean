module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithSlimApproximationAndZeroShellSplitting
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyBindings
public import DifferentialGeometry.Geometry.Collapse.SlimChartAlignment
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroRawAlignment

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveLocalChartFamilyCurvatureEdgeApplications

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

local instance LocalChartAtlas.instMetricSpaceNCurvature
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance LocalChartAtlas.instChartedSpaceNCurvature
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance LocalChartAtlas.instMetricSpaceCCurvature
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem LocalChartAtlasWithZeroShell.zero_shell_rank
    (P : LocalChartAtlasWithZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      ζ Λz) {c : X} (hc : c ∈ P.zero.centres) {q : X}
    (hq1 : (P.zero.zero c hc).radius / 10 ≤ dist c q)
    (hq2 : dist c q ≤ 10 * (P.zero.zero c hc).radius) :
    @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q 1 (β 1) ∧
      @splittingRank.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q β 3 ≠ 0 := by
  obtain ⟨Zf, mZ, z, F, -⟩ := P.zero_shell_split c hc q hq1 hq2
  have h : @HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q 1 (β 1) :=
    ⟨Zf, mZ, z, ⟨F⟩⟩
  refine ⟨h, ?_⟩
  have h1 := @DifferentialGeometry.Geometry.Metric.Approximation.le_splittingRank.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q β 3 1
    (by norm_num) h
  omega

theorem LocalChartAtlas.zero_curvature_of_buffer
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hL : 400 * V ≤ Lmax) {c : X} (hc : c ∈ P.zero.centres) :
    ∀ y ∈ ball c (400 * (P.zero.zero c hc).radius),
      SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * ((P.zero.zero c hc).radius)⁻¹ ^ 2)) := by
  intro y hy
  have hr := (P.zero.zero c hc).radius_pos
  have hrV := (P.zero.radius_mem c hc).2
  have hρc := hρ c
  have hV : 0 < V := by
    by_contra hV
    have : V * ρ c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hV) hρc.le
    linarith
  have hsub : 400 * (P.zero.zero c hc).radius ≤ 400 * V * ρ c := by nlinarith
  have hbuf := P.sectional_buffer (400 * V) (by positivity) hL c y (_root_.Metric.ball_subset_ball hsub hy)
  refine hbuf.mono ?_
  have he : (1 / 60 : ℝ) ^ 2 * ((P.zero.zero c hc).radius)⁻¹ ^ 2 =
      ((60 * (P.zero.zero c hc).radius) ^ 2)⁻¹ := by
    field_simp
  rw [he, neg_le_neg_iff]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

theorem LocalChartFamilyWithZeroCurvatureAndEdgeSections.exists_edge_section
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz) {j : X} (hj : j ∈ P.edge.centres) :
    ∃ sec : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ) → X, Continuous sec ∧
      ∀ a : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ), P.edge.coord j (sec a) = a ∧
        0 ≤ P.edge.smoothing (sec a) / ρ (sec a) ∧
        P.edge.smoothing (sec a) / ρ (sec a) < Δ / 100 ∧ dist (sec a) j < 10 * Δ * ρ j := by
  have hnn := P.edge.smoothing_nonneg
  obtain ⟨sec, hsc, hsec⟩ := P.edge_section j hj
  refine ⟨sec, hsc, fun a => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hsec a
  have hrj := hρ j
  have hrs := hρ (sec a)
  refine ⟨?_, div_nonneg (hnn _) hrs.le, ?_, ?_⟩
  · simp only [EdgeFamily.coord, dite_eq_left hj]
    exact h1
  · have hq : P.edge.smoothing (sec a) / ρ j / (ρ (sec a) / ρ j) =
        P.edge.smoothing (sec a) / ρ (sec a) := by
      field_simp
    rw [← hq]
    exact h2
  · have h3' : (ρ j)⁻¹ * dist (sec a) j < 10 * Δ := h3
    rw [inv_mul_lt_iff₀ hrj] at h3'
    linarith

end DifferentialGeometry.Geometry.Collapse

end MoveLocalChartFamilyCurvatureEdgeApplications

section MoveZeroShellAlignment

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local instance LocalChartAtlasWithSlimValueAndZeroShell.instMetricSpaceN {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance LocalChartAtlasWithSlimValueAndZeroShell.instChartedSpaceN {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance LocalChartAtlasWithSlimValueAndZeroShell.instMetricSpaceC {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zero_smooth {Δ β₂ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        ∀ i (hi : i ∈ P.slim.centres), ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (10 ^ 6 * Δ * ρ i),
            |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * (P.slim.centre i hi).coord x| < E + vs := by
  obtain ⟨Lc, η₀, hLc, hη₀, hR0⟩ := zero_alignment_supplier hΔ hβ₂ hβ₂1 hE
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hβ2 hβ1 hLmax hΛ hLΛ he hT i hi k hk hmeet
  obtain ⟨a₀, ha₀, hal⟩ := hR0 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V ζ Λz P.toLocalChartAtlasWithZeroShell hβ2 hβ1 hLmax hΛ hLΛ he hT i hi k hk hmeet
  refine ⟨a₀, ha₀, fun x hx => ?_⟩
  have hri := hρ i
  have hx30 : x ∈ ball i (30 * (1000000 * Δ) * ρ i) := by
    refine _root_.Metric.ball_subset_ball ?_ hx
    nlinarith
  have h1 := hal x hx30
  have h2 := P.toLocalChartAtlasWithSlimValue.slim_value_sgpRaw hi hx
  have ha : |a₀| = 1 := by rcases ha₀ with h | h <;> simp [h]
  have h3 : |a₀ * sgpRaw P.slim i x - a₀ * (P.slim.centre i hi).coord x| < vs := by
    rw [← mul_sub, abs_mul, ha, one_mul, abs_sub_comm]
    exact h2
  calc |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * (P.slim.centre i hi).coord x|
      ≤ |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * sgpRaw P.slim i x| +
        |a₀ * sgpRaw P.slim i x - a₀ * (P.slim.centre i hi).coord x| := abs_sub_le _ _ _
    _ < E + vs := add_lt_add h1 h3

end DifferentialGeometry.Geometry.Collapse

end MoveZeroShellAlignment
