module

public import DifferentialGeometry.Analysis.Order.MonotoneBound
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCircleCore
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeComparisonList
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRawAlignment

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem rawAlignment_increment {Δ β₂ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ : ℝ)
        (L : LocalChartFamilyE X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → ∀ i ∈ L.edge.centres,
          (∀ j ∈ egpEdgeList L.toLocalChartFamily i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i), ∀ y ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * (egpRaw L.edge j x - egpRaw L.edge j y) -
                a * (egpRaw L.edge i x - egpRaw L.edge i y)| < 2 * E) ∧
          (∀ j ∈ egpSlimList L.toLocalChartFamily i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i), ∀ y ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * (sgpRaw L.slim j x - sgpRaw L.slim j y) -
                a * (egpRaw L.edge i x - egpRaw L.edge i y)| < 2 * E) := by
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ := exists_sign_raw_alignment_of_edge_chart hΔ hβ₂ hβ₂1 hE
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ L hb hs hβ1 hLmax hΛ hLΛ
    hμ hτ i hi
  obtain ⟨he, hsl⟩ := h X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ L hb hs hβ1 hLmax
    hΛ hLΛ hμ hτ i hi
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha, hER⟩ := he j hj
    exact ⟨a, ha, fun x hx y hy =>
      DifferentialGeometry.Analysis.Order.abs_increment_lt_of_affine (hER x hx) (hER y hy)⟩
  · obtain ⟨a, ha, hER⟩ := hsl j hj
    exact ⟨a, ha, fun x hx y hy =>
      DifferentialGeometry.Analysis.Order.abs_increment_lt_of_affine (hER x hx) (hER y hy)⟩

theorem self_increment {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (i x y : X) :
    |ρ i / ρ i * (egpRaw F i x - egpRaw F i y) - 1 * (egpRaw F i x - egpRaw F i y)| = 0 := by
  have hx := rawAlignment_self F i x
  have hy := rawAlignment_self F i y
  have hsplit : ρ i / ρ i * (egpRaw F i x - egpRaw F i y) - 1 * (egpRaw F i x - egpRaw F i y) =
      (ρ i / ρ i * egpRaw F i x - 1 * egpRaw F i x - ρ i / ρ i * egpRaw F i i) -
        (ρ i / ρ i * egpRaw F i y - 1 * egpRaw F i y - ρ i / ρ i * egpRaw F i i) := by ring
  rw [hsplit, hx, hy, sub_zero, abs_zero]

section EdgeComparisonListApplications

open _root_.Set _root_.Function _root_.Metric _root_.Bundle _root_.Manifold _root_.Filter
open scoped _root_.ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

universe u

section General

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}
  {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc : ℝ}

theorem edge_cutoff_eq_zero_of_unlisted
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) {i j x : X}
    (hj : j ∈ L.edge.centres) (hjl : j ∉ egpEdgeList L i) (hx : x ∈ ball i (20 * Δ * ρ i)) :
    L.edge.cutoff j x = 0 := by
  by_contra hne
  exact hjl ⟨hj, x, subset_tsupport _ hne, hx⟩

end General

section Packets

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNP
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNP
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCP
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem list_count_P
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : X) :
    ((egpEdgeList P.toLocalChartFamily i).ncard : ℝ) +
        (egpSlimList P.toLocalChartFamily i).ncard ≤ edgeSlimListCountBound :=
  list_count P.toLocalChartFamily hΛ hΔ hLΛ i

theorem zero_cutoff_unique_P
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T)
    {i : X} (hi : i ∈ P.edge.centres) {x : X} (hx : x ∈ ball i (20 * Δ * ρ i))
    {k₁ : X} (hk₁ : k₁ ∈ P.zero.centres) {k₂ : X} (hk₂ : k₂ ∈ P.zero.centres)
    (h₁ : Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero k₁ hk₁).radial x) ≠ 0)
    (h₂ : Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero k₂ hk₂).radial x) ≠ 0) :
    k₁ = k₂ := by
  have h := (edge_comparison_list_bounds P.toLocalChartFamilyE P.zero hΛ hΔ hμ hτ hLΛ he hT hi).2.2.2.2.2.1
  exact h k₁ hk₁ k₂ hk₂ ⟨x, subset_tsupport _ h₁, hx⟩ ⟨x, subset_tsupport _ h₂, hx⟩

end Packets

end EdgeComparisonListApplications

end DifferentialGeometry.Geometry.Collapse
