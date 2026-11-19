module

public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypes
public import DifferentialGeometry.Geometry.Comparison.Soul.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure BoundaryLocalChartFamilyWithZeroSublevelTypes (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [hXc : CompleteSpace X] [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
    extends LocalChartFamilyWithRankBoundOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ where
  zero_sublevel_types : ∀ c (hc : c ∈ zero.centres), ∀ a ∈ Icc (1 / 5 : ℝ) 2,
    CompactModelSublevel oM (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    PointSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    CircleSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    ProjectiveSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    KleinSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a}
  weak_edge_density : ∀ p ∈ U₁, p ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1 →
    ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
    ∀ q : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s' →
      dist q p < 10 * Δ * ρ p →
      ∃ a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
        dist q a < ρ a

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN LocalChartFamilyWithZeroModelsOn.instChartedN
  LocalChartFamilyWithZeroModelsOn.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.isClosed_zero_sublevel
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {c : X} (hc : c ∈ P.zero.centres) (a : ℝ) :
    IsClosed {x | (P.zero.zero c hc).radial x ≤ a} := by
  obtain ⟨hlip, -⟩ := (P.zero.zero c hc).radial_spec
  exact isClosed_le (@LipschitzWith.continuous X ℝ (mX.rescale ((P.zero.zero c hc).radius)⁻¹
    (inv_pos.mpr (P.zero.zero c hc).radius_pos)).toPseudoEMetricSpace _ _ _ hlip) continuous_const

private theorem boundaryPacketsBFRZ_carrier_of_sublevel_types
    {M Nc : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold 𝓘(ℝ, E3) ∞ M] [TopologicalSpace Nc] [ChartedSpace E3 Nc]
    (o : ManifoldOrientation 𝓘(ℝ, E3) M 3) {A : Set M} (hA : IsClosed A)
    (h : CompactModelSublevel o Nc A ∨ PointSoulCoreSublevel Nc A ∨
      CircleSoulCoreSublevel Nc A ∨ ProjectiveSoulCoreSublevel Nc A ∨
      KleinSoulCoreSublevel Nc A) :
    A = univ ∨ ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞,
      A ⊆ Ψ.source ∧ IsClosed (Ψ '' A) ∧ Ψ '' frontier A = frontier (Ψ '' A) := by
  have hcarrier (Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞)
      (hΨs : A ⊆ Ψ.source) (hcl : IsClosed (Ψ '' A)) :
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞,
        A ⊆ Ψ.source ∧ IsClosed (Ψ '' A) ∧ Ψ '' frontier A = frontier (Ψ '' A) :=
    ⟨Ψ, hΨs, hcl,
      Operator.partialDiffeomorph_image_frontier_of_subset_source Ψ hA hΨs hcl⟩
  rcases h with ⟨hu, -⟩ |
      ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hΨs, hΨi, -⟩ |
      ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hΨs, hΨi, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ,
        hΨs, hΨi, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ,
        hΨs, hΨi, -⟩
  · exact Or.inl hu
  all_goals
    exact Or.inr (hcarrier Ψ hΨs ((congrArg IsClosed hΨi).mpr
      (isClosed_le (DifferentialGeometry.Topology.VectorBundle.continuous_discCoreRadius D)
        continuous_const)))

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.zero_sublevel_carrier
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ}
    (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    {x | (P.zero.zero c hc).radial x ≤ a} = univ ∨
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) X (P.N (P.zero.zero c hc).model) ∞,
      {x | (P.zero.zero c hc).radial x ≤ a} ⊆ Ψ.source ∧
      IsClosed (Ψ '' {x | (P.zero.zero c hc).radial x ≤ a}) ∧
      Ψ '' frontier {x | (P.zero.zero c hc).radial x ≤ a} =
        frontier (Ψ '' {x | (P.zero.zero c hc).radial x ≤ a}) := by
  exact boundaryPacketsBFRZ_carrier_of_sublevel_types oM
    (P.isClosed_zero_sublevel hc a) (P.zero_sublevel_types c hc a ha)

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.weak_edge_centre
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {p : X} (hpU : p ∈ U₁)
    (hp : p ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))))
    {q : X} (hq : @isEdgePoint.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s')
    (hqp : dist q p < 10 * Δ * ρ p)
    (helig : ∀ a : X, dist q a < ρ a → a ∈ Ue₁) :
    ∃ a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
      dist q a < ρ a ∧ a ∈ Ue₁ ∧ ∃ j ∈ P.edgeB.centres, dist a j < Δ * ρ j := by
  obtain ⟨a, ha, hqa⟩ := P.weak_edge_density p hpU hp hns q hq hqp
  have haU := helig a hqa
  obtain ⟨j, hj, haj⟩ := P.edgeB.covers_strong a haU ha
  exact ⟨a, ha, hqa, haU, j, hj, haj⟩

end DifferentialGeometry.Geometry.Collapse
