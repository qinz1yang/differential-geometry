module

public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
public import DifferentialGeometry.Geometry.Comparison.Soul.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections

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

structure LocalChartFamilyWithZeroSublevelTypes (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
    extends
      LocalChartFamilyWithWeakEdgeDensity X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
        vs ζ Λz
    where
  zero_sublevel_types : ∀ c (hc : c ∈ zero.centres), ∀ a ∈ Icc (1 / 5 : ℝ) 2,
    CompactModelSublevel oM (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    PointSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    CircleSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    ProjectiveSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    KleinSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

private theorem zero_sublevel_carrier_of_types_FAMZ
    {M Nc : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold 𝓘(ℝ, E3) ∞ M] [TopologicalSpace Nc] [ChartedSpace E3 Nc]
    (oM : ManifoldOrientation 𝓘(ℝ, E3) M 3) (A : Set M) (hA : IsClosed A)
    (htypes : CompactModelSublevel oM Nc A ∨ PointSoulCoreSublevel Nc A ∨
      CircleSoulCoreSublevel Nc A ∨ ProjectiveSoulCoreSublevel Nc A ∨
      KleinSoulCoreSublevel Nc A) :
    A = univ ∨ ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞,
      A ⊆ Ψ.source ∧ IsClosed (Ψ '' A) ∧
        Ψ '' frontier A = frontier (Ψ '' A) := by
  have hcarrier (Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞)
      (hΨs : A ⊆ Ψ.source) {r : Nc → ℝ} {t : ℝ}
      (hr : Continuous r) (hΨi : Ψ '' A = {y | r y ≤ t}) :
      A = univ ∨ ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞,
        A ⊆ Ψ.source ∧ IsClosed (Ψ '' A) ∧
          Ψ '' frontier A = frontier (Ψ '' A) := by
    have hcl : IsClosed (Ψ '' A) := hΨi ▸ isClosed_le hr continuous_const
    exact Or.inr ⟨Ψ, hΨs, hcl,
      Operator.partialDiffeomorph_image_frontier_of_subset_source Ψ hA hΨs hcl⟩
  rcases htypes with ⟨hu, -⟩ |
      ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hΨs, hΨi, -⟩ |
      ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hΨs, hΨi, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ,
        hΨs, hΨi, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ,
        hΨs, hΨi, -⟩
  · exact Or.inl hu
  all_goals
    exact hcarrier Ψ hΨs (DifferentialGeometry.Topology.VectorBundle.continuous_discCoreRadius D)
      hΨi

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithZeroSublevelTypes.isClosed_zero_sublevel
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) (a : ℝ) :
    IsClosed {x | (P.zero.zero c hc).radial x ≤ a} := by
  obtain ⟨hlip, -⟩ := (P.zero.zero c hc).radial_spec
  exact isClosed_le (@LipschitzWith.continuous X ℝ (mX.rescale ((P.zero.zero c hc).radius)⁻¹
    (inv_pos.mpr (P.zero.zero c hc).radius_pos)).toPseudoEMetricSpace _ _ _ hlip) continuous_const

theorem LocalChartFamilyWithZeroSublevelTypes.zero_sublevel_carrier
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    {x | (P.zero.zero c hc).radial x ≤ a} = univ ∨
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) X (P.N (P.zero.zero c hc).model) ∞,
      {x | (P.zero.zero c hc).radial x ≤ a} ⊆ Ψ.source ∧
      IsClosed (Ψ '' {x | (P.zero.zero c hc).radial x ≤ a}) ∧
      Ψ '' frontier {x | (P.zero.zero c hc).radial x ≤ a} =
        frontier (Ψ '' {x | (P.zero.zero c hc).radial x ≤ a}) := by
  exact zero_sublevel_carrier_of_types_FAMZ oM _
    (P.isClosed_zero_sublevel hc a) (P.zero_sublevel_types c hc a ha)

end DifferentialGeometry.Geometry.Collapse
