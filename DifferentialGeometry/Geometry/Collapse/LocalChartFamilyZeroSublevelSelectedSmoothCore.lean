module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedCoreOfCompactModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedCoreOfSublevel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithZeroSublevelTypes.nonempty_selectedSmoothCore
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SelectedSmoothCore.{0, 0}
      {x | (P.zero.zero c hc).radial x ≤ a}) := by
  rcases P.zero_sublevel_types c hc a ha with h | h | h | h | h
  · exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.nonempty_selectedSmoothCore_of_compactModelSublevel h
  · exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.nonempty_selectedSmoothCore_of_pointSoulCoreSublevel h
  · exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.nonempty_selectedSmoothCore_of_circleSoulCoreSublevel h
  · exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.nonempty_selectedSmoothCore_of_projectiveSoulCoreSublevel h
  · exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.nonempty_selectedSmoothCore_of_kleinSoulCoreSublevel h

end DifferentialGeometry.Geometry.Collapse
