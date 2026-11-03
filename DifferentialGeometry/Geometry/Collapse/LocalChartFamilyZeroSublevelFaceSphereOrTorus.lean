module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.Injectivity
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelRegularity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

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

theorem LocalChartFamilyWithZeroSublevelTypes.zero_face_standard_param
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    ({x | (P.zero.zero c hc).radial x ≤ a} = univ ∧ {x | (P.zero.zero c hc).radial x = a} = ∅) ∨
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) I3 ∞ e ∧
      range e = {x | (P.zero.zero c hc).radial x = a}) ∨
    (∃ e : Topology.Torus → X, IsSmoothEmbedding torusModel I3 ∞ e ∧
      range e = {x | (P.zero.zero c hc).radial x = a}) := by
  have hfr := (P.zero_sublevel_regular hc ha).1
  rcases zero_sublevel_frontier_standard_param (P.isClosed_zero_sublevel hc a)
      (P.zero_sublevel_types c hc a ha) with ⟨hu, he⟩ | ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · exact Or.inl ⟨hu, hfr ▸ he⟩
  · exact Or.inr (Or.inl ⟨e, he, hr.trans hfr⟩)
  · exact Or.inr (Or.inr ⟨e, he, hr.trans hfr⟩)

end DifferentialGeometry.Geometry.Collapse
