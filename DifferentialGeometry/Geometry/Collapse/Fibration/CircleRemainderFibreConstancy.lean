module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeRemainder
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimFibreProperties
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRemainderCircleApplications

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem circle_remainder_partial_row
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    type_of% (C.circle_row hβ hd) ∧
    type_of% (Collapse.remainder_subset_X₁ C hεr hσc hγ hγ1) ∧
    type_of% C.toStageChainWithPlanes.isOpen_edgeCandidate ∧
    type_of% (C.toStageChainWithPlanes.coverage_by_zero_circle_slim_or_interior hσc) ∧
    ∀ p p' (h : C.toChain.E p = C.toChain.E p'), type_of% (C.toChain.fibre_constancy h) :=
  ⟨C.circle_row hβ hd, Collapse.remainder_subset_X₁ C hεr hσc hγ hγ1,
    C.toStageChainWithPlanes.isOpen_edgeCandidate,
    C.toStageChainWithPlanes.coverage_by_zero_circle_slim_or_interior hσc,
    fun _ _ h => C.toChain.fibre_constancy h⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
