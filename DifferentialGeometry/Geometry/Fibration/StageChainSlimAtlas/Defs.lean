module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithCircleAndZeroModel
public import DifferentialGeometry.Geometry.Fibration.BaseImages
public import DifferentialGeometry.Geometry.Fibration.CircleSlimRatioSets
public import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Fibration.StageChainLater
public import DifferentialGeometry.Geometry.Metric.BlockMap

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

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

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

@[expose] def slimBs (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.toChain.finalBase 2 ∩ slimRatio P.toLocalChartAtlas

@[expose] def slimParam (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (j : P.slim.finite_centres.toFinset) :
    ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  Classical.choose (C.toChain.finalBase_slim_chart C.rough j)

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
