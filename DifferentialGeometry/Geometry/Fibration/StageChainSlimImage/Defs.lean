module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithCircleAndZeroModel
public import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Fibration.StageChain
public import DifferentialGeometry.Geometry.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Metric.BlockMap

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold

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
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

@[expose] def slimSlabCover (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) : Set X :=
  ⋃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
    {p | p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 35 / 10 * 10 ^ 5 * Δ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

@[expose] def slimSlabImage (C : StageChain P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)) ''
    slimSlabCover P

end StageChain

end DifferentialGeometry.Geometry.Collapse
