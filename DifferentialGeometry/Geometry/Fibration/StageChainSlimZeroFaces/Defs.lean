module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithCircleAndZeroModel
public import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Fibration.StageChain
public import DifferentialGeometry.Geometry.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimAtlas.Defs
public import DifferentialGeometry.Geometry.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Fibration.ZeroDomainIsotopy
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
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

@[expose] def zspBaseFun
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (k : P.zero.finite_centres.toFinset) :
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ :=
  fun y => ((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 / (y (.inr (.inr (.inr (.inl k))))).snd -
    2 / 5

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

@[expose] def slimMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)

@[expose] def zeroUnion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : Set X :=
  ⋃ k : P.zero.finite_centres.toFinset, zspDomain P.toLocalChartFamily P.zero k C.E

@[expose] def slimFacePoints (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  ⋃ k : P.zero.finite_centres.toFinset, C.slimMap ''
    (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
      C.slimMap ⁻¹' C.slimBs)

@[expose] def slimC3 (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.slimMap '' ((interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' C.slimBs)

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
