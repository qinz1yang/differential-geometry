module

public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCircleCore
public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainPatches
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageCutoffs
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Metric.BlockMap

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

@[expose] def Ψ₃₂ (C : StageChain P Kj Ξ Γ S eg c cw) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y))
    (gafStageThreeCutoff P.toLocalChartFamily P.zero ∘
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection)

@[expose] def laterTransport (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  ![C.Ψ₃ ∘ C.Ψ₂, C.Ψ₃₂, id] st

@[expose] def markedBase (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  ![⋃ j, C.circlePatch j, ⋃ j, C.edgePatch j, ⋃ j, C.slimPatch j] st

@[expose] def finalBase (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.laterTransport st '' C.markedBase st

end StageChain

end DifferentialGeometry.Geometry.Collapse
