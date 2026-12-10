module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BufferedEdgeCutoff
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCircleCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall.Defs
public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageOneCutoff
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Geometry.TensorField.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Calculus.Cutoff
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section Blocks

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

@[expose] def gafEdgeVector (j : L.edge.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inr (.inl j)))

@[expose] def gafEdgeMarker (j : L.edge.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inr (.inl j)))

@[expose] def gafSlimVector (j : L.slim.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inl j))

@[expose] def gafSlimMarker (j : L.slim.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inl j))

@[expose] def gafScaleMarker : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpScaleTag L Z)

@[expose] def gafHeightVector : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpEdgeTag L Z)

@[expose] def gafHeightMarker : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpEdgeTag L Z)

@[expose] def gafStageTwoCutoff : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ :=
  cfsBufferedEdgeCutoff edgeTransition Δ (fun j : L.edge.finite_centres.toFinset => ρ j.1)
    (gafEdgeVector L Z) (gafEdgeMarker L Z) (gafScaleMarker L Z) (gafHeightVector L Z)
    (gafHeightMarker L Z)

@[expose] def gafStageThreeCutoff : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ :=
  cfsUniformAxisCutoff edgeTransition (10 ^ 5 * Δ)
    (fun j : L.slim.finite_centres.toFinset => ρ j.1) (gafSlimVector L Z) (gafSlimMarker L Z)

end Blocks

local instance instMetricNST
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNST
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCST
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

end DifferentialGeometry.Geometry.Collapse
