module

public import DifferentialGeometry.Geometry.Collapse.Fibration.BaseImages
public import DifferentialGeometry.Topology.Manifold.LinearChartSubmanifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

structure SmoothStageChartSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (circleChart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (edgeChart : P.edge.finite_centres.toFinset → ℝ →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (slimChart : P.slim.finite_centres.toFinset → ℝ →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  circle_smooth : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 0 ∘ circleChart j) (ball 0 (11 / 2 * 1))
  circle_param : ∀ j, ∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
    C.laterTransport 0 (circleChart j b) ∈ C.finalBase 0 ∩ markedCondition
      (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j)
      (ρ j.1) 1 ∧
    ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.laterTransport 0 (circleChart j b)) = b
  circle_coord : ∀ j, ∀ y ∈ C.finalBase 0 ∩ markedCondition
      (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j)
      (ρ j.1) 1,
    ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
      C.laterTransport 0 (circleChart j (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y)) = y
  circle_cover : C.finalBase 0 ⊆ ⋃ j, markedCondition
    (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1
  edge_smooth : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 1 ∘ edgeChart j) (ball 0 (11 / 2 * Δ))
  edge_param : ∀ j, ∀ b ∈ ball (0 : ℝ) (11 / 2 * Δ),
    C.laterTransport 1 (edgeChart j b) ∈ C.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (C.laterTransport 1 (edgeChart j b)) = b
  edge_coord : ∀ j, ∀ y ∈ C.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ,
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) y ∈
      ball (0 : ℝ) (11 / 2 * Δ) ∧
    C.laterTransport 1 (edgeChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) y)) = y
  edge_cover : C.finalBase 1 ⊆ ⋃ j, markedCondition
    (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ
  slim_smooth : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 2 ∘ slimChart j) (ball 0 (11 / 2 * (10 ^ 5 * Δ)))
  slim_param : ∀ j, ∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
    C.laterTransport 2 (slimChart j b) ∈ C.finalBase 2 ∩ markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (C.laterTransport 2 (slimChart j b)) = b
  slim_coord : ∀ j, ∀ y ∈ C.finalBase 2 ∩ markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y ∈
      ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
    C.laterTransport 2 (slimChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) y)) = y
  slim_cover : C.finalBase 2 ⊆ ⋃ j, markedCondition
    (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)
  circle_patch : ∀ j, ∀ w ∈ C.circlePatch j,
    ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
      circleChart j (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w) = w
  edge_patch : ∀ j, ∀ w ∈ C.edgePatch j,
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w ∈
      ball (0 : ℝ) (11 / 2 * Δ) ∧
    edgeChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) w) = w
  slim_patch : ∀ j, ∀ w ∈ C.slimPatch j,
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w ∈
      ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
    slimChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) w) = w

structure SmoothStageLaterSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  later_injOn : ∀ st, InjOn (C.laterTransport st) (C.markedBase st)
  later_smooth : ∀ st, ∀ w ∈ C.markedBase st, ContDiffAt ℝ ∞ (C.laterTransport st) w
  later_last : C.laterTransport 2 = id
  projection_eq_laterTransport_stageMap : ∀ st p, (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
    C.laterTransport st (C.stageMap st p)

structure SmoothStageProjectionSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  domain_open : ∀ st, IsOpen (gafStageDomain5 P.toLocalChartAtlas st)
  contMDiff_stageProjection : ∀ st, ContMDiff 𝓘(ℝ, E3)
    𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
    (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p))
  mapsTo_base : ∀ st, MapsTo (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
    (C.E p)) (gafStageDomain5 P.toLocalChartAtlas st) (C.finalBase st)
  circle_submersion : ∀ j {p : X}, p ∈ ball j.1 (200 * ρ j.1) →
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5 →
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) p)
  edge_submersion : ∀ j {p : X}, p ∈ ball j.1 (100 * Δ * ρ j.1) →
    |P.edge.coord j.1 p| < 5 * Δ → cgpHeight P.toLocalChartFamily p < 5 * Δ →
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E p) ∈
        C.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) p)
  slim_submersion : ∀ j {p : X}, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 5 * (10 ^ 5 * Δ) →
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        C.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) p)

structure SmoothStageFibreSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  fibre_whole : ∀ st {w₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)},
    w₀ ∈ C.markedBase st →
    {p | C.stageMap st p ∈ C.markedBase st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      C.stageMap st ⁻¹' {w₀}
  fibre_rf : ∀ st {w₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)},
    w₀ ∈ C.markedBase st →
    {p | p ∈ C.carrier st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      {p | p ∈ C.carrier st ∧ C.stageMap st p = w₀}
  circle_empty : P.toLocalChartFamily.circle.centres = ∅ →
    C.finalBase 0 = ∅ ∧ C.markedBase 0 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 0 = ∅
  edge_empty : P.edge.centres = ∅ →
    C.finalBase 1 = ∅ ∧ C.markedBase 1 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 1 = ∅
  slim_empty : P.slim.centres = ∅ →
    C.finalBase 2 = ∅ ∧ C.markedBase 2 = ∅ ∧
      gafStageDomain5 P.toLocalChartAtlas 2 = ∅

structure SmoothStageBasis
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Type where
  circleChart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  edgeChart : P.edge.finite_centres.toFinset → ℝ →
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  slimChart : P.slim.finite_centres.toFinset → ℝ →
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  charts : SmoothStageChartSpec C circleChart edgeChart slimChart
  later : SmoothStageLaterSpec C
  proj : SmoothStageProjectionSpec C
  fibres : SmoothStageFibreSpec C

namespace SmoothStageBasis

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}

@[reducible]
def circleChartedSpace (A : SmoothStageBasis C) : ChartedSpace ℝ² (C.finalBase 0) :=
  have circleChartedSpace_of_chartData_R74 :
      ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (ι : Type)
        (u : ι → H →L[ℝ] ℝ²) (v : ι → H →L[ℝ] ℝ) (w : ι → ℝ) (chart : ι → ℝ² → H)
        (Θ : H → H) (W : Set H) (ℓ r : ℝ)
        (hφs : ∀ j, ContDiffOn ℝ ∞ (Θ ∘ chart j) (ball 0 r))
        (hφ : ∀ j, ∀ b ∈ ball (0 : ℝ²) r,
          Θ (chart j b) ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ ∧
            ((w j)⁻¹ • u j) (Θ (chart j b)) = b)
        (hκ : ∀ j, ∀ y ∈ W ∩ markedCondition (u j) (v j) (w j) ℓ,
          ((w j)⁻¹ • u j) y ∈ ball (0 : ℝ²) r ∧
            Θ (chart j (((w j)⁻¹ • u j) y)) = y)
        (hcov : W ⊆ ⋃ j, markedCondition (u j) (v j) (w j) ℓ),
        ChartedSpace ℝ² W := by
    intro H _ _ ι u v w chart Θ W ℓ r hφs hφ hκ hcov
    exact continuousLinearChartedSpace W (fun j => (w j)⁻¹ • u j) (fun j => Θ ∘ chart j)
      (fun j => markedCondition (u j) (v j) (w j) ℓ) r
      (fun _ => isOpen_markedCondition _ _ _ _) hφs hφ hκ hcov
  circleChartedSpace_of_chartData_R74
    (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (↥(P.toLocalChartAtlas.circle.finite_centres.toFinset))
    (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
    (fun (j : P.toLocalChartAtlas.circle.finite_centres.toFinset) => ρ j.1)
    A.circleChart (C.laterTransport 0) (C.finalBase 0) 1 (11 / 2 * 1)
    A.charts.circle_smooth A.charts.circle_param A.charts.circle_coord A.charts.circle_cover

@[reducible]
def edgeChartedSpace (A : SmoothStageBasis C) : ChartedSpace ℝ (C.finalBase 1) :=
  continuousLinearChartedSpace (C.finalBase 1)
    (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (fun j => C.laterTransport 1 ∘ A.edgeChart j)
    (fun j => markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ) (11 / 2 * Δ)
    (fun _ => isOpen_markedCondition _ _ _ _) A.charts.edge_smooth A.charts.edge_param
    A.charts.edge_coord A.charts.edge_cover

@[reducible]
def slimChartedSpace (A : SmoothStageBasis C) : ChartedSpace ℝ (C.finalBase 2) :=
  continuousLinearChartedSpace (C.finalBase 2)
    (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (fun j => C.laterTransport 2 ∘ A.slimChart j)
    (fun j => markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)) (11 / 2 * (10 ^ 5 * Δ))
    (fun _ => isOpen_markedCondition _ _ _ _) A.charts.slim_smooth A.charts.slim_param
    A.charts.slim_coord A.charts.slim_cover

end SmoothStageBasis

end DifferentialGeometry.Geometry.Collapse
