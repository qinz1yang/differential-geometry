module

public import DifferentialGeometry.Geometry.Collapse.Fibration.BaseImages

@[expose] public section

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

structure CircleBasesSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (chart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  patch : ∀ j, BijOn ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
      (C.circlePatch j) (ball 0 (11 / 2 * 1)) ∧
    ContDiffOn ℝ ∞ (chart j) (ball 0 (11 / 2 * 1)) ∧
    InvOn (chart j) ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
      (C.circlePatch j) (ball 0 (11 / 2 * 1)) ∧
    MapsTo (chart j) (ball 0 (11 / 2 * 1)) (C.circlePatch j)
  exhaust : ∀ j, ∀ w ∈ C.circlePatch j, ∃ p, (p ∈ ball j.1 (200 * ρ j.1) ∧
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) ∧ C.stageMap 0 p = w
  proper : ∀ j, ∀ K ⊆ ball (0 : ℝ²) (11 / 2 * 1), IsCompact K →
    IsCompact (C.circlePatch j ∩ ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) ⁻¹' K)
  base_chart : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 0 ∘ chart j) (ball 0 (11 / 2 * 1)) ∧
    (∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
      C.laterTransport 0 (chart j b) ∈ C.finalBase 0 ∩ markedCondition
        (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j)
        (ρ j.1) 1 ∧
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.laterTransport 0 (chart j b)) = b) ∧
    ∀ y ∈ C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
        (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1,
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
      C.laterTransport 0 (chart j (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y)) = y
  cover : C.finalBase 0 ⊆ ⋃ j, markedCondition
    (gafCircleVector P.toLocalChartAtlas j) (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1
  stage_submersion : ∀ j {p : X}, p ∈ ball j.1 (200 * ρ j.1) →
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6 →
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.stageMap 0 q)) p)
  submersion : ∀ j {p : X}, p ∈ ball j.1 (200 * ρ j.1) →
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5 →
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) p)

structure CircleBases
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Type where
  chart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  spec : CircleBasesSpec C chart

structure EdgeBasesSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (chart : P.edge.finite_centres.toFinset → ℝ →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  patch : ∀ j, BijOn ((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.edgePatch j) (ball 0 (11 / 2 * Δ)) ∧
    ContDiffOn ℝ ∞ (chart j) (ball 0 (11 / 2 * Δ)) ∧
    InvOn (chart j) ((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.edgePatch j) (ball 0 (11 / 2 * Δ)) ∧
    MapsTo (chart j) (ball 0 (11 / 2 * Δ)) (C.edgePatch j)
  exhaust : ∀ j, ∀ w ∈ C.edgePatch j, ∃ p, (p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
    |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) ∧
    C.stageMap 1 p = w
  proper : ∀ j, ∀ K ⊆ ball (0 : ℝ) (11 / 2 * Δ), IsCompact K →
    IsCompact (C.edgePatch j ∩ ((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) ⁻¹' K)
  base_chart : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 1 ∘ chart j) (ball 0 (11 / 2 * Δ)) ∧
    (∀ b ∈ ball (0 : ℝ) (11 / 2 * Δ),
      C.laterTransport 1 (chart j b) ∈ C.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.laterTransport 1 (chart j b)) = b) ∧
    ∀ y ∈ C.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ,
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) y ∈
        ball (0 : ℝ) (11 / 2 * Δ) ∧
      C.laterTransport 1 (chart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
        (gafEdgeVector P.toLocalChartFamily P.zero j)) y)) = y
  cover : C.finalBase 1 ⊆ ⋃ j, markedCondition
    (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ
  stage_submersion : ∀ j {p : X}, p ∈ ball j.1 (100 * Δ * ρ j.1) →
    |P.edge.coord j.1 p| < 6 * Δ → cgpHeight P.toLocalChartFamily p < 6 * Δ →
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.stageMap 1 q)) p)
  submersion : ∀ j {p : X}, p ∈ ball j.1 (100 * Δ * ρ j.1) →
    |P.edge.coord j.1 p| < 5 * Δ → cgpHeight P.toLocalChartFamily p < 5 * Δ →
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E p) ∈
        C.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) p)

structure EdgeBases
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Type where
  chart : P.edge.finite_centres.toFinset → ℝ →
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  spec : EdgeBasesSpec C chart

structure SlimBasesSpec
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (chart : P.slim.finite_centres.toFinset → ℝ →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  patch : ∀ j, BijOn ((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) (C.slimPatch j)
      (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    ContDiffOn ℝ ∞ (chart j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    InvOn (chart j) ((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) (C.slimPatch j)
      (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    MapsTo (chart j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (C.slimPatch j)
  exhaust : ∀ j, ∀ w ∈ C.slimPatch j, ∃ p, (p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) ∧
    C.stageMap 2 p = w
  proper : ∀ j, ∀ K ⊆ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), IsCompact K →
    IsCompact (C.slimPatch j ∩ ((ρ j.1)⁻¹ • axisCoordCLM.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) ⁻¹' K)
  base_chart : ∀ j, ContDiffOn ℝ ∞ (C.laterTransport 2 ∘ chart j)
      (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    (∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
      C.laterTransport 2 (chart j b) ∈ C.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.laterTransport 2 (chart j b)) = b) ∧
    ∀ y ∈ C.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y ∈
        ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      C.laterTransport 2 (chart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
        (gafSlimVector P.toLocalChartFamily P.zero j)) y)) = y
  cover : C.finalBase 2 ⊆ ⋃ j, markedCondition
    (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)
  stage_submersion : ∀ j {p : X}, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ) →
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap 2 q)) p)
  submersion : ∀ j {p : X}, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 5 * (10 ^ 5 * Δ) →
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        C.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) p)

structure SlimBases
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Type where
  chart : P.slim.finite_centres.toFinset → ℝ →
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  spec : SlimBasesSpec C chart

structure LaterStageBases
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  native_scope : ∀ st, C.markedBase st ⊆ (C.slot st).zeroSet
  projection_eq_laterTransport : ∀ st p, (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
    C.laterTransport st (C.stageMap st p)
  later_last : C.laterTransport 2 = id
  later_injOn : ∀ st, InjOn (C.laterTransport st) (C.markedBase st)
  later_contDiffAt : ∀ st, ∀ w ∈ C.markedBase st, ContDiffAt ℝ ∞ (C.laterTransport st) w
  contMDiff_projection : ∀ st, ContMDiff 𝓘(ℝ, E3)
    𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
    (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p))
  mapsTo_base : ∀ st, MapsTo (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
    (C.E p)) (gafStageDomain5 P.toLocalChartAtlas st) (C.finalBase st)
  rf : ∀ st {w₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)},
    w₀ ∈ C.markedBase st →
    {p | p ∈ C.carrier st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      {p | p ∈ C.carrier st ∧ C.stageMap st p = w₀}

structure StageBases {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Type where
  circle : CircleBases C
  edge : EdgeBases C
  slim : SlimBases C
  later : LaterStageBases C

end DifferentialGeometry.Geometry.Collapse
