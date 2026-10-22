import DifferentialGeometry.Geometry.Fibration.ActualStageChainFinalSubmersion
import DifferentialGeometry.Geometry.Fibration.ActualStageChainE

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

structure Gaf02CircleBasesSpec_BAS
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (chart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
      BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  patch : ∀ j, BijOn ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j)
      (C.circlePatch_BAS j) (ball 0 (11 / 2 * 1)) ∧
    ContDiffOn ℝ ∞ (chart j) (ball 0 (11 / 2 * 1)) ∧
    InvOn (chart j) ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j)
      (C.circlePatch_BAS j) (ball 0 (11 / 2 * 1)) ∧
    MapsTo (chart j) (ball 0 (11 / 2 * 1)) (C.circlePatch_BAS j)
  exhaust : ∀ j, ∀ w ∈ C.circlePatch_BAS j, ∃ p, (p ∈ ball j.1 (200 * ρ j.1) ∧
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) ∧ C.stageMap_BAS 0 p = w
  proper : ∀ j, ∀ K ⊆ ball (0 : ℝ²) (11 / 2 * 1), IsCompact K →
    IsCompact (C.circlePatch_BAS j ∩ ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) ⁻¹' K)
  base_chart : ∀ j, ContDiffOn ℝ ∞ (C.Θ_BAS 0 ∘ chart j) (ball 0 (11 / 2 * 1)) ∧
    (∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
      C.Θ_BAS 0 (chart j b) ∈ C.finalBase_BAS 0 ∩ markedCondition_BPRE
        (gafCircleVector P.toLocalChartPackets j) (gafCircleMarker P.toLocalChartPackets j)
        (ρ j.1) 1 ∧
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) (C.Θ_BAS 0 (chart j b)) = b) ∧
    ∀ y ∈ C.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets j)
        (gafCircleMarker P.toLocalChartPackets j) (ρ j.1) 1,
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
      C.Θ_BAS 0 (chart j (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) y)) = y
  cover : C.finalBase_BAS 0 ⊆ ⋃ j, markedCondition_BPRE
    (gafCircleVector P.toLocalChartPackets j) (gafCircleMarker P.toLocalChartPackets j) (ρ j.1) 1
  stage_submersion : ∀ j {p : X}, p ∈ ball j.1 (200 * ρ j.1) →
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6 →
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) (C.stageMap_BAS 0 q)) p)
  submersion : ∀ j {p : X}, p ∈ ball j.1 (200 * ρ j.1) →
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5 →
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        C.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets j)
          (gafCircleMarker P.toLocalChartPackets j) (ρ j.1) 1 ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) p)

structure Gaf02CircleBases_BAS
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) : Type where
  chart : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →
    BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
  spec : Gaf02CircleBasesSpec_BAS C chart

structure Gaf02EdgeBasesSpec_BAS
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (chart : P.edge.finite_centres.toFinset → ℝ →
      BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  patch : ∀ j, BijOn ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.edgePatch_BAS j) (ball 0 (11 / 2 * Δ)) ∧
    ContDiffOn ℝ ∞ (chart j) (ball 0 (11 / 2 * Δ)) ∧
    InvOn (chart j) ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.edgePatch_BAS j) (ball 0 (11 / 2 * Δ)) ∧
    MapsTo (chart j) (ball 0 (11 / 2 * Δ)) (C.edgePatch_BAS j)
  exhaust : ∀ j, ∀ w ∈ C.edgePatch_BAS j, ∃ p, (p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
    |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) ∧
    C.stageMap_BAS 1 p = w
  proper : ∀ j, ∀ K ⊆ ball (0 : ℝ) (11 / 2 * Δ), IsCompact K →
    IsCompact (C.edgePatch_BAS j ∩ ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
      (gafEdgeVector P.toLocalChartFamily P.zero j)) ⁻¹' K)
  base_chart : ∀ j, ContDiffOn ℝ ∞ (C.Θ_BAS 1 ∘ chart j) (ball 0 (11 / 2 * Δ)) ∧
    (∀ b ∈ ball (0 : ℝ) (11 / 2 * Δ),
      C.Θ_BAS 1 (chart j b) ∈ C.finalBase_BAS 1 ∩ markedCondition_BPRE
        (axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.Θ_BAS 1 (chart j b)) = b) ∧
    ∀ y ∈ C.finalBase_BAS 1 ∩ markedCondition_BPRE
        (axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ,
      ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) y ∈
        ball (0 : ℝ) (11 / 2 * Δ) ∧
      C.Θ_BAS 1 (chart j (((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
        (gafEdgeVector P.toLocalChartFamily P.zero j)) y)) = y
  cover : C.finalBase_BAS 1 ⊆ ⋃ j, markedCondition_BPRE
    (axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ
  stage_submersion : ∀ j {p : X}, p ∈ ball j.1 (100 * Δ * ρ j.1) →
    |P.edge.coord j.1 p| < 6 * Δ → cgpHeight P.toLocalChartFamily p < 6 * Δ →
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.stageMap_BAS 1 q)) p)
  submersion : ∀ j {p : X}, p ∈ ball j.1 (100 * Δ * ρ j.1) →
    |P.edge.coord j.1 p| < 5 * Δ → cgpHeight P.toLocalChartFamily p < 5 * Δ →
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E p) ∈
        C.finalBase_BAS 1 ∩ markedCondition_BPRE
          (axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) p)

structure Gaf02EdgeBases_BAS
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) : Type where
  chart : P.edge.finite_centres.toFinset → ℝ →
    BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
  spec : Gaf02EdgeBasesSpec_BAS C chart

structure Gaf02SlimBasesSpec_BAS
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (chart : P.slim.finite_centres.toFinset → ℝ →
      BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) : Prop where
  patch : ∀ j, BijOn ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) (C.slimPatch_BAS j)
      (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    ContDiffOn ℝ ∞ (chart j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    InvOn (chart j) ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) (C.slimPatch_BAS j)
      (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    MapsTo (chart j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (C.slimPatch_BAS j)
  exhaust : ∀ j, ∀ w ∈ C.slimPatch_BAS j, ∃ p, (p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) ∧
    C.stageMap_BAS 2 p = w
  proper : ∀ j, ∀ K ⊆ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), IsCompact K →
    IsCompact (C.slimPatch_BAS j ∩ ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
      (gafSlimVector P.toLocalChartFamily P.zero j)) ⁻¹' K)
  base_chart : ∀ j, ContDiffOn ℝ ∞ (C.Θ_BAS 2 ∘ chart j)
      (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    (∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
      C.Θ_BAS 2 (chart j b) ∈ C.finalBase_BAS 2 ∩ markedCondition_BPRE
        (axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.Θ_BAS 2 (chart j b)) = b) ∧
    ∀ y ∈ C.finalBase_BAS 2 ∩ markedCondition_BPRE
        (axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
      ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y ∈
        ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      C.Θ_BAS 2 (chart j (((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp
        (gafSlimVector P.toLocalChartFamily P.zero j)) y)) = y
  cover : C.finalBase_BAS 2 ⊆ ⋃ j, markedCondition_BPRE
    (axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)
  stage_submersion : ∀ j {p : X}, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ) →
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap_BAS 2 q)) p)
  submersion : ∀ j {p : X}, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
    |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 5 * (10 ^ 5 * Δ) →
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        C.finalBase_BAS 2 ∩ markedCondition_BPRE
          (axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) p)

structure Gaf02SlimBases_BAS
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) : Type where
  chart : P.slim.finite_centres.toFinset → ℝ →
    BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
  spec : Gaf02SlimBasesSpec_BAS C chart

structure Gaf02LaterBases_BAS
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) : Prop where
  native_scope : ∀ st, C.markedBase_BAS st ⊆ (C.slot st).zeroSet
  final_factor : ∀ st p, (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
    C.Θ_BAS st (C.stageMap_BAS st p)
  later_last : C.Θ_BAS 2 = id
  later_injOn : ∀ st, InjOn (C.Θ_BAS st) (C.markedBase_BAS st)
  later_contDiffAt : ∀ st, ∀ w ∈ C.markedBase_BAS st, ContDiffAt ℝ ∞ (C.Θ_BAS st) w
  final_smooth : ∀ st, ContMDiff 𝓘(ℝ, E3)
    𝓘(ℝ, BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) ∞
    (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p))
  mapsTo_final : ∀ st, MapsTo (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
    (C.E p)) (gafStageDomain5_BAS P.toLocalChartPackets st) (C.finalBase_BAS st)
  rf : ∀ st {w₀ : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)},
    w₀ ∈ C.markedBase_BAS st →
    {p | p ∈ C.carrier_BAS st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.Θ_BAS st w₀} =
      {p | p ∈ C.carrier_BAS st ∧ C.stageMap_BAS st p = w₀}

structure Gaf02Bases {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) (R : Gaf02RoughData C) : Type where
  circle : Gaf02CircleBases_BAS C
  edge : Gaf02EdgeBases_BAS C
  slim : Gaf02SlimBases_BAS C
  later : Gaf02LaterBases_BAS C

namespace Gaf02Chain

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem markedBase_subset_zeroSet_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (st : Fin 3) : C.markedBase_BAS st ⊆ (C.slot st).zeroSet := by
  fin_cases st
  · exact iUnion_subset fun _ _ hw => hw.1
  · exact iUnion_subset fun _ _ hw => hw.1
  · exact iUnion_subset fun _ _ hw => hw.1

theorem final_contMDiff_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (st : Fin 3) : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)) ∞
      (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)) :=
  ((gafStageQ P.toLocalChartFamily P.zero st).starProjection).contMDiff.comp C.stage_smooth.2.2

theorem theta_contDiffAt_markedBase_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) (st : Fin 3) :
    ∀ w ∈ C.markedBase_BAS st, ContDiffAt ℝ ∞ (C.Θ_BAS st) w := by
  fin_cases st
  · intro w hw
    exact (mem_iUnion.mp hw).elim fun j hj => C.theta_contDiffAt_circlePatch_BAS R j w hj
  · intro w hw
    exact (mem_iUnion.mp hw).elim fun j hj => C.theta_contDiffAt_edgePatch_BAS R j w hj
  · intro _ _
    exact contDiffAt_id

theorem circleBasesSpec_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) :
    Gaf02CircleBasesSpec_BAS C (fun j => Classical.choose (C.cgp07_circle_BAS R j).2.2) where
  patch j := by
    have h := C.cgp07_circle_BAS R j
    have hc := Classical.choose_spec h.2.2
    exact ⟨h.1, hc.1, hc.2.1, hc.2.2.1⟩
  exhaust j := (C.cgp07_circle_BAS R j).2.1
  proper j := (C.cgp07_circle_BAS R j).2.2.elim fun _ h => h.2.2.2
  base_chart j := by
    have h := C.cgp07_circle_BAS R j
    have hc := Classical.choose_spec h.2.2
    exact embedded_piece_of_chart_BAS (C.slot 0).zeroSet _ _ (ρ j.1) 1
      (C.Θ_BAS 0) _ (C.finalBase_BAS 0) hc.1 h.1 hc.2.1 hc.2.2.1
      (C.theta_contDiffAt_circlePatch_BAS R j) (fun w _ => (C.theta_retains_circle_BAS j w).1)
      (C.finalBase_inter_circle_BAS j)
  cover := C.finalBase_circle_cover_BAS
  stage_submersion j _ hp hη := C.stage_submersion_circle_BAS R j hp hη
  submersion j _ hp hη := C.final_submersion_circle_BAS R j hp hη

def circleBases_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) : Gaf02CircleBases_BAS C :=
  ⟨fun j => Classical.choose (C.cgp07_circle_BAS R j).2.2, C.circleBasesSpec_BAS R⟩

theorem edgeBasesSpec_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) :
    Gaf02EdgeBasesSpec_BAS C (fun j => Classical.choose (C.cgp07_edge_BAS R j).2.2) where
  patch j := by
    have h := C.cgp07_edge_BAS R j
    have hc := Classical.choose_spec h.2.2
    exact ⟨h.1, hc.1, hc.2.1, hc.2.2.1⟩
  exhaust j := (C.cgp07_edge_BAS R j).2.1
  proper j := (C.cgp07_edge_BAS R j).2.2.elim fun _ h => h.2.2.2
  base_chart j := by
    have h := C.cgp07_edge_BAS R j
    have hc := Classical.choose_spec h.2.2
    exact embedded_piece_of_chart_BAS (C.slot 1).zeroSet _ _ (ρ j.1) Δ
      (C.Θ_BAS 1) _ (C.finalBase_BAS 1) hc.1 h.1 hc.2.1 hc.2.2.1
      (C.theta_contDiffAt_edgePatch_BAS R j) (fun w _ => (C.theta_retains_edgeAxis_BAS j w).1)
      (C.finalBase_inter_edge_BAS j)
  cover := C.finalBase_edge_cover_BAS
  stage_submersion j _ hp hη ht := C.stage_submersion_edge_BAS R j hp hη ht
  submersion j _ hp hη ht := C.final_submersion_edge_BAS R j hp hη ht

def edgeBases_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) : Gaf02EdgeBases_BAS C :=
  ⟨fun j => Classical.choose (C.cgp07_edge_BAS R j).2.2, C.edgeBasesSpec_BAS R⟩

theorem slimBasesSpec_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) :
    Gaf02SlimBasesSpec_BAS C (fun j => Classical.choose (C.cgp07_slim_BAS R j).2.2) where
  patch j := by
    have h := C.cgp07_slim_BAS R j
    have hc := Classical.choose_spec h.2.2
    exact ⟨h.1, hc.1, hc.2.1, hc.2.2.1⟩
  exhaust j := (C.cgp07_slim_BAS R j).2.1
  proper j := (C.cgp07_slim_BAS R j).2.2.elim fun _ h => h.2.2.2
  base_chart j := by
    have h := C.cgp07_slim_BAS R j
    have hc := Classical.choose_spec h.2.2
    exact embedded_piece_of_chart_BAS (C.slot 2).zeroSet _ _ (ρ j.1) (10 ^ 5 * Δ)
      (C.Θ_BAS 2) _ (C.finalBase_BAS 2) hc.1 h.1 hc.2.1 hc.2.2.1
      (fun _ _ => contDiffAt_id) (fun _ _ => rfl)
      (C.finalBase_inter_slim_BAS j)
  cover := C.finalBase_slim_cover_BAS
  stage_submersion j _ hp hη := C.stage_submersion_slim_BAS R j hp hη
  submersion j _ hp hη := C.final_submersion_slim_BAS R j hp hη

def slimBases_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) : Gaf02SlimBases_BAS C :=
  ⟨fun j => Classical.choose (C.cgp07_slim_BAS R j).2.2, C.slimBasesSpec_BAS R⟩

theorem laterBases_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) : Gaf02LaterBases_BAS C where
  native_scope := C.markedBase_subset_zeroSet_BAS
  final_factor := C.final_factor_BAS
  later_last := C.theta_two_eq_id_BAS
  later_injOn := C.theta_injOn_BAS R
  later_contDiffAt := C.theta_contDiffAt_markedBase_BAS R
  final_smooth := C.final_contMDiff_BAS
  mapsTo_final st _ hp := C.final_mem_finalBase_BAS R st hp
  rf st _ hw₀ := C.rf_BAS R st hw₀

def gaf02Bases_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) : Gaf02Bases C R where
  circle := C.circleBases_BAS R
  edge := C.edgeBases_BAS R
  slim := C.slimBases_BAS R
  later := C.laterBases_BAS R

end Gaf02Chain

namespace Gaf02ChainE

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def bases_BAS (Ĉ : Gaf02ChainE P Kj Ξ Γ S eg c cw) : Gaf02Bases Ĉ.toChain Ĉ.rough :=
  Ĉ.toChain.gaf02Bases_BAS Ĉ.rough

end Gaf02ChainE

end DifferentialGeometry.Geometry.Collapse
