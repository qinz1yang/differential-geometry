module

public import DifferentialGeometry.Geometry.Fibration.StageChainBases
public import DifferentialGeometry.Geometry.Fibration.StageChainERowInhabitant

@[expose] public section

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

section Chain

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem StageChain.stage_submersion_slim_range
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    LinearMap.range (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap 2 q)) p).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (C.stage_submersion_slim R j hp hη)

namespace StageBases

variable {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw} {R : RoughStratumCharts C}

theorem point (B : StageBases C R) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    C.laterTransport st (C.stageMap st p) ∈ C.finalBase st :=
  B.later.projection_eq_laterTransport st p ▸ B.later.mapsTo_base st hp

theorem circle_open_piece (B : StageBases C R)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ²) (11 / 2 * 1) ∩ (C.laterTransport 0 ∘ B.circle.chart j) ⁻¹' O) ∧
      C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 ∩ O =
        (C.laterTransport 0 ∘ B.circle.chart j) '' (ball (0 : ℝ²) (11 / 2 * 1) ∩
          (C.laterTransport 0 ∘ B.circle.chart j) ⁻¹' O) :=
  by
    obtain ⟨hsm, hmem, hout⟩ := B.circle.spec.base_chart j
    refine ⟨hsm.continuousOn.isOpen_inter_preimage isOpen_ball hO, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyR⟩
      obtain ⟨hb, hψy⟩ := hout y hy
      exact ⟨_, ⟨hb, by rw [mem_preimage, Function.comp_apply, hψy]; exact hyR⟩, hψy⟩
    · rintro ⟨b, ⟨hb, hbR⟩, rfl⟩
      exact ⟨(hmem b hb).1, hbR⟩

theorem edge_open_piece (B : StageBases C R) (j : P.edge.finite_centres.toFinset)
    (O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ) (11 / 2 * Δ) ∩ (C.laterTransport 1 ∘ B.edge.chart j) ⁻¹' O) ∧
      C.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∩ O =
        (C.laterTransport 1 ∘ B.edge.chart j) '' (ball (0 : ℝ) (11 / 2 * Δ) ∩
          (C.laterTransport 1 ∘ B.edge.chart j) ⁻¹' O) :=
  open_piece_of_chart _ _ (ρ j.1) Δ _ _ O hO (B.edge.spec.base_chart j).1.continuousOn
    (fun b hb => ((B.edge.spec.base_chart j).2.1 b hb).1) (B.edge.spec.base_chart j).2.2

theorem slim_open_piece (B : StageBases C R) (j : P.slim.finite_centres.toFinset)
    (O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩ (C.laterTransport 2 ∘ B.slim.chart j) ⁻¹' O) ∧
      C.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∩ O =
        (C.laterTransport 2 ∘ B.slim.chart j) '' (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩
          (C.laterTransport 2 ∘ B.slim.chart j) ⁻¹' O) :=
  open_piece_of_chart _ _ (ρ j.1) (10 ^ 5 * Δ) _ _ O hO
    (B.slim.spec.base_chart j).1.continuousOn
    (fun b hb => ((B.slim.spec.base_chart j).2.1 b hb).1) (B.slim.spec.base_chart j).2.2

theorem fibre_eq (B : StageBases C R) {st : Fin 3}
    {w₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw₀ : w₀ ∈ C.markedBase st) {p : X} (hp : p ∈ C.carrier st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀ ↔
      C.stageMap st p = w₀ := by
  have h := B.later.rf st hw₀
  constructor
  · intro hE
    have hm : p ∈ {p | p ∈ C.carrier st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} :=
      ⟨hp, hE⟩
    rw [h] at hm
    exact hm.2
  · intro hf
    have hm : p ∈ {p | p ∈ C.carrier st ∧ C.stageMap st p = w₀} := ⟨hp, hf⟩
    rw [← h] at hm
    exact hm.2

end StageBases

end Chain

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_stage_bases (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithPlanes (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      Nonempty (StageBases C.toChain C.rough) ∧
      ∀ st, MapsTo (fun p => (gafStageQ (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero st).starProjection (C.toChain.E p))
        (gafStageDomain5 (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartAtlas st)
        (C.toChain.finalBase st) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_dihedralTiny_chainWithPlanes Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨C.bases⟩,
    C.bases.later.mapsTo_base⟩

end DifferentialGeometry.Geometry.Collapse
