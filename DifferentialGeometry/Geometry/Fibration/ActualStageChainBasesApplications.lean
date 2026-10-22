import DifferentialGeometry.Geometry.Fibration.ActualStageChainBasesRow
import DifferentialGeometry.Geometry.Fibration.ActualStageChainERowInhabitant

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
  {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem Gaf02Chain.stage_submersion_slim_range_BAS
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    LinearMap.range (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap_BAS 2 q)) p).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (C.stage_submersion_slim_BAS R j hp hη)

namespace Gaf02Bases

variable {C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw} {R : Gaf02RoughData C}

theorem final_point_BAS (B : Gaf02Bases C R) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5_BAS P.toLocalChartPackets st) :
    C.Θ_BAS st (C.stageMap_BAS st p) ∈ C.finalBase_BAS st :=
  B.later.final_factor st p ▸ B.later.mapsTo_final st hp

theorem circle_open_piece_BAS (B : Gaf02Bases C R)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (O : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ²) (11 / 2 * 1) ∩ (C.Θ_BAS 0 ∘ B.circle.chart j) ⁻¹' O) ∧
      C.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets j)
          (gafCircleMarker P.toLocalChartPackets j) (ρ j.1) 1 ∩ O =
        (C.Θ_BAS 0 ∘ B.circle.chart j) '' (ball (0 : ℝ²) (11 / 2 * 1) ∩
          (C.Θ_BAS 0 ∘ B.circle.chart j) ⁻¹' O) :=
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

theorem edge_open_piece_BAS (B : Gaf02Bases C R) (j : P.edge.finite_centres.toFinset)
    (O : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ) (11 / 2 * Δ) ∩ (C.Θ_BAS 1 ∘ B.edge.chart j) ⁻¹' O) ∧
      C.finalBase_BAS 1 ∩ markedCondition_BPRE
          (axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∩ O =
        (C.Θ_BAS 1 ∘ B.edge.chart j) '' (ball (0 : ℝ) (11 / 2 * Δ) ∩
          (C.Θ_BAS 1 ∘ B.edge.chart j) ⁻¹' O) :=
  open_piece_of_chart_BAS _ _ (ρ j.1) Δ _ _ O hO (B.edge.spec.base_chart j).1.continuousOn
    (fun b hb => ((B.edge.spec.base_chart j).2.1 b hb).1) (B.edge.spec.base_chart j).2.2

theorem slim_open_piece_BAS (B : Gaf02Bases C R) (j : P.slim.finite_centres.toFinset)
    (O : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩ (C.Θ_BAS 2 ∘ B.slim.chart j) ⁻¹' O) ∧
      C.finalBase_BAS 2 ∩ markedCondition_BPRE
          (axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∩ O =
        (C.Θ_BAS 2 ∘ B.slim.chart j) '' (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩
          (C.Θ_BAS 2 ∘ B.slim.chart j) ⁻¹' O) :=
  open_piece_of_chart_BAS _ _ (ρ j.1) (10 ^ 5 * Δ) _ _ O hO
    (B.slim.spec.base_chart j).1.continuousOn
    (fun b hb => ((B.slim.spec.base_chart j).2.1 b hb).1) (B.slim.spec.base_chart j).2.2

theorem fibre_eq_BAS (B : Gaf02Bases C R) {st : Fin 3}
    {w₀ : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hw₀ : w₀ ∈ C.markedBase_BAS st) {p : X} (hp : p ∈ C.carrier_BAS st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.Θ_BAS st w₀ ↔
      C.stageMap_BAS st p = w₀ := by
  have h := B.later.rf st hw₀
  constructor
  · intro hE
    have hm : p ∈ {p | p ∈ C.carrier_BAS st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.Θ_BAS st w₀} :=
      ⟨hp, hE⟩
    rw [h] at hm
    exact hm.2
  · intro hf
    have hm : p ∈ {p | p ∈ C.carrier_BAS st ∧ C.stageMap_BAS st p = w₀} := ⟨hp, hf⟩
    rw [← h] at hm
    exact hm.2

end Gaf02Bases

end Chain

attribute [local instance] dihedralTinyMetricSpace_CHI

theorem gaf02Bases_dihedralTiny_BAS (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainE (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      Nonempty (Gaf02Bases C.toChain C.rough) ∧
      ∀ st, MapsTo (fun p => (gafStageQ (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).zero st).starProjection (C.toChain.E p))
        (gafStageDomain5_BAS (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).toLocalChartPackets st)
        (C.toChain.finalBase_BAS st) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_gaf02ChainE_row_dihedralTiny_CHI Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨C.bases_BAS⟩,
    C.bases_BAS.later.mapsTo_final⟩

end DifferentialGeometry.Geometry.Collapse
