module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainBases
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainERow
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRowDihedralInhabitant

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section StageChainERowInhabitant

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_chainWithPlanes (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithPlanes (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      0 < β₂ ∧ 0 < γc ∧ 0 < σs ∧ 0 < ζ ∧ C.x₀ = dihedralTinyBase := by
  obtain ⟨θ, Ξ, c, Γ, S, eg, cw, hj, -, -, -, σ, η₂, γ₀, ηc, θt, hσ, -, hη₂, hγ₀, -, hηc, hθt,
    -, hrow⟩ := chainE_row Kj (ν := 1 / 20) (cadj := 1) (by norm_num)
      (by norm_num) one_pos
  obtain ⟨-, -, -, -, -, -, -, heg0, -⟩ := hj 0
  obtain ⟨-, -, -, -, -, -, -, heg1, -⟩ := hj 1
  set β₂ : ℝ := min (min (σ / 3) η₂) (1 / 2000000) with hβ₂def
  have hβ₂ : 0 < β₂ := by positivity
  have hβ₂s : β₂ ≤ 1 / 2000000 := min_le_right _ _
  have hβ₂σ : β₂ ≤ σ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hβ₂η : β₂ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨η₁, Lc₁, η₀₁, θs, Lc₂, η₀₂, hη₁, -, hη₀₁, hθs, -, -, hη₀₂, hrow'⟩ :=
    hrow β₂ hβ₂ (by linarith) 1200 le_rfl
  set A : ℝ := eg 1 / (20 * egpGraphConst) with hAdef
  have hA : 0 < A := div_pos heg1 (mul_pos (by norm_num) edgeGraphBound_pos)
  set mσ : ℝ := min (min (θt ^ 2 / 1000) (A ^ 2 / 10 ^ 8)) (θs ^ 2 / 10 ^ 6) with hmσdef
  have hmσ : 0 < mσ := by positivity
  set σs : ℝ := mσ / 2 with hσsdef
  have hσs : 0 < σs := by positivity
  have hσsm : σs < mσ := half_lt_self hmσ
  have hσs1 : σs ≤ θt ^ 2 / 1000 := hσsm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσs2 : σs ≤ A ^ 2 / 10 ^ 8 := hσsm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσs3 : σs < θs ^ 2 / 10 ^ 6 := hσsm.trans_le (min_le_right _ _)
  set mζ : ℝ := min (min (min (θt ^ 2 / 1000) (A ^ 2 / 10 ^ 8))
    (min (1 / (1000 * (1000000 * 1200))) (θs ^ 2 / 10 ^ 6))) (1 / (100 * (1000000 * 1200)))
    with hmζdef
  have hmζ : 0 < mζ := by positivity
  set ζ : ℝ := mζ / 2 with hζdef
  have hζ : 0 < ζ := by positivity
  have hζm : ζ < mζ := half_lt_self hmζ
  have hζ1 : ζ ≤ θt ^ 2 / 1000 :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hζ2 : ζ ≤ A ^ 2 / 10 ^ 8 :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hζ3 : ζ ≤ 1 / (1000 * (1000000 * 1200)) :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hζ4 : ζ < θs ^ 2 / 10 ^ 6 :=
    hζm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hζ5 : ζ < 1 / (100 * (1000000 * 1200)) := hζm.trans_le (min_le_right _ _)
  set Lmax : ℝ := max (4 * (10 + 2 * (2000000 * 1200) + 1200 / 3)) (max σ⁻¹ (max Lc₁ Lc₂))
    with hLdef
  have hL0 : 4 * (10 + 2 * (2000000 * (1200 : ℝ)) + 1200 / 3) ≤ Lmax := le_max_left _ _
  have hL1 : σ⁻¹ ≤ Lmax := (le_max_left _ _).trans (le_max_right _ _)
  have hL2 : Lc₁ ≤ Lmax := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hL3 : Lc₂ ≤ Lmax := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hq : β₂ ≤ 1 / 4 := by linarith
  have hθt2 : (0 : ℝ) ≤ θt ^ 2 / 1000 := by positivity
  obtain ⟨C, hC⟩ := hrow' (dihedralTinyBetaFamily β₂ γ₀ Lmax σs ζ hq) le_rfl (by norm_num)
    (by norm_num) (by norm_num) hL0 (by norm_num) le_rfl le_rfl (by norm_num) le_rfl hθt2
    (by rw [zero_mul]; positivity) (by rw [dihedralTinyRowBeta_three]; norm_num)
    (by rw [dihedralTinyRowBeta_three]; norm_num)
    (by rw [dihedralTinyRowBeta_two]; linarith)
    (by rw [dihedralTinyRowBeta_two]; exact hβ₂η)
    hγ₀.le hγ₀ le_rfl hηc.le hη₁.le (by rw [dihedralTinyRowBeta_one]; exact hη₁.le) hσs hσs1
    (by positivity) hζ hζ1 (by positivity) (by norm_num) hL1 (by rw [mul_zero]; exact heg0)
    hη₀₁.le (by norm_num) (by rw [dihedralTinyRowBeta_one]; exact hη₀₁.le) hL2
    (by positivity) (by rw [zero_mul]; positivity) hσs2 (by positivity) hζ2 hζ3 (by positivity)
    (dihedralTinyRowBeta_two β₂) (by rw [dihedralTinyRowBeta_one]; exact hη₀₂.le) hL3
    hσs3 (by positivity) hζ4 hζ5 (by positivity) le_rfl dihedralTinyBase
  exact ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, cw, β₂, γ₀, Lmax, σs, ζ, hq, C, hβ₂, hγ₀, hσs, hζ, hC⟩

theorem chainE_core_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithPlanes (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      (∀ p, 0 < C.scale p ∧ |C.scale p - dihedralTinyRho p| < c 0 * dihedralTinyRho p) ∧
      (∀ j, Ξ j < 1 / (2 * gafGraphOmega)) ∧
      ∀ j (Rr rx : ℝ), 0 < Rr → 9 / 20 * S j * Rr ≤ rx → S j * Rr / 100 < rx / 4 := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_dihedralTiny_chainWithPlanes Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, C.core.1, C.core.2.2.1,
    fun j _ _ hR hrx => (C.rough.one_sheet j _ _ hR hrx).2.1⟩

end StageChainERowInhabitant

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
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    LinearMap.range (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap 2 q)) p).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (C.stage_submersion_slim R j hp hη)

namespace StageBases

variable {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw} {R : RoughStratumCharts P Ξ S eg cw}

theorem point (B : StageBases C) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    C.laterTransport st (C.stageMap st p) ∈ C.finalBase st :=
  B.later.projection_eq_laterTransport st p ▸ B.later.mapsTo_base st hp

theorem circle_open_piece (B : StageBases C)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (O : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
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

theorem edge_open_piece (B : StageBases C) (j : P.edge.finite_centres.toFinset)
    (O : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ) (11 / 2 * Δ) ∩ (C.laterTransport 1 ∘ B.edge.chart j) ⁻¹' O) ∧
      C.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∩ O =
        (C.laterTransport 1 ∘ B.edge.chart j) '' (ball (0 : ℝ) (11 / 2 * Δ) ∩
          (C.laterTransport 1 ∘ B.edge.chart j) ⁻¹' O) :=
  open_piece_of_chart _ _ (ρ j.1) Δ _ _ O hO (B.edge.spec.base_chart j).1.continuousOn
    (fun b hb => ((B.edge.spec.base_chart j).2.1 b hb).1) (B.edge.spec.base_chart j).2.2

theorem slim_open_piece (B : StageBases C) (j : P.slim.finite_centres.toFinset)
    (O : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (hO : IsOpen O) :
    IsOpen (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩ (C.laterTransport 2 ∘ B.slim.chart j) ⁻¹' O) ∧
      C.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∩ O =
        (C.laterTransport 2 ∘ B.slim.chart j) '' (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩
          (C.laterTransport 2 ∘ B.slim.chart j) ⁻¹' O) :=
  open_piece_of_chart _ _ (ρ j.1) (10 ^ 5 * Δ) _ _ O hO
    (B.slim.spec.base_chart j).1.continuousOn
    (fun b hb => ((B.slim.spec.base_chart j).2.1 b hb).1) (B.slim.spec.base_chart j).2.2

theorem fibre_eq (B : StageBases C) {st : Fin 3}
    {w₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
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
      Nonempty (StageBases C.toChain) ∧
      ∀ st, MapsTo (fun p => (gafStageQ (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero st).starProjection (C.toChain.E p))
        (gafStageDomain5 (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartAtlas st)
        (C.toChain.finalBase st) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_dihedralTiny_chainWithPlanes Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨C.bases⟩,
    C.bases.later.mapsTo_base⟩

end DifferentialGeometry.Geometry.Collapse
