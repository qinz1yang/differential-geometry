module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainInhabitant
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRowIndependentOfBeta
public import DifferentialGeometry.Geometry.Collapse.DihedralLocalChartFamily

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

attribute [local instance] dihedralTinyMetricSpace

def dihedralTinyRowBeta (β₂ : ℝ) : ℕ → ℝ := fun n => if n = 2 then β₂ else if n = 3 then 3 / 20
  else 0

theorem dihedralTinyRowBeta_one (β₂ : ℝ) : dihedralTinyRowBeta β₂ 1 = 0 := by
  simp [dihedralTinyRowBeta]

theorem dihedralTinyRowBeta_two (β₂ : ℝ) : dihedralTinyRowBeta β₂ 2 = β₂ := by
  simp [dihedralTinyRowBeta]

theorem dihedralTinyRowBeta_three (β₂ : ℝ) : dihedralTinyRowBeta β₂ 3 = 3 / 20 := by
  simp [dihedralTinyRowBeta]

theorem dihedralTinyRowBeta_le {β₂ : ℝ} (h : β₂ ≤ 1 / 4) :
    ∀ j, 1 ≤ j → j ≤ 3 → dihedralTinyRowBeta β₂ j ≤ 1 / 4 := by
  intro j hj1 hj3
  interval_cases j <;> simp [dihedralTinyRowBeta] <;> linarith

abbrev dihedralTinyBetaFamily (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4) :
    LocalChartFamilyWithZeroCurvatureAndEdgeSections dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
      dihedralTinyRho dihedralTinyRho_pos 0 (dihedralTinyRowBeta β₂) 1200 σs 0 0 0 0 0
      0 0 0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 100) (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200))
      0 ζ 0 :=
  dihedralChartFamilyWithZeroCurvatureAndEdgeSections (dihedralTinyRowBeta_le h) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl

theorem exists_dihedralTiny_beta_chain (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChain (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartAtlas Kj Ξ Γ S eg
        c cw),
      0 < β₂ ∧ 0 < γc ∧ 0 < σs ∧ 0 < ζ ∧ C.sel = fun _ _ => dihedralTinyBase := by
  obtain ⟨θ, Ξ, c, Γ, S, eg, cw, hj, -, -, -, σ, η₂, γ₀, ηc, θt, hσ, -, hη₂, hγ₀, -, hηc, hθt,
    -, hrow⟩ := exists_stageChain_independent_of_beta Kj (ν := 1 / 20) (cadj := 1) (by norm_num)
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
    hσs3 (by positivity) hζ4 hζ5 (by positivity) le_rfl (fun _ _ => dihedralTinyBase)
    (fun st x hx => by
      rw [gafCloudEnlarged_eq_empty _ (by fin_cases st <;> rfl)] at hx
      exact absurd hx (notMem_empty x))
  exact ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, cw, β₂, γ₀, Lmax, σs, ζ, hq, C, hβ₂, hγ₀, hσs, hζ, hC⟩

theorem core_row_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChain (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartAtlas Kj Ξ Γ S eg
        c cw),
      0 < β₂ ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex
        (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
        (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero => ℝ²)) ∞ C.E ∧
      (∀ p, ‖C.E p - cgpGlobalMap (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
        (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero p‖ < c 2 * dihedralTinyRho p) ∧
      ∀ p, 0 < C.scale p := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, hβ₂, -, -, -, -⟩ :=
    exists_dihedralTiny_beta_chain Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, hβ₂, C.stage_smooth.2.2,
    C.stage_error_lt.2.2, fun p => (C.scale_pos p).2⟩

end DifferentialGeometry.Geometry.Collapse
