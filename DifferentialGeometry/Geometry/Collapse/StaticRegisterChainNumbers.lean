module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

theorem earlyDataShared_bcut_ge (K : ℕ) :
    gafCutoffConstant ≤ (earlyDataShared K).bcut := by
  have hP1 : 1 ≤ cgpProfileBound := cgpProfileBound_spec.1
  have hPP : cgpProfileBound ≤ (earlyDataShared K).P :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h4 : cgpProfileBound ^ 4 ≤ (earlyDataShared K).P ^ 4 :=
    pow_le_pow_left₀ (by linarith only [hP1]) hPP 4
  have hN : (earlyDataShared K).N = gafMultiplicity := rfl
  rw [gafCutoffConstant, ClosedEarlyData.bcut, hN]
  have hpos : (0 : ℝ) ≤ 10 ^ 4 * ((gafMultiplicity : ℝ) + 1) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h4 hpos
  linarith only [this]

theorem earlyDataShared_L₀_ge (K : ℕ) : gafDerivativeBound ≤ (earlyDataShared K).L₀ :=
  le_max_right _ _

theorem earlyDataShared_κ_le (K : ℕ) : (earlyDataShared K).κ ≤ gafKappa := by
  have hP1 : 1 ≤ cgpProfileBound := cgpProfileBound_spec.1
  have hPP : cgpProfileBound ≤ (earlyDataShared K).P :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 : cgpProfileBound ^ 2 ≤ (earlyDataShared K).P ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hP1]) hPP 2
  have hN : (earlyDataShared K).N = gafMultiplicity := rfl
  rw [gafKappa, ClosedEarlyData.κ, hN]
  have hpos : (0 : ℝ) < 1000 * ((gafMultiplicity : ℝ) + 1) * cgpProfileBound ^ 2 := by
    positivity
  apply one_div_le_one_div_of_le hpos
  have hm : (0 : ℝ) ≤ 1000 * ((gafMultiplicity : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left h2 hm

theorem chain_stage_step {bc L₀ gc L c₀ c₁ Ξ S e Γ : ℝ} (hbc : 0 ≤ bc) (hL₀ : 0 ≤ L₀)
    (hgc : 0 ≤ gc) (hgcb : gc ≤ bc) (hL : 0 ≤ L) (hLL : L ≤ L₀) (hc₀ : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1)
    (hc₀c : c₀ ≤ c₁ / (16 * (1 + bc) * (1 + L₀))) (hΞ : 0 ≤ Ξ)
    (hΞc : Ξ < c₁ / (16 * (1 + bc) * (1 + L₀))) (hΞ1 : Ξ ≤ 1 / 10) (hS : 0 ≤ S) (hS1 : S ≤ 1 / 2)
    (hΓc : Γ ≤ c₁ / 16) (he : e < Γ * S / 100) :
    (c₀ + (5 / 3 * Ξ * S + (1 + Ξ) * c₀)) < c₁ ∧
      ((5 / 3 * Ξ * S + (1 + Ξ) * c₀) * gc * (L + c₀) + Ξ * (L + c₀) + e + 2 * c₀) < c₁ := by
  set A : ℝ := 16 * (1 + bc) * (1 + L₀) with hA
  set y : ℝ := c₁ / A with hy
  have hA16 : 16 ≤ A := by
    have h1 : 1 ≤ (1 + bc) * (1 + L₀) := by nlinarith only [hbc, hL₀]
    rw [hA]
    nlinarith only [h1]
  have hApos : 0 < A := by linarith only [hA16]
  have hc₁ : c₁ = A * y := by rw [hy]; field_simp
  have hy0 : 0 < y := lt_of_le_of_lt hΞ hΞc
  have hc₁pos : 0 < c₁ := by rw [hc₁]; positivity
  have hΞS : Ξ * S ≤ y * (1 / 2) := mul_le_mul hΞc.le hS1 hS hy0.le
  have h1Ξ : (1 + Ξ) * c₀ ≤ (11 / 10) * y :=
    mul_le_mul (by linarith only [hΞ1]) hc₀c hc₀ (by norm_num)
  have hX : 5 / 3 * Ξ * S + (1 + Ξ) * c₀ ≤ 2 * y := by
    nlinarith only [hΞS, h1Ξ, hy0]
  have hX0 : 0 ≤ 5 / 3 * Ξ * S + (1 + Ξ) * c₀ := by positivity
  have hgL : gc * (L + c₀) ≤ bc * (L₀ + 1) :=
    mul_le_mul hgcb (by linarith only [hLL, hc₀1]) (by linarith only [hL, hc₀]) hbc
  have hgL0 : 0 ≤ gc * (L + c₀) := by positivity
  have hXg : (5 / 3 * Ξ * S + (1 + Ξ) * c₀) * gc * (L + c₀) ≤ 2 * y * (bc * (L₀ + 1)) := by
    rw [mul_assoc]
    exact mul_le_mul hX hgL hgL0 (by linarith only [hy0])
  have hbL : 2 * y * (bc * (L₀ + 1)) ≤ c₁ / 8 := by
    rw [hc₁, hA]
    have : bc * (L₀ + 1) ≤ (1 + bc) * (1 + L₀) := by nlinarith only [hL₀]
    nlinarith only [mul_le_mul_of_nonneg_left this hy0.le]
  have hΞL : Ξ * (L + c₀) ≤ y * (L₀ + 1) :=
    mul_le_mul hΞc.le (by linarith only [hLL, hc₀1]) (by linarith only [hL, hc₀]) hy0.le
  have hyL : y * (L₀ + 1) ≤ c₁ / 16 := by
    rw [hc₁, hA]
    have : (L₀ + 1) ≤ (1 + bc) * (1 + L₀) := by nlinarith only [hbc, hL₀]
    nlinarith only [mul_le_mul_of_nonneg_left this hy0.le]
  have hΓS : Γ * S ≤ c₁ / 16 * (1 / 2) :=
    mul_le_mul hΓc hS1 hS (by linarith only [hc₁pos])
  have hy16 : y ≤ c₁ / 16 := by
    rw [hc₁]
    nlinarith only [hA16, hy0]
  refine ⟨by linarith only [hc₀c, hX, hy16, hc₁pos],
    by linarith only [hXg, hbL, hΞL, hyL, he, hΓS, hc₀c, hy16, hc₁pos]⟩

theorem chain_stage_zero {bc L₀ gc L c Ξ S e Γ : ℝ} (hbc : 0 ≤ bc) (hL₀ : 0 ≤ L₀)
    (hgc : 0 ≤ gc) (hgcb : gc ≤ bc) (hL : 0 ≤ L) (hLL : L ≤ L₀) (hΞ : 0 ≤ Ξ)
    (hΞc : Ξ < c / (16 * (1 + bc) * (1 + L₀))) (hS : 0 ≤ S) (hS1 : S ≤ 1 / 2)
    (hΓc : Γ ≤ c / 16) (he : e < Γ * S / 100) :
    5 / 3 * Ξ * S < c ∧ (5 / 3 * Ξ * S * gc * L + Ξ * L + e) < c := by
  set A : ℝ := 16 * (1 + bc) * (1 + L₀) with hA
  set y : ℝ := c / A with hy
  have hA16 : 16 ≤ A := by
    have h1 : 1 ≤ (1 + bc) * (1 + L₀) := by nlinarith only [hbc, hL₀]
    rw [hA]
    nlinarith only [h1]
  have hApos : 0 < A := by linarith only [hA16]
  have hc : c = A * y := by rw [hy]; field_simp
  have hy0 : 0 < y := lt_of_le_of_lt hΞ hΞc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hΞS : Ξ * S ≤ y * (1 / 2) := mul_le_mul hΞc.le hS1 hS hy0.le
  have hgL : gc * L ≤ bc * L₀ := mul_le_mul hgcb hLL hL hbc
  have hgL0 : 0 ≤ gc * L := by positivity
  have hXg : 5 / 3 * Ξ * S * gc * L ≤ 5 / 3 * (y * (1 / 2)) * (bc * L₀) := by
    have h := mul_le_mul hΞS hgL hgL0 (by positivity)
    nlinarith only [h]
  have hbL : 5 / 3 * (y * (1 / 2)) * (bc * L₀) ≤ c / 16 := by
    rw [hc, hA]
    have : bc * L₀ ≤ (1 + bc) * (1 + L₀) := by nlinarith only [hbc, hL₀]
    nlinarith only [mul_le_mul_of_nonneg_left this hy0.le,
      mul_nonneg hy0.le (mul_nonneg hbc hL₀)]
  have hΞL : Ξ * L ≤ y * L₀ := mul_le_mul hΞc.le hLL hL hy0.le
  have hyL : y * L₀ ≤ c / 16 := by
    rw [hc, hA]
    have : L₀ ≤ (1 + bc) * (1 + L₀) := by nlinarith only [hbc, hL₀]
    nlinarith only [mul_le_mul_of_nonneg_left this hy0.le]
  have hΓS : Γ * S ≤ c / 16 * (1 / 2) :=
    mul_le_mul hΓc hS1 hS (by linarith only [hcpos])
  have hy16 : y ≤ c / 16 := by
    rw [hc]
    nlinarith only [hA16, hy0]
  refine ⟨by linarith only [hΞS, hy16, hcpos],
    by linarith only [hXg, hbL, hΞL, hyL, he, hΓS, hcpos]⟩

namespace ClosedStage

variable {K : ℕ} (st : ClosedStage (earlyDataShared K))

theorem stage_bounds (j : Fin 3) :
    0 < (earlyDataShared K).Ξ j (st.Γ j) ∧ (earlyDataShared K).Ξ j (st.Γ j) < 1 / 10 ∧
      (earlyDataShared K).Ξ j (st.Γ j) < st.c j / (16 * (1 + (earlyDataShared K).bcut) *
        (1 + (earlyDataShared K).L₀)) ∧
      0 < st.Sig j ∧ st.Sig j < 1 / 2 ∧ st.Sig j < (earlyDataShared K).Ξ j (st.Γ j) / 10000 ∧
      st.Sig j < st.Γ j / 200 ∧ st.Sig j < st.Γ j ^ 3 / (100 * gafGraphConst j) ∧
      0 < st.e j ∧ st.e j < 1 / 100 ∧ st.e j < st.Γ j * st.Sig j / 100 ∧
      st.e j < st.Sig j / 1000 ∧ 0 < st.Γ j ∧ st.Γ j ≤ st.c j / 16 ∧ 0 < st.c j := by
  have hΞ := st.Ξ_lt j
  have hS := st.Sig_lt j
  have he := st.e_lt j
  unfold closedAccuracyBound ClosedEarlyData.α at hΞ
  unfold closedSigmaBound at hS
  unfold closedErrorBound at he
  simp only [lt_min_iff] at hΞ hS he
  exact ⟨(earlyDataShared K).Ξ_pos j (st.Γ j) (st.Γ_pos j), hΞ.1, hΞ.2.1.1, st.Sig_pos j,
    hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, st.e_pos j, he.1, he.2.1, he.2.2.1, st.Γ_pos j, st.Γ_le j,
    st.c_pos j⟩

theorem target_bounds :
    st.c 0 ≤ st.c 1 / (16 * (1 + (earlyDataShared K).bcut) * (1 + (earlyDataShared K).L₀)) ∧
      st.c 0 ≤ 3 * st.Sig 1 / 10 ∧ st.c 0 ≤ 4 * (earlyDataShared K).κ / 5 ∧
      st.c 0 ≤ 1 / 512 ∧
      st.c 1 ≤ st.c 2 / (16 * (1 + (earlyDataShared K).bcut) *
        (1 + (earlyDataShared K).L₀)) ∧
      st.c 1 ≤ 3 * st.Sig 2 / 10 ∧ st.c 1 ≤ 4 * (earlyDataShared K).κ / 5 ∧
      st.c 1 ≤ 1 / 512 ∧ st.c 2 < 1 / 512 := by
  have h1 := st.c₁_le
  have h2 := st.c₂_le
  have h3 := st.c₃_lt
  unfold closedNextTargetBound stageT ClosedEarlyData.α at h1 h2
  unfold closedC₃Bound at h3
  simp only [le_min_iff] at h1 h2
  simp only [lt_min_iff] at h3
  exact ⟨h1.2.1.2.1.1, h1.2.1.1, h1.2.2.1, h1.2.2.2.2, h2.2.1.2.1.1, h2.2.1.1, h2.2.2.1,
    h2.2.2.2.2, h3.1.2.2⟩

theorem chain_numbers :
    (∀ j, 0 < (earlyDataShared K).Ξ j (st.Γ j) ∧ 0 < st.Sig j ∧
        128 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * st.Sig j ≤ 1 / 5 ∧ 0 ≤ st.e j) ∧
      5 / 3 * (earlyDataShared K).Ξ 0 (st.Γ 0) * st.Sig 0 < st.c 0 ∧ st.c 0 ≤ 1 / 512 ∧
      (5 / 3 * (earlyDataShared K).Ξ 0 (st.Γ 0) * st.Sig 0 * gafCutoffConstant *
          gafDerivativeBound + (earlyDataShared K).Ξ 0 (st.Γ 0) * gafDerivativeBound +
          st.e 0) < st.c 0 ∧
      st.c 0 ≤ 4 * gafKappa / 5 ∧ st.c 0 ≤ 3 * st.Sig 1 / 10 ∧
      (st.c 0 + (5 / 3 * (earlyDataShared K).Ξ 1 (st.Γ 1) * st.Sig 1 +
          (1 + (earlyDataShared K).Ξ 1 (st.Γ 1)) * st.c 0)) < st.c 1 ∧ st.c 1 ≤ 1 / 512 ∧
      ((5 / 3 * (earlyDataShared K).Ξ 1 (st.Γ 1) * st.Sig 1 +
          (1 + (earlyDataShared K).Ξ 1 (st.Γ 1)) * st.c 0) * gafCutoffConstant *
          (gafDerivativeBound + st.c 0) +
          (earlyDataShared K).Ξ 1 (st.Γ 1) * (gafDerivativeBound + st.c 0) + st.e 1 +
          2 * st.c 0) < st.c 1 ∧
      st.c 1 ≤ 4 * gafKappa / 5 ∧ st.c 1 ≤ 3 * st.Sig 2 / 10 ∧
      (st.c 1 + (5 / 3 * (earlyDataShared K).Ξ 2 (st.Γ 2) * st.Sig 2 +
          (1 + (earlyDataShared K).Ξ 2 (st.Γ 2)) * st.c 1)) < st.c 2 ∧ st.c 2 ≤ 1 / 512 ∧
      ((5 / 3 * (earlyDataShared K).Ξ 2 (st.Γ 2) * st.Sig 2 +
          (1 + (earlyDataShared K).Ξ 2 (st.Γ 2)) * st.c 1) * gafCutoffConstant *
          (gafDerivativeBound + st.c 1) +
          (earlyDataShared K).Ξ 2 (st.Γ 2) * (gafDerivativeBound + st.c 1) + st.e 2 +
          2 * st.c 1) < st.c 2 := by
  have hb := earlyDataShared_bcut_ge K
  have hL := earlyDataShared_L₀_ge K
  have hκ := earlyDataShared_κ_le K
  have hgc := gafCutoffConstant_nonneg
  have hLg : 0 ≤ gafDerivativeBound := by linarith only [one_le_gafDerivativeBound]
  have hbc : 0 ≤ (earlyDataShared K).bcut := hgc.trans hb
  have hL₀ : 0 ≤ (earlyDataShared K).L₀ := hLg.trans hL
  obtain ⟨hc01, hc0S, hc0κ, hc0, hc12, hc1S, hc1κ, hc1, hc2⟩ := st.target_bounds
  obtain ⟨hΞ0p, hΞ01, hΞ0c, hS0p, hS01, -, -, -, -, -, he0, -, -, hΓ0c, -⟩ :=
    st.stage_bounds 0
  obtain ⟨hΞ1p, hΞ11, hΞ1c, hS1p, hS11, -, -, -, -, -, he1, -, hΓ1p, hΓ1c, -⟩ :=
    st.stage_bounds 1
  obtain ⟨hΞ2p, hΞ21, hΞ2c, hS2p, hS21, -, -, -, -, -, he2, -, hΓ2p, hΓ2c, -⟩ :=
    st.stage_bounds 2
  have hc0p := st.c_pos 0
  have hc1p := st.c_pos 1
  have k0 := chain_stage_zero hbc hL₀ hgc hb hLg hL hΞ0p.le hΞ0c hS0p.le hS01.le
    hΓ0c he0
  have k1 := chain_stage_step hbc hL₀ hgc hb hLg hL hc0p.le (by linarith only [hc0]) hc01 hΞ1p.le hΞ1c
    hΞ11.le hS1p.le hS11.le hΓ1c he1
  have k2 := chain_stage_step hbc hL₀ hgc hb hLg hL hc1p.le (by linarith only [hc1]) hc12 hΞ2p.le hΞ2c
    hΞ21.le hS2p.le hS21.le hΓ2c he2
  have hmo : ∀ j, 128 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * st.Sig j ≤ 1 / 5 := fun j => by
    obtain ⟨hΞp, -, -, -, -, hSΞ, -⟩ := st.stage_bounds j
    have h1 : 128 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * st.Sig j ≤
        128 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * ((earlyDataShared K).Ξ j (st.Γ j) /
          10000) :=
      mul_le_mul_of_nonneg_left hSΞ.le (mul_nonneg (by norm_num) (inv_nonneg.mpr hΞp.le))
    have h2 : 128 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ *
        ((earlyDataShared K).Ξ j (st.Γ j) / 10000) = 128 / 10000 := by
      field_simp
    linarith only [h1, h2]
  exact ⟨fun j => ⟨(st.stage_bounds j).1, st.Sig_pos j, hmo j, (st.e_pos j).le⟩, k0.1, hc0,
    k0.2, hc0κ.trans (by linarith only [hκ]), hc0S, k1.1, hc1, k1.2,
    hc1κ.trans (by linarith only [hκ]), hc1S, k2.1,
    hc2.le, k2.2⟩

theorem chain_ranges (j : Fin 3) :
    0 < st.Γ j ∧ st.Γ j < 1 ∧ 0 < st.Sig j ∧ st.Sig j < st.Γ j / 200 ∧
      st.Sig j < st.Γ j ^ 3 / (100 * gafGraphConst j) ∧ 0 < st.e j ∧ st.e j < 1 / 100 ∧
      st.e j < st.Γ j * st.Sig j / 100 ∧ st.e j < st.Sig j / 1000 ∧
      smoothingModulusAt (gafStageDim j) K (5 / 3) ((earlyDataShared K).Ξ j) (st.Γ j) ∧
      st.Γ j * ((80 * (5 / 3) + 31) * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ + 2) < 1 := by
  obtain ⟨-, -, -, hSp, -, -, hSΓ, hSC, hep, he1, heΓ, heS, hΓp, hΓc, -⟩ := st.stage_bounds j
  obtain ⟨-, -, -, hc0, -, -, -, hc1, hc2⟩ := st.target_bounds
  have hcj : st.c j ≤ 1 / 512 := by
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2.le
  exact ⟨hΓp, by linarith only [hΓc, hcj], hSp, hSΓ, hSC, hep, he1, heΓ, heS,
    (earlyDataShared_fields K).2.2.2.2.2.2.1 st j,
    (earlyDataShared_stage_mean st j).1⟩

theorem sig_zero_le : st.Sig 0 ≤ (earlyDataShared K).Ξ 0 (st.Γ 0) / 10000 :=
  (st.stage_bounds 0).2.2.2.2.2.1.le

end ClosedStage

theorem one_le_stageNbAt_zero {D : ClosedEarlyData} (st : ClosedStage D) :
    1 ≤ stageNbAt st 0 := by
  unfold stageNbAt
  have hb := st.one_le_stageBufferAt 0
  have h1 : (1 : ℝ) ≤ (1 + 2 * (5 / 3) * 165 * stageBufferAt st 0) ^ gafStageDim 0 :=
    one_le_pow₀ (by linarith only [hb])
  exact h1.trans (Nat.le_ceil _)

theorem ClosedStage.chain_scaleConstant_le {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} (hNb : T.Nb = maxNb)
    (hcw : T.cw = maxCw) (st : ClosedStage (earlyDataShared K)) :
    100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * stageCwAt st 0 / st.Sig 0) ≤
      closedStaticScaleConstant (earlyDataShared K) T st := by
  unfold closedStaticScaleConstant
  rw [hNb, hcw]
  have hS := st.Sig_pos 0
  have hcw0 := stageCwAt_nonneg st 0
  have hcm := stageCwAt_le_max st 0
  have hnm := stageNbAt_le_max st 0
  have hn1 := one_le_stageNbAt_zero st
  have hmc : 0 ≤ maxCw st := maxCw_nonneg st
  have hprod : 1 * stageCwAt st 0 ≤ maxNb st * maxCw st :=
    mul_le_mul (hn1.trans hnm) hcm hcw0 (by linarith only [hn1, hnm])
  have hdiv : 1 * stageCwAt st 0 / st.Sig 0 ≤ maxNb st * maxCw st / st.Sig 0 :=
    div_le_div_of_nonneg_right hprod hS.le
  have hb := earlyDataShared_bcut_ge K
  have hL := earlyDataShared_L₀_ge K
  have hLg := one_le_gafDerivativeBound
  have hgc := gafCutoffConstant_nonneg
  have h1 : 1 + gafCutoffConstant + 1 * stageCwAt st 0 / st.Sig 0 ≤
      1 + (earlyDataShared K).bcut + maxNb st * maxCw st / st.Sig 0 :=
    by linarith only [hb, hdiv]
  have h0 : 0 ≤ 1 + gafCutoffConstant + 1 * stageCwAt st 0 / st.Sig 0 := by
    have : 0 ≤ 1 * stageCwAt st 0 / st.Sig 0 :=
      div_nonneg (by linarith only [hcw0]) hS.le
    linarith only [hgc, this]
  have h2 : 100 * (gafDerivativeBound + 1) ≤ 100 * ((earlyDataShared K).L₀ + 1) :=
    by linarith only [hL]
  exact mul_le_mul h2 h1 h0 (by linarith only [hLg, hL])

theorem ClosedStage.sig_lt {K : ℕ} (st : ClosedStage (earlyDataShared K)) :
    st.Sig 0 < st.Sig 1 ∧ st.Sig 1 < st.Sig 2 := by
  obtain ⟨-, hc0S, -, -, -, hc1S, -, -, -⟩ := st.target_bounds
  obtain ⟨-, -, -, -, -, -, hS0, -, -, -, -, -, -, hΓ0, -⟩ := st.stage_bounds 0
  obtain ⟨-, -, -, -, -, -, hS1, -, -, -, -, -, -, hΓ1, -⟩ := st.stage_bounds 1
  have h1 := st.Sig_pos 1
  have h2 := st.Sig_pos 2
  constructor
  · linarith only [hS0, hΓ0, hc0S, h1]
  · linarith only [hS1, hΓ1, hc1S, h2]

theorem ClosedStage.smv_le_scaleConstant {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} (hNb : T.Nb = maxNb)
    (hcw : T.cw = maxCw) (st : ClosedStage (earlyDataShared K)) (j : Fin 3) :
    2 * stageCwAt st j / st.Sig j ≤ closedStaticScaleConstant (earlyDataShared K) T st / 100 := by
  unfold closedStaticScaleConstant
  rw [hNb, hcw]
  have hS0 := st.Sig_pos 0
  have hSj := st.Sig_pos j
  have hS0j : st.Sig 0 ≤ st.Sig j := by
    obtain ⟨h01, h12⟩ := st.sig_lt
    fin_cases j
    · exact le_rfl
    · exact h01.le
    · exact (h01.trans h12).le
  have hcwj := stageCwAt_nonneg st j
  have hcm := stageCwAt_le_max st j
  have hnm := stageNbAt_le_max st 0
  have hn1 := one_le_stageNbAt_zero st
  have hmc : 0 ≤ maxCw st := maxCw_nonneg st
  have hprod : stageCwAt st j ≤ maxNb st * maxCw st := by
    have := mul_le_mul (hn1.trans hnm) hcm hcwj (by linarith only [hn1, hnm])
    linarith only [this]
  have hd1 : stageCwAt st j / st.Sig j ≤ stageCwAt st j / st.Sig 0 :=
    div_le_div_of_nonneg_left hcwj hS0 hS0j
  have hd2 : stageCwAt st j / st.Sig 0 ≤ maxNb st * maxCw st / st.Sig 0 :=
    div_le_div_of_nonneg_right hprod hS0.le
  have hb : 0 ≤ (earlyDataShared K).bcut :=
    gafCutoffConstant_nonneg.trans (earlyDataShared_bcut_ge K)
  have hL : 1 ≤ (earlyDataShared K).L₀ := (earlyDataShared K).one_le_L₀
  have hq : 0 ≤ maxNb st * maxCw st / st.Sig 0 :=
    div_nonneg (mul_nonneg (maxNb_nonneg st) hmc) hS0.le
  have h2 : 2 * stageCwAt st j / st.Sig j = 2 * (stageCwAt st j / st.Sig j) := by ring
  rw [h2]
  have hX : 2 * (maxNb st * maxCw st / st.Sig 0) ≤
      100 * ((earlyDataShared K).L₀ + 1) *
        (1 + (earlyDataShared K).bcut + maxNb st * maxCw st / st.Sig 0) / 100 := by
    have : 2 * (1 + (earlyDataShared K).bcut + maxNb st * maxCw st / st.Sig 0) ≤
        ((earlyDataShared K).L₀ + 1) *
          (1 + (earlyDataShared K).bcut + maxNb st * maxCw st / st.Sig 0) :=
      mul_le_mul_of_nonneg_right (by linarith only [hL]) (by linarith only [hb, hq])
    have e : 100 * ((earlyDataShared K).L₀ + 1) *
        (1 + (earlyDataShared K).bcut + maxNb st * maxCw st / st.Sig 0) / 100 =
        ((earlyDataShared K).L₀ + 1) *
          (1 + (earlyDataShared K).bcut + maxNb st * maxCw st / st.Sig 0) := by ring
    rw [e]
    linarith only [this, hb]
  linarith only [hd1, hd2, hX]

end DifferentialGeometry.Geometry.Collapse

section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem nb_cw_slots {D : ClosedEarlyData} (S : ClosedStage D) :
    ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
      (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
      (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
      (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
        εr e T V vs ζ Λz),
      0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
      1000000 * Δ * Λ < 1 / 100000 →
      ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
          (sel x) = x) →
      ∀ sg : ℝ, 0 < sg → 128 * stageBuffer S * sg ≤ 1 / 5 →
      ∀ Γ : ℝ, 0 < Γ → Γ * ((80 * (5 / 3) + 31) * stageBuffer S + 2) < 1 →
      ∀ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
        Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        Module.finrank ℝ (plane x) = gafStageDim 0) →
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩
            ball x (sg * ρ (sel x) / Γ))
          ((AffineSubspace.mk' x (plane x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) →
      ∀ (I : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (hI : I.Finite), I ⊆ gafCloud P.toLocalChartFamily P.zero 0 →
        I.PairwiseDisjoint (fun i => ball i (sg * ρ (sel i))) →
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
          ((I ∩ {i | (closedBall i (80 * stageBuffer S * (sg * ρ (sel i))) ∩
              ball x (30 * stageBuffer S * (sg * ρ (sel x)))).Nonempty}).ncard : ℝ) ≤
            sharedNb S ∧
          ∀ i ∈ I, (closedBall i (80 * stageBuffer S * (sg * ρ (sel i))) ∩
              ball x (30 * stageBuffer S * (sg * ρ (sel x)))).Nonempty →
            sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel i) ∧
            sg * ρ (sel i) ≤ (5 / 3) * (sg * ρ (sel x)) ∧
            dist i x < 165 * stageBuffer S * (sg * ρ (sel x))) ∧
        ((⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
            ball x (8 * stageBuffer S * (sg * ρ (sel x)))) ⊆
          ⋃ i ∈ I, ball i (20 * stageBuffer S * (sg * ρ (sel i))) →
          ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
          ∀ y ∈ ball x (8 * stageBuffer S * (sg * ρ (sel x))),
            (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' => ballCutoff i (40 * stageBuffer S * (sg *
                ρ (sel i)))
                (2 * (40 * stageBuffer S * (sg * ρ (sel i)))) y' / (∑ a ∈ hI.toFinset,
                  ballCutoff a (40 * stageBuffer S * (sg * ρ (sel a))) (2 * (40 *
                      stageBuffer S * (sg * ρ (sel a))))
                    y')) y‖) ≤ sharedCw S / (sg * ρ (sel x))) :=
  (Classical.choose_spec nb_cw_stage_selection 0 (stageBuffer S)
    S.one_le_stageBuffer).2

def rowsStrategyNb (D : ClosedEarlyData) : ClosedStaticThresholds D :=
  { rowsStrategy D with
    Nb := sharedNb
    Nb_nonneg := fun _ => Nat.cast_nonneg _
    cw := sharedCw
    cw_nonneg := sharedCw_nonneg }

theorem rowsStrategyNb_below (D : ClosedEarlyData) :
    ClosedStrategyBelow (rowsStrategyNb D) (rowsStrategy D) where
  threshold_le_threeSplittingExclusionThreshold := le_rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  β₂Up_le := fun _ _ _ => le_rfl
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => le_rfl
  coarseBorderScale_le := fun _ _ _ _ _ => le_rfl
  endpointUp_le := fun _ _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => le_rfl
  splitUp_le := fun _ _ _ _ _ => le_rfl
  β₁Up_le := fun _ _ _ _ _ _ => le_rfl
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl
  LmaxLow_ge := fun _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

end DifferentialGeometry.Geometry.Collapse

end
