module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem exists_large_mul_exp_inv_le
    {q r0 C : ℝ} (hq : 0 < q) (hr0 : 0 < r0) (hC : 0 ≤ C) (c : ℝ) :
    ∃ D : ℝ, 1 < D ∧ q ≤ D ∧ c < D ∧
      max 4 (50 * Real.exp (C * (20 * (q / D)))) * (q / D) ≤ r0 := by
  let K : ℝ := max 4 (50 * Real.exp (C * 20))
  let B : ℝ := max 1 (max q (max c (K * q / r0)))
  let D : ℝ := B + 1
  have hBD : B < D := by
    dsimp only [D]
    linarith
  have h1B : (1 : ℝ) ≤ B := by
    dsimp only [B]
    exact le_max_left _ _
  have hqB : q ≤ B := by
    dsimp only [B]
    exact (le_max_left q _).trans (le_max_right 1 _)
  have hcB : c ≤ B := by
    dsimp only [B]
    exact ((le_max_left c _).trans (le_max_right q _)).trans (le_max_right 1 _)
  have hcapB : K * q / r0 ≤ B := by
    dsimp only [B]
    exact ((le_max_right c _).trans (le_max_right q _)).trans (le_max_right 1 _)
  have hD : 0 < D := zero_lt_one.trans (h1B.trans_lt hBD)
  have hqD : q ≤ D := hqB.trans hBD.le
  have hqDpos : 0 < q / D := div_pos hq hD
  have hratio : q / D ≤ 1 := (div_le_one hD).mpr hqD
  have harg : C * (20 * (q / D)) ≤ C * 20 := by
    have h20 : 20 * (q / D) ≤ (20 : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 20)
    exact mul_le_mul_of_nonneg_left h20 hC
  have hfac : max 4 (50 * Real.exp (C * (20 * (q / D)))) ≤ K := by
    dsimp only [K]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr harg) (by norm_num))
  have hKqD : K * q / D ≤ r0 := by
    have hlt : K * q / r0 < D := hcapB.trans_lt hBD
    have hmul : K * q < D * r0 := (div_lt_iff₀ hr0).mp hlt
    exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hmul.le)
  have hprod : max 4 (50 * Real.exp (C * (20 * (q / D)))) * (q / D) ≤
      K * (q / D) :=
    mul_le_mul_of_nonneg_right hfac hqDpos.le
  have hKD : K * (q / D) ≤ r0 := by
    calc
      K * (q / D) = K * q / D := by ring
      _ ≤ r0 := hKqD
  exact ⟨D, h1B.trans_lt hBD, hqD, hcB.trans_lt hBD, hprod.trans hKD⟩

end DifferentialGeometry.Analysis
