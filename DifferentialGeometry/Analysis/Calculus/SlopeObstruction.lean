module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem not_slope_bound_of_constant_on_Icc {A S Err : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ t ∈ Icc a b, A t = A a) (hErr : Err a = 0) (hSA : 0 ≤ S a * A a / 2) :
    ¬ (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (A (t + h) - A t) / h ≤ -2 * Real.pi - S t * A t / 2 + Err t + ε) := by
  intro h
  obtain ⟨δ, hδpos, hδ⟩ := h a ⟨le_rfl, hab⟩ Real.pi Real.pi_pos
  obtain ⟨k, hkpos, hkδ, hkb⟩ :
      ∃ k : ℝ, 0 < k ∧ k < δ ∧ k ≤ (b - a) / 2 := by
    refine ⟨min (δ / 2) ((b - a) / 2), lt_min (by linarith) (by linarith), ?_,
      min_le_right _ _⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hak : a + k ≤ b := by linarith
  have hAeq : A (a + k) = A a := hA (a + k) ⟨by linarith, hak⟩
  have hquot : (A (a + k) - A a) / k = 0 := by rw [hAeq, sub_self, zero_div]
  have hle := hδ k ⟨hkpos, hkδ⟩ hak
  rw [hquot, hErr] at hle
  have hneg : 0 ≤ -Real.pi - S a * A a / 2 := by linarith
  linarith [Real.pi_pos, hSA]

theorem two_pi_add_half_scalar_mul_le_error_of_constant_on_Icc {A S Err : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ∀ t ∈ Icc a b, A t = A a)
    (h : ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (A (t + h) - A t) / h ≤ -2 * Real.pi - S t * A t / 2 + Err t + ε) :
    2 * Real.pi + S a * A a / 2 ≤ Err a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδpos, hδ⟩ := h a ⟨le_rfl, hab⟩ (ε / 2) (by linarith)
  obtain ⟨k, hkpos, hkδ, hkb⟩ :
      ∃ k : ℝ, 0 < k ∧ k < δ ∧ k ≤ (b - a) / 2 := by
    refine ⟨min (δ / 2) ((b - a) / 2), lt_min (by linarith) (by linarith), ?_,
      min_le_right _ _⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hak : a + k ≤ b := by linarith
  have hAeq : A (a + k) = A a := hA (a + k) ⟨by linarith, hak⟩
  have hquot : (A (a + k) - A a) / k = 0 := by rw [hAeq, sub_self, zero_div]
  have hle := hδ k ⟨hkpos, hkδ⟩ hak
  rw [hquot] at hle
  linarith

theorem le_of_isLocalMin_of_slope_bound {F : ℝ → ℝ} {a b C t : ℝ} (hat : a < t) (htb : t < b)
    (_hcont : ContinuousOn F (Icc a b))
    (hmin : ∀ s ∈ Ioo a b, F t ≤ F s)
    (hslope : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (F (t + h) - F t) / h ≤ C + ε) :
    0 ≤ C := by
  by_contra hC
  have hCneg : C < 0 := lt_of_not_ge hC
  obtain ⟨δ, hδpos, hδ⟩ := hslope (-C / 2) (by linarith)
  obtain ⟨k, hkpos, hkδ, hkb⟩ :
      ∃ k : ℝ, 0 < k ∧ k < δ ∧ k < b - t := by
    refine ⟨min (δ / 2) ((b - t) / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hmem : t + k ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hle := hδ k ⟨hkpos, hkδ⟩ (le_of_lt (by linarith : t + k < b))
  have hnonneg : 0 ≤ (F (t + k) - F t) / k :=
    div_nonneg (sub_nonneg.mpr (hmin (t + k) hmem)) hkpos.le
  have hsum : 0 ≤ C + (-C / 2) := hnonneg.trans hle
  linarith

end DifferentialGeometry.Analysis
