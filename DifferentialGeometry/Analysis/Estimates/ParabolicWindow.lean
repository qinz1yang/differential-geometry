module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem mul_le_two_mul_of_parabolic_window {c Tno Tn sigma L R tau : ℝ} (hc : 0 < c)
    (hT : Tno = c * Tn) (h2c : 2 * c < Tno)
    (hroom : Tn - 1 / 2 ≤ sigma - L ^ 2 / R) (hR : 1 ≤ R)
    (htau : c * (sigma - L / R) ≤ tau) : Tno ≤ 2 * tau := by
  have hR0 : 0 < R := by linarith
  have hq : -(1 / 4 : ℝ) ≤ (L ^ 2 - L) / R := by
    have h1 : -(1 / 4 : ℝ) ≤ L ^ 2 - L := by nlinarith [sq_nonneg (L - 1 / 2)]
    rcases le_or_gt 0 (L ^ 2 - L) with h | h
    · exact le_trans (by norm_num) (div_nonneg h hR0.le)
    · rw [le_div_iff₀ hR0]
      nlinarith
  have hsplit : sigma - L / R = (sigma - L ^ 2 / R) + (L ^ 2 - L) / R := by ring
  have hsig : Tn - 3 / 4 ≤ sigma - L / R := by
    rw [hsplit]
    linarith
  have hTn2 : 2 < Tn := by
    have : 2 * c < c * Tn := hT ▸ h2c
    nlinarith
  have hcσ : c * (Tn - 3 / 4) ≤ c * (sigma - L / R) :=
    mul_le_mul_of_nonneg_left hsig hc.le
  nlinarith

theorem delta_mul_le_of_antitone_of_window {delta rho : ℝ → ℝ} {theta tau T : ℝ}
    (hanti : AntitoneOn rho (Ici 0)) (hrho : ∀ x, 0 ≤ x → 0 < rho x)
    (hdelta : ∀ x, 0 ≤ x → delta x < 1)
    (hcompat : ∀ x y, 0 ≤ x → x ≤ y → y ≤ theta * x → delta x * rho x ≤ rho y)
    (htau : 0 ≤ tau) (hT : 0 ≤ T) (hw : T ≤ theta * tau) :
    delta tau * rho tau ≤ rho T := by
  rcases le_or_gt tau T with h | h
  · exact hcompat tau T htau h hw
  · have hδ1 := hdelta tau htau
    have hρ0 := hrho tau htau
    have hanti' := hanti (show T ∈ Ici (0 : ℝ) from hT)
      (show tau ∈ Ici (0 : ℝ) from htau) h.le
    have : delta tau * rho tau ≤ rho tau := by
      have := mul_le_mul_of_nonneg_right hδ1.le hρ0.le
      linarith
    exact this.trans hanti'

end DifferentialGeometry.Analysis
