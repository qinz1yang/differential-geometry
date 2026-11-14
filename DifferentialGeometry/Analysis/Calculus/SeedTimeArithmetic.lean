module

public import DifferentialGeometry.Analysis.Calculus.SeedArithmetic

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Calculus

open Filter
open scoped Topology

theorem seed_half_window_time_normalization {t r : ℝ}
    (hr : 0 < r) (htime : 2 * r ^ 2 < t) (H : ℝ) :
    1 < (t - r ^ 2 / 2) / (t / 2) ∧
      (t - r ^ 2 / 2) / (t / 2) < 2 ∧
      ((t / 2) * (H * (r ^ 2)⁻¹)) *
        (2 - (t - r ^ 2 / 2) / (t / 2)) = H / 2 := by
  have ht : 0 < t := by nlinarith [sq_pos_of_pos hr]
  have heq : (t - r ^ 2 / 2) / (t / 2) = 2 - r ^ 2 / t := by
    field_simp
  have hpos : 0 < r ^ 2 / t := div_pos (pow_pos hr 2) ht
  have hlt : r ^ 2 / t < 1 := (div_lt_one ht).mpr (by nlinarith [sq_nonneg r])
  rw [heq]
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp
  ring

theorem seed_time_scaled_curvature_lower {H t r N : ℝ}
    (hH : 0 < H) (ht : 0 ≤ t) (hr : 0 < r) (hN : 0 < N)
    (hsmall : r ≤ Real.sqrt t / N) :
    (H / 2) * N ^ 2 ≤ (t / 2) * (H * (r ^ 2)⁻¹) := by
  have hmul : r * N ≤ Real.sqrt t := (le_div_iff₀ hN).mp hsmall
  have hsq := pow_le_pow_left₀ (mul_pos hr hN).le hmul 2
  rw [mul_pow, Real.sq_sqrt ht] at hsq
  have heq : (t / 2) * (H * (r ^ 2)⁻¹) = ((H / 2) * t) / r ^ 2 := by ring
  rw [heq, le_div_iff₀ (pow_pos hr 2)]
  have h := mul_le_mul_of_nonneg_left hsq (half_pos hH).le
  nlinarith

theorem seed_time_scaled_curvature_family {H : ℝ} (hH : 2 ≤ H)
    (t r : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (hr : ∀ n, 0 < r n)
    (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / ((n : ℝ) + 1)) :
    (∀ n, 1 ≤ (t n / 2) * (H * (r n ^ 2)⁻¹)) ∧
      Tendsto (fun n => (t n / 2) * (H * (r n ^ 2)⁻¹)) atTop atTop ∧
      Tendsto (fun n => ((t n / 2) * (H * (r n ^ 2)⁻¹)) * 2) atTop atTop := by
  have hH0 : 0 < H := by linarith
  have hbound (n : ℕ) : (H / 2) * ((n : ℝ) + 1) ^ 2 ≤
      (t n / 2) * (H * (r n ^ 2)⁻¹) :=
    seed_time_scaled_curvature_lower hH0 (ht n) (hr n) (by positivity) (hsmall n)
  have hlinear (n : ℕ) : (H / 2) * ((n : ℝ) + 1) ≤
      (t n / 2) * (H * (r n ^ 2)⁻¹) := by
    have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact (mul_le_mul_of_nonneg_left hpow (half_pos hH0).le).trans (hbound n)
  have hlim : Tendsto (fun n => (t n / 2) * (H * (r n ^ 2)⁻¹)) atTop atTop :=
    tendsto_atTop_mono hlinear
      ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop
        (half_pos hH0))
  refine ⟨?_, hlim, hlim.atTop_mul_const (by norm_num)⟩
  intro n
  have hN : 1 ≤ (n : ℝ) + 1 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h := mul_le_mul_of_nonneg_left hN (half_pos hH0).le
  nlinarith [hlinear n]

theorem seed_time_normalized_kappa_scale {H t r : ℝ}
    (hH : 0 < H) (ht : 0 < t) (hr : 0 < r) :
    (r / 200 / Real.sqrt (t / 2)) *
      Real.sqrt ((t / 2) * (H * (r ^ 2)⁻¹)) = Real.sqrt H / 200 := by
  rw [Real.sqrt_mul (half_pos ht).le, sqrt_seed_scale hH hr]
  field_simp [(Real.sqrt_pos.mpr (half_pos ht)).ne', hr.ne']

end DifferentialGeometry.Analysis.Calculus
