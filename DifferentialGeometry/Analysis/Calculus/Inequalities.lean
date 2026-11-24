module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Order.SetNotation

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace DifferentialGeometry.Analysis.Calculus

theorem rpow_mul_le_of_weighted_bounds (wi wl CS CT LambdaS LambdaT NS NT Iphi Ipsi : ℝ)
    (hwi : 0 ≤ wi) (hwl : 0 ≤ wl) (hwsum : wi + wl = 1)
    (hCS : 0 ≤ CS) (hCT : 0 ≤ CT) (hLS : 0 ≤ LambdaS) (hLT : 0 ≤ LambdaT)
    (hNS : 0 ≤ NS) (hNT : 0 ≤ NT) (hIpsi : 0 ≤ Ipsi)
    (hS : Iphi ^ wi ≤ CS * LambdaS ^ (2 * (1 - wi)) * NS ^ (2 * wi))
    (hT : Ipsi ^ wl ≤ CT * LambdaT ^ (2 * (1 - wl)) * NT ^ (2 * wl)) :
    Iphi ^ wi * Ipsi ^ wl ≤
      CS * CT * (wi * (LambdaT ^ 2 * NS ^ 2) + wl * (LambdaS ^ 2 * NT ^ 2)) := by
  have hT_nn : 0 ≤ Ipsi ^ wl := Real.rpow_nonneg hIpsi _
  have hprod : Iphi ^ wi * Ipsi ^ wl ≤
      (CS * LambdaS ^ (2 * (1 - wi)) * NS ^ (2 * wi)) *
      (CT * LambdaT ^ (2 * (1 - wl)) * NT ^ (2 * wl)) :=
    mul_le_mul hS hT hT_nn (by positivity)
  have h1wi : (1 : ℝ) - wi = wl := by rw [← hwsum]; ring
  have h1wl : (1 : ℝ) - wl = wi := by rw [← hwsum]; ring
  rw [h1wi, h1wl] at hprod
  have hsq_rpow : ∀ (b : ℝ), 0 ≤ b → ∀ w : ℝ, b ^ (2 * w) = (b ^ 2) ^ w := by
    intro b hb w
    rw [Real.rpow_mul hb 2 w, Real.rpow_two]
  have hregroup :
      (CS * LambdaS ^ (2 * wl) * NS ^ (2 * wi)) *
          (CT * LambdaT ^ (2 * wi) * NT ^ (2 * wl))
        = CS * CT * ((LambdaT ^ 2 * NS ^ 2) ^ wi * (LambdaS ^ 2 * NT ^ 2) ^ wl) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      hsq_rpow LambdaS hLS wl, hsq_rpow NS hNS wi, hsq_rpow LambdaT hLT wi,
      hsq_rpow NT hNT wl]
    ring
  rw [hregroup] at hprod
  have hyoung : (LambdaT ^ 2 * NS ^ 2) ^ wi * (LambdaS ^ 2 * NT ^ 2) ^ wl ≤
      wi * (LambdaT ^ 2 * NS ^ 2) + wl * (LambdaS ^ 2 * NT ^ 2) :=
    Real.geom_mean_le_arith_mean2_weighted hwi hwl (by positivity) (by positivity) hwsum
  calc Iphi ^ wi * Ipsi ^ wl
      ≤ CS * CT * ((LambdaT ^ 2 * NS ^ 2) ^ wi * (LambdaS ^ 2 * NT ^ 2) ^ wl) := hprod
    _ ≤ CS * CT * (wi * (LambdaT ^ 2 * NS ^ 2) + wl * (LambdaS ^ 2 * NT ^ 2)) :=
        mul_le_mul_of_nonneg_left hyoung (by positivity)

theorem backwardForward_time_error_le (a s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
    |(1 - s / a) - (1 - s)| ≤ |a⁻¹ - 1| := by
  have hidentity : (1 - s / a) - (1 - s) = s * (1 - a⁻¹) := by
    rw [div_eq_mul_inv]
    ring
  have hsabs : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2.trans zero_le_one⟩
  rw [hidentity, abs_mul, abs_sub_comm 1]
  exact (mul_le_mul_of_nonneg_right hsabs (abs_nonneg (a⁻¹ - 1))).trans_eq
    (one_mul _)

theorem seed_control_radius (C : ℝ) (hC : 0 < C) :
    0 < 1 / (4 * (C + 1)) ∧ 1 / (4 * (C + 1)) ≤ 1 ∧
      (1 / (4 * (C + 1))) ^ 4 * (3 * C ^ 2) ≤ 1 := by
  let rho : ℝ := 1 / (4 * (C + 1))
  have hrho : 0 < rho := by dsimp only [rho]; positivity
  have hprod : rho * (C + 1) = 1 / 4 := by
    dsimp only [rho]
    field_simp [ne_of_gt (by linarith : 0 < C + 1)]
  have hrhoQuarter : rho ≤ 1 / 4 := by
    nlinarith [mul_nonneg hrho.le hC.le]
  have hmulQuarter : rho * C ≤ 1 / 4 := by nlinarith
  have hsquare := pow_le_pow_left₀ hrho.le hrhoQuarter 2
  have hmulSquare := pow_le_pow_left₀ (mul_nonneg hrho.le hC.le) hmulQuarter 2
  have hproduct := mul_le_mul hsquare hmulSquare
    (sq_nonneg (rho * C)) (by norm_num : (0 : ℝ) ≤ (1 / 4) ^ 2)
  refine ⟨hrho, by linarith, ?_⟩
  change rho ^ 4 * (3 * C ^ 2) ≤ 1
  nlinarith [hproduct]

theorem mul_four_le_mul_four {a b c d A B C D : ℝ}
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) :
    a * b * c * d ≤ A * B * C * D :=
  mul_le_mul
    (mul_le_mul (mul_le_mul ha hb hb0 hA0) hc hc0 (mul_nonneg hA0 hB0))
    hd hd0 (mul_nonneg (mul_nonneg hA0 hB0) hC0)

theorem quarter_bounds_of_two_million_mul_le {Δ Λ : ℝ} (hΔ : 1 ≤ Δ) (hΛ : 0 < Λ) (h : Δ * Λ * 2000000 ≤ 1 / 100) :
    Λ * 102 ≤ 1 / 4 ∧ Λ * (10 ^ 6 * Δ) ≤ 1 / 4 ∧ Λ * (10 * Δ) ≤ 1 / 4 := by
  have h1 : Λ ≤ Δ * Λ := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end DifferentialGeometry.Analysis.Calculus

end
