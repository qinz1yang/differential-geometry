module

public import Mathlib.Analysis.MeanInequalities

@[expose] public section

noncomputable section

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

end DifferentialGeometry.Analysis.Calculus

end
