module

public import DifferentialGeometry.Analysis.Integration.LipschitzIntegralBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem le_of_arclength_lipschitz_integral_bound {u v : ℝ → ℝ} {x₀ K ell lam : ℝ}
    (hK : 0 < K) (hell : 0 < ell)
    (hucont : ContinuousOn u (Icc x₀ (x₀ + 1)))
    (hvcont : ContinuousOn v (Icc x₀ (x₀ + 1)))
    (hvnn : ∀ x ∈ Icc x₀ (x₀ + 1), 0 ≤ v x)
    (hunonneg : ∀ x ∈ Icc x₀ (x₀ + 1), 0 ≤ u x)
    (hslope : ∀ x, x₀ ≤ x → x ≤ x₀ + 1 →
      |u x - u x₀| ≤ K * ∫ z in x₀..x, v z)
    (hmass : (∫ z in x₀..(x₀ + 1), u z * v z) = lam)
    (hL : ell ≤ ∫ z in x₀..(x₀ + 1), v z) :
    u x₀ ≤ 2 * lam / ell + 2 * Real.sqrt (K * lam) := by
  have hslope' : ∀ x ∈ Icc x₀ (x₀ + 1),
      u x₀ - K * ∫ z in x₀..x, v z ≤ u x := by
    intro x hx
    have h := hslope x hx.1 hx.2
    have hneg := neg_le_abs (u x - u x₀)
    linarith
  exact DifferentialGeometry.Analysis.le_of_sub_le_integral_mul
    (u := u) (v := v) (a := x₀) (b := x₀ + 1) (K := K) (ell := ell) (lam := lam)
    (by linarith) hK hell hucont hvcont hvnn hunonneg hslope' hmass hL

theorem le_of_lipschitz_integral_bound {u : ℝ → ℝ} {L K lam : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hcont : ContinuousOn u (Icc (0 : ℝ) L))
    (hnonneg : ∀ s ∈ Icc (0 : ℝ) L, 0 ≤ u s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) L, u 0 - K * s ≤ u s)
    (hint : (∫ s in (0 : ℝ)..L, u s) = lam) :
    u 0 ≤ 2 * lam / L + 2 * Real.sqrt (K * lam) := by
  have hslope : ∀ x ∈ Icc (0 : ℝ) L, u 0 - K * ∫ z in (0 : ℝ)..x, (1 : ℝ) ≤ u x := by
    intro x hx
    have hInt : (∫ z in (0 : ℝ)..x, (1 : ℝ)) = x := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [hInt]
    exact hlip x hx
  have hmass : (∫ z in (0 : ℝ)..L, u z * (1 : ℝ)) = lam := by
    simpa only [mul_one] using hint
  have hlen : L ≤ ∫ z in (0 : ℝ)..L, (1 : ℝ) := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    nlinarith
  exact DifferentialGeometry.Analysis.le_of_sub_le_integral_mul
    (u := u) (v := fun _ => (1 : ℝ)) (a := 0) (b := L) (K := K) (ell := L) (lam := lam)
    hL hK hL hcont continuousOn_const (fun _ _ => zero_le_one) hnonneg hslope hmass hlen

end DifferentialGeometry.Analysis
