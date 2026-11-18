module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_exp_pinching_mul_inv_le_two
    {α : Type*} {l : Filter α} {Phi : ℝ → ℝ} {R : α → ℝ}
    (hPhi : Tendsto (fun s : ℝ => Phi s / s) atTop (𝓝 0))
    (hR : Tendsto R l atTop) {K theta : ℝ} (hK : 0 ≤ K) (htheta : 0 < theta) :
    ∀ᶠ x in l, Real.exp (3 * Phi (9 * (K * R x)) * (theta / R x)) ≤ 2 := by
  have hlim : Tendsto (fun x => 3 * Phi (9 * (K * R x)) * (theta / R x)) l (𝓝 0) := by
    rcases eq_or_lt_of_le hK with hK0 | hKpos
    · subst K
      have h0 : Tendsto (fun x => theta / R x) l (𝓝 0) := by
        simpa only [Pi.inv_apply, div_eq_mul_inv, mul_zero] using hR.inv_tendsto_atTop.const_mul theta
      simpa only [zero_mul, mul_zero, mul_assoc] using h0.const_mul (3 * Phi 0)
    · have hKR : Tendsto (fun x => 9 * (K * R x)) l atTop := by
        simpa only [mul_assoc] using hR.const_mul_atTop (mul_pos (by norm_num) hKpos)
      have hq : Tendsto (fun x => Phi (9 * (K * R x)) / (9 * (K * R x))) l (𝓝 0) :=
        hPhi.comp hKR
      have hEq : (fun x => 3 * Phi (9 * (K * R x)) * (theta / R x)) =ᶠ[l]
          fun x => (3 * (9 * K * theta)) *
            (Phi (9 * (K * R x)) / (9 * (K * R x))) := by
        filter_upwards [hR.eventually_gt_atTop 0] with x hx
        have hKRx : K * R x ≠ 0 := (mul_pos hKpos hx).ne'
        field_simp
      have hmain : Tendsto
          (fun x => (3 * (9 * K * theta)) *
            (Phi (9 * (K * R x)) / (9 * (K * R x)))) l (𝓝 0) := by
        simpa using hq.const_mul (3 * (9 * K * theta))
      exact Tendsto.congr' hEq.symm hmain
  have hexp : Tendsto (fun x => Real.exp (3 * Phi (9 * (K * R x)) * (theta / R x)))
      l (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hlim
    change Tendsto (fun x => Real.exp (3 * Phi (9 * (K * R x)) * (theta / R x)))
      l (𝓝 (Real.exp 0)) at h
    simpa only [Real.exp_zero] using h
  filter_upwards [hexp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx
  exact le_of_lt hx

theorem exp_mul_one_sub_le_one (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 0 < Real.exp x := Real.exp_pos x
  nlinarith

theorem exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem exists_activation_ge (v : ℝ) : ∃ j : ℕ, v ≤ (5 / 6 : ℝ) * 3 ^ j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (y := (3 : ℝ)) (v * 6 / 5) (by norm_num)
  refine ⟨j, ?_⟩
  have h := mul_lt_mul_of_pos_left hj (by norm_num : (0 : ℝ) < 5 / 6)
  nlinarith

theorem exists_lt_levelRep (A : ℝ) : ∃ m : ℕ, A < 12 * 3 ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A / 12) (by norm_num : (1 : ℝ) < 3)
  exact ⟨m, by linarith⟩

theorem one_third_le_integral_sinh_sq : (1 / 3 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by
  have hpow : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by
    rw [integral_pow]
    norm_num
  rw [← hpow]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · exact (continuous_pow 2).intervalIntegrable 0 1
  · exact (Real.continuous_sinh.pow 2).intervalIntegrable 0 1
  · intro t ht
    exact pow_le_pow_left₀ ht.1 (Real.self_le_sinh_iff.mpr ht.1) 2

end DifferentialGeometry.Analysis
