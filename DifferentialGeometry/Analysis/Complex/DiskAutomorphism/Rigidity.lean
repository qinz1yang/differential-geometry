module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

theorem quadratic_coeff_eq_zero_of_three_roots {α β γ : ℂ} {z : Fin 3 → ℂ}
    (hz : Function.Injective z) (h : ∀ j, α * z j ^ 2 + β * z j + γ = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h02 : z 0 - z 2 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h12 : z 1 - z 2 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have e01 : (z 0 - z 1) * (α * (z 0 + z 1) + β) = 0 := by
    linear_combination h 0 - h 1
  have e02 : (z 0 - z 2) * (α * (z 0 + z 2) + β) = 0 := by
    linear_combination h 0 - h 2
  have s01 := (mul_eq_zero.mp e01).resolve_left h01
  have s02 := (mul_eq_zero.mp e02).resolve_left h02
  have hα : α = 0 := by
    have e : (z 1 - z 2) * α = 0 := by linear_combination s01 - s02
    exact (mul_eq_zero.mp e).resolve_left h12
  have hβ : β = 0 := by
    have e := s01
    rw [hα, zero_mul, zero_add] at e
    exact e
  refine ⟨hα, hβ, ?_⟩
  have e := h 0
  rw [hα, hβ, zero_mul, zero_mul, zero_add, zero_add] at e
  exact e

theorem diskMoebius_fixed_quadratic {a c z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1)
    (hfix : c * diskMoebius a z = z) :
    conj a * z ^ 2 + (c - 1) * z + -(c * a) = 0 := by
  have hden := diskMoebius_denominator_ne_zero ha hz.le
  change c * ((z - a) / (1 - conj a * z)) = z at hfix
  rw [← mul_div_assoc, div_eq_iff hden] at hfix
  linear_combination hfix

theorem diskMoebius_conj_fixed_quadratic {a c z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1)
    (hfix : c * diskMoebius a (conj z) = z) :
    z ^ 2 + (c * a - conj a) * z + -c = 0 := by
  have hz' : ‖conj z‖ = 1 := by rw [Complex.norm_conj, hz]
  have hden := diskMoebius_denominator_ne_zero ha hz'.le
  have hzz : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  change c * ((conj z - a) / (1 - conj a * conj z)) = z at hfix
  rw [← mul_div_assoc, div_eq_iff hden] at hfix
  linear_combination (-z) * hfix + (c + conj a * z) * hzz

theorem scale_diskMoebius_eq_id_of_three_fixed_points {a c : ℂ}
    (ha : ‖a‖ < 1) (_hc : ‖c‖ = 1) {z : Fin 3 → ℂ} (hz : Function.Injective z)
    (hzn : ∀ j, ‖z j‖ = 1)
    (hfix : ∀ j, c * diskMoebius a (z j) = z j) : a = 0 ∧ c = 1 := by
  have hq := quadratic_coeff_eq_zero_of_three_roots
    (α := conj a) (β := c - 1) (γ := -(c * a)) hz
    (fun j => diskMoebius_fixed_quadratic ha (hzn j) (hfix j))
  have ha0 : a = 0 := by simpa using congrArg conj hq.1
  exact ⟨ha0, sub_eq_zero.mp hq.2.1⟩

theorem not_forall_scale_diskMoebius_conj_eq_of_three_fixed_points {a c : ℂ}
    (ha : ‖a‖ < 1) (_hc : ‖c‖ = 1) {z : Fin 3 → ℂ} (hz : Function.Injective z)
    (hzn : ∀ j, ‖z j‖ = 1) :
    ¬ ∀ j, c * diskMoebius a (conj (z j)) = z j := by
  intro hfix
  have hq := quadratic_coeff_eq_zero_of_three_roots
    (α := 1) (β := c * a - conj a) (γ := -c) hz
    (fun j => by
      simpa only [one_mul] using diskMoebius_conj_fixed_quadratic ha (hzn j) (hfix j))
  exact one_ne_zero hq.1

end Complex

end
