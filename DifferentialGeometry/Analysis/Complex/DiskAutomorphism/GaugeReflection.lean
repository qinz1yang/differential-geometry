module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

def discA (a : ℝ) (z : ℂ) : ℂ := (z - a) / (1 + a * z)

def discInvA (a : ℝ) (w : ℂ) : ℂ := (w + a) / (1 - a * w)

def reflA (a : ℝ) (κ z : ℂ) : ℂ := discInvA a (κ * conj (discA a z))

theorem one_add_conj_mul_div {a : ℝ} {b z : ℂ} (hz : 1 + a * z ≠ 0) (hb : 1 + a * b ≠ 0) :
    (1 + conj b * z) / (1 + a * z) =
      conj (1 + a * b) / (1 + (a : ℂ) ^ 2) * (1 + conj (discA a b) * discA a z) := by
  have ha : (1 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hcb : conj (1 + (a : ℂ) * b) = 1 + a * conj b := by
    rw [map_add, map_one, map_mul, conj_ofReal]
  have hb' : (1 + (a : ℂ) * conj b) ≠ 0 := by
    rw [← hcb]
    exact (map_ne_zero _).2 hb
  unfold discA
  rw [map_div₀, map_sub, conj_ofReal, hcb, div_mul_div_comm, one_add_div (mul_ne_zero hb' hz),
    mul_div_assoc', eq_div_iff (mul_ne_zero hb' hz), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff hz ha]
  ring

theorem discA_discInvA {a : ℝ} {u : ℂ} (hu : 1 - a * u ≠ 0) : discA a (discInvA a u) = u := by
  unfold discA discInvA
  have h : 1 + (a : ℂ) * ((u + a) / (1 - a * u)) = (1 + (a : ℂ) ^ 2) / (1 - a * u) := by
    rw [eq_div_iff hu, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hu]
    ring
  have ha : (1 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have e1 : (u + a) / (1 - a * u) - a = u * (1 + (a : ℂ) ^ 2) / (1 - a * u) := by
    rw [eq_div_iff hu, sub_mul, div_mul_cancel₀ _ hu]
    ring
  rw [e1, h, div_div_div_cancel_right₀ hu, mul_div_assoc, div_self ha, mul_one]

theorem one_add_mul_discInvA {a : ℝ} {u : ℂ} (hu : 1 - a * u ≠ 0) :
    1 + a * discInvA a u ≠ 0 := by
  unfold discInvA
  have h : 1 + (a : ℂ) * ((u + a) / (1 - a * u)) = (1 + (a : ℂ) ^ 2) / (1 - a * u) := by
    rw [eq_div_iff hu, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hu]
    ring
  have ha : (1 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  rw [h]
  exact div_ne_zero ha hu

theorem arg_conj_div_ofReal (B : ℂ) (a : ℝ) :
    (arg (conj B / (1 + (a : ℂ) ^ 2)) : Real.Angle) = -(arg B : Real.Angle) := by
  have hr : (0 : ℝ) < 1 / (1 + a ^ 2) := by positivity
  rw [div_eq_mul_inv, mul_comm, show ((1 + (a : ℂ) ^ 2))⁻¹ = ((1 / (1 + a ^ 2) : ℝ) : ℂ) by
    push_cast; ring, arg_real_mul _ hr, arg_conj_coe_angle]

theorem disk_coordinate_gauge_defect {a : ℝ} {b κ z : ℂ}
    (hw₁ : κ * conj (discA a b) = discA a b)
    (hz : 1 + a * z ≠ 0) (hb : 1 + a * b ≠ 0) (hd : 1 - a * (κ * conj (discA a z)) ≠ 0)
    (h1 : 1 + conj b * z ≠ 0) (h1' : 1 + conj b * reflA a κ z ≠ 0) :
    ((arg (1 + conj b * z) + arg (1 + conj b * reflA a κ z) -
        arg (1 + a * z) - arg (1 + a * reflA a κ z) : ℝ) : Real.Angle) =
      ((-2 * arg (1 + a * b) : ℝ) : Real.Angle) := by
  have hdz' : discA a (reflA a κ z) = κ * conj (discA a z) := discA_discInvA hd
  have hz'0 : 1 + a * reflA a κ z ≠ 0 := one_add_mul_discInvA hd
  have hB : (1 + (a : ℂ) * b) ≠ 0 := hb
  have hR := one_add_conj_mul_div hz hb
  have hR' := one_add_conj_mul_div (z := reflA a κ z) hz'0 hb
  rw [hdz'] at hR'
  have hYconj : 1 + conj (discA a b) * (κ * conj (discA a z)) =
      conj (1 + conj (discA a b) * discA a z) := by
    rw [map_add, map_one, map_mul, conj_conj, ← mul_assoc,
      mul_comm (conj (discA a b)) κ, hw₁]
  rw [hYconj] at hR'
  have ha : (1 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hY : 1 + conj (discA a b) * discA a z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hR
    exact div_ne_zero h1 hz hR
  have hcB : conj (1 + (a : ℂ) * b) / (1 + (a : ℂ) ^ 2) ≠ 0 :=
    div_ne_zero ((map_ne_zero _).2 hB) ha
  have e1 := arg_div_coe_angle h1 hz
  have e2 := arg_div_coe_angle h1' hz'0
  rw [hR, arg_mul_coe_angle hcB hY, arg_conj_div_ofReal _ a] at e1
  rw [hR', arg_mul_coe_angle hcB ((map_ne_zero _).2 hY), arg_conj_div_ofReal _ a,
    arg_conj_coe_angle] at e2
  have e1' : (((arg (1 + conj b * z) - arg (1 + a * z) : ℝ)) : Real.Angle) =
      -(arg (1 + (a : ℂ) * b) : Real.Angle) +
        (arg (1 + conj (discA a b) * discA a z) : Real.Angle) := by
    rw [Real.Angle.coe_sub]
    exact e1.symm
  have e2' : (((arg (1 + conj b * reflA a κ z) - arg (1 + a * reflA a κ z) : ℝ)) :
        Real.Angle) =
      -(arg (1 + (a : ℂ) * b) : Real.Angle) -
        (arg (1 + conj (discA a b) * discA a z) : Real.Angle) := by
    rw [Real.Angle.coe_sub]
    simpa [sub_eq_add_neg] using e2.symm
  rw [show arg (1 + conj b * z) + arg (1 + conj b * reflA a κ z) -
        arg (1 + a * z) - arg (1 + a * reflA a κ z) =
      (arg (1 + conj b * z) - arg (1 + a * z)) +
        (arg (1 + conj b * reflA a κ z) - arg (1 + a * reflA a κ z)) by ring]
  rw [Real.Angle.coe_add, e1', e2']
  rw [show (-2 * arg (1 + (a : ℂ) * b) : ℝ) =
      ((-2 : ℤ) : ℝ) * arg (1 + (a : ℂ) * b) by norm_num,
    Real.Angle.intCast_mul_eq_zsmul]
  abel

end Complex
