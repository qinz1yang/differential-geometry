module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped ComplexConjugate

noncomputable section

namespace Complex

protected def unitOfNe (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖⁻¹ : ℝ) • z, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)⟩

protected def unitOf (z : ℂ) : Circle := if hz : z = 0 then 1 else Complex.unitOfNe z hz

private theorem coe_unitOf {z : ℂ} (hz : z ≠ 0) :
    (Complex.unitOf z : ℂ) = (‖z‖⁻¹ : ℝ) • z := by
  simp only [Complex.unitOf, hz, ↓reduceDIte]
  rfl

private theorem norm_smul_unitOf (z : ℂ) : (‖z‖ : ℝ) • (Complex.unitOf z : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [coe_unitOf hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

private theorem unitOf_smul {r : ℝ} (hr : 0 < r) (v : Circle) : Complex.unitOf (r • (v : ℂ)) = v := by
  have hne : r • (v : ℂ) ≠ 0 := smul_ne_zero hr.ne' (Circle.coe_ne_zero v)
  apply Circle.ext
  rw [coe_unitOf hne, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

theorem unitOf_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Complex.unitOf (a * b) = Complex.unitOf a * Complex.unitOf b := by
  have h : a * b = (‖a‖ * ‖b‖) • ((Complex.unitOf a * Complex.unitOf b : Circle) : ℂ) := by
    rw [Circle.coe_mul, ← smul_mul_smul_comm, norm_smul_unitOf, norm_smul_unitOf]
  rw [h, unitOf_smul (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))]

theorem unitOf_one : Complex.unitOf (1 : ℂ) = 1 := by
  simpa using unitOf_smul (r := 1) one_pos (1 : Circle)

theorem unitOf_circle (μ : Circle) : Complex.unitOf (μ : ℂ) = μ := by
  have h := unitOf_smul (r := 1) one_pos μ
  rwa [one_smul] at h

theorem unitOf_pow {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    Complex.unitOf (a ^ n) = Complex.unitOf a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, unitOf_one]
  | succ n ih => rw [pow_succ, unitOf_mul (pow_ne_zero n ha) ha, ih, pow_succ]

theorem unitOf_inv {a : ℂ} (ha : a ≠ 0) : Complex.unitOf a⁻¹ = (Complex.unitOf a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← unitOf_mul (inv_ne_zero ha) ha, inv_mul_cancel₀ ha, unitOf_one]

theorem unitOf_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Complex.unitOf (a / b) = Complex.unitOf a * (Complex.unitOf b)⁻¹ := by
  rw [div_eq_mul_inv, unitOf_mul ha (inv_ne_zero hb), unitOf_inv hb]

theorem norm_mul_unitOf (z : ℂ) : ((‖z‖ : ℝ) : ℂ) * (Complex.unitOf z : ℂ) = z := by
  rw [← Complex.real_smul]
  exact norm_smul_unitOf z

theorem conj_div_norm_eq_unitOf_inv {η : ℂ} (hη : η ≠ 0) :
    conj η / (‖η‖ : ℂ) = (((Complex.unitOf η)⁻¹ : Circle) : ℂ) := by
  rw [Circle.coe_inv_eq_conj]
  have h := norm_mul_unitOf η
  have hn : ((‖η‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hη).ne'
  calc conj η / ((‖η‖ : ℝ) : ℂ) =
        conj (((‖η‖ : ℝ) : ℂ) * (Complex.unitOf η : ℂ)) / ((‖η‖ : ℝ) : ℂ) := by rw [h]
    _ = conj (Complex.unitOf η : ℂ) := by
      rw [map_mul, Complex.conj_ofReal]
      field_simp

theorem unitOf_conj_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    Complex.unitOf (conj w) = (Complex.unitOf w)⁻¹ := by
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj, coe_unitOf hw, coe_unitOf ((map_ne_zero _).mpr hw)]
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.norm_conj]

theorem unitOf_conj (w : ℂ) : Complex.unitOf (conj w) = (Complex.unitOf w)⁻¹ := by
  by_cases hw : w = 0
  · simp [hw, Complex.unitOf]
  apply Circle.ext
  rw [coe_unitOf (by simpa using hw), Circle.coe_inv_eq_conj, coe_unitOf hw]
  simp [Complex.real_smul]

theorem unitOf_circle_mul (u : Circle) {w : ℂ} (hw : w ≠ 0) :
    Complex.unitOf ((u : ℂ) * w) = u * Complex.unitOf w := by
  apply Circle.ext
  rw [Circle.coe_mul, coe_unitOf (mul_ne_zero (Circle.coe_ne_zero u) hw), coe_unitOf hw]
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.real_smul, Complex.real_smul]
  ring

theorem unitOf_eq_exp_arg {w : ℂ} (hw : w ≠ 0) :
    Complex.unitOf w = Circle.exp (Complex.arg w) := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  conv_lhs => rw [← h]
  rw [← Circle.coe_exp, ← Complex.real_smul]
  exact unitOf_smul (norm_pos_iff.mpr hw) _

theorem unitOf_zpow_eq_exp_arg {w : ℂ} (hw : w ≠ 0) (n : ℤ) :
    Complex.unitOf w ^ n = Circle.exp (n * Complex.arg w) := by
  rw [show Complex.unitOf w = Circle.exp (Complex.arg w) from Complex.unitOf_eq_exp_arg hw,
    Circle.exp_intCast_mul]

theorem norm_ofReal_mul_exp (S θ : ℝ) (hS : 0 ≤ S) : ‖(S : ℂ) * exp ((θ : ℂ) * I)‖ = S := by
  rw [norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hS]

theorem im_ofReal_mul_exp_nonneg {S θ : ℝ} (hS : 0 ≤ S) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    0 ≤ ((S : ℂ) * exp ((θ : ℂ) * I)).im := by
  rw [im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hS (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)

end Complex

namespace Circle

theorem coe_mul_conj (w : Circle) : (w : ℂ) * conj (w : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

end Circle
