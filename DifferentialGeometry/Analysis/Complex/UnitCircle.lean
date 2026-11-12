module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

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

end Complex
