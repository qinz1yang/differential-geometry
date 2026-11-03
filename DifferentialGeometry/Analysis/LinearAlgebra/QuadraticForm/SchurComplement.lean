module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Tensor.QuadraticForm

open LinearMap

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def schurComplement (B : LinearMap.BilinForm ℝ (ℝ × W))
    (_hpiv : B (1, 0) (1, 0) ≠ 0) : LinearMap.BilinForm ℝ W :=
  LinearMap.mk₂ ℝ
    (fun v w => B (0, v) (0, w) -
      B (0, v) (1, 0) * B (1, 0) (0, w) / B (1, 0) (1, 0))
    (by
      intro v₁ v₂ w
      have h : ((0 : ℝ), v₁ + v₂) = ((0 : ℝ), v₁) + ((0 : ℝ), v₂) := by ext <;> simp
      rw [h]
      simp only [map_add, LinearMap.add_apply]
      ring)
    (by
      intro c v w
      have h : ((0 : ℝ), c • v) = c • ((0 : ℝ), v) := by ext <;> simp
      rw [h]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (by
      intro v w₁ w₂
      have h : ((0 : ℝ), w₁ + w₂) = ((0 : ℝ), w₁) + ((0 : ℝ), w₂) := by ext <;> simp
      rw [h]
      simp only [map_add]
      ring)
    (by
      intro c v w
      have h : ((0 : ℝ), c • w) = c • ((0 : ℝ), w) := by ext <;> simp
      rw [h]
      simp only [map_smul, smul_eq_mul]
      ring)

@[simp]
theorem schurComplement_apply (B : LinearMap.BilinForm ℝ (ℝ × W))
    (hpiv : B (1, 0) (1, 0) ≠ 0) (v w : W) :
    schurComplement B hpiv v w =
      B (0, v) (0, w) -
        B (0, v) (1, 0) * B (1, 0) (0, w) / B (1, 0) (1, 0) := by
  simp only [schurComplement, LinearMap.mk₂_apply]

theorem bilinForm_completeSquare (B : LinearMap.BilinForm ℝ (ℝ × W))
    (hsym : B.IsSymm) (hpiv : B (1, 0) (1, 0) ≠ 0) (h : ℝ) (t : W) :
    B (h, t) (h, t) =
      B (1, 0) (1, 0) * (h + B (1, 0) (0, t) / B (1, 0) (1, 0)) ^ 2 +
        B (0, t) (0, t) -
          B (0, t) (1, 0) * B (1, 0) (0, t) / B (1, 0) (1, 0) := by
  have hdecomp : (h, t) = h • (1, 0) + (0, t) := by
    ext <;> simp
  rw [hdecomp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hcross : B (0, t) (1, 0) = B (1, 0) (0, t) := hsym.eq _ _
  simp only [hcross]
  field_simp [hpiv]
  ring

theorem bilinForm_completeSquare_sign_sqrt (B : LinearMap.BilinForm ℝ (ℝ × W))
    (hsym : B.IsSymm) (hpiv : B (1, 0) (1, 0) ≠ 0) (h : ℝ) (t : W) :
    B (h, t) (h, t) =
      SignType.sign (B (1, 0) (1, 0)) *
          (Real.sqrt |B (1, 0) (1, 0)| *
            (h + B (1, 0) (0, t) / B (1, 0) (1, 0))) ^ 2 +
        B (0, t) (0, t) -
          B (0, t) (1, 0) * B (1, 0) (0, t) / B (1, 0) (1, 0) := by
  rw [bilinForm_completeSquare B hsym hpiv h t]
  congr 1
  rw [mul_pow, Real.sq_sqrt (abs_nonneg (B (1, 0) (1, 0))), ← mul_assoc, sign_mul_abs]

theorem schurComplement_separatingLeft (B : LinearMap.BilinForm ℝ (ℝ × W))
    (hpiv : B (1, 0) (1, 0) ≠ 0) (hsep : B.SeparatingLeft) :
    (schurComplement B hpiv).SeparatingLeft := by
  intro v hv
  let p : ℝ := B (1, 0) (1, 0)
  let c : ℝ := B (0, v) (1, 0)
  have hp : p ≠ 0 := hpiv
  have hvc : ∀ w : W, B (0, v) (0, w) = c * B (1, 0) (0, w) / p := by
    intro w
    have h := hv w
    simp only [schurComplement_apply] at h
    field_simp [hp] at h ⊢
    linarith
  have hz0 : B (-c / p, v) (1, 0) = 0 := by
    have hz : (-c / p, v) = (-c / p) • (1, 0) + (0, v) := by
      ext <;> simp
    rw [hz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    change (-c / p) * p + c = 0
    field_simp [hp]
    ring
  have hzt : ∀ t : W, B (-c / p, v) (0, t) = 0 := by
    intro t
    have hz : (-c / p, v) = (-c / p) • (1, 0) + (0, v) := by
      ext <;> simp
    rw [hz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hvc t]
    ring
  have hzall : ∀ y : ℝ × W, B (-c / p, v) y = 0 := by
    intro y
    rw [show y = y.1 • (1, 0) + (0, y.2) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, hz0, hzt, mul_zero, zero_add]
  have hzero : (-c / p, v) = 0 := hsep (-c / p, v) hzall
  exact Prod.ext_iff.mp hzero |>.2

end DifferentialGeometry.Tensor.QuadraticForm
