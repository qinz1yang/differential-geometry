module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.LinearAlgebra.Matrix.ScalarInverse

@[expose] public section

noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sqrt_det_sq_smul (G : Matrix ι ι ℝ) (r : ℝ) :
    Real.sqrt ((r ^ 2 • G).det) =
      |r| ^ Fintype.card ι * Real.sqrt G.det := by
  have hpow : (r ^ 2) ^ Fintype.card ι = (r ^ Fintype.card ι) ^ 2 := by
    simp only [← pow_mul, Nat.mul_comm]
  rw [Matrix.det_smul, hpow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_pow]

theorem sqrt_det_sq_smul_of_nonneg (G : Matrix ι ι ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt ((r ^ 2 • G).det) =
      r ^ Fintype.card ι * Real.sqrt G.det := by
  rw [sqrt_det_sq_smul, abs_of_nonneg hr]

theorem sqrt_det_mul_inv_sq_smul (G : Matrix ι ι ℝ) (r : ℝ) (i j : ι) :
    Real.sqrt ((r ^ 2 • G).det) * ((r ^ 2 • G)⁻¹) i j =
      (|r| ^ Fintype.card ι / r ^ 2) * (Real.sqrt G.det * G⁻¹ i j) := by
  rw [sqrt_det_sq_smul, inv_smul_field]
  change (|r| ^ Fintype.card ι * Real.sqrt G.det) * ((r ^ 2)⁻¹ * G⁻¹ i j) = _
  simp only [div_eq_mul_inv]
  ring

theorem sqrt_det_mul_inv_sq_smul_of_nonneg (G : Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r) (i j : ι) :
    Real.sqrt ((r ^ 2 • G).det) * ((r ^ 2 • G)⁻¹) i j =
      (r ^ Fintype.card ι / r ^ 2) * (Real.sqrt G.det * G⁻¹ i j) := by
  rw [sqrt_det_mul_inv_sq_smul, abs_of_nonneg hr]

theorem sqrt_det_eq_abs_det_mul_sqrt_det_of_mul_transpose {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Q H L : Matrix ι ι ℝ)
    (hH : H = L.transpose * Q * L) :
    Real.sqrt H.det = |L.det| * Real.sqrt Q.det := by
  rw [hH, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show L.det * Q.det * L.det = L.det ^ 2 * Q.det by ring]
  rw [Real.sqrt_mul (sq_nonneg L.det), Real.sqrt_sq_eq_abs]

end Matrix
