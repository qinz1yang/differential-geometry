module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Matrix

open scoped BigOperators

theorem frobenius_norm_inv_le_of_quadratic_lower_bound {iota : Type*} [Fintype iota]
    [DecidableEq iota] (G : Matrix iota iota ℝ) (hG : G.PosDef) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : iota → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.mulVec v)) :
    Real.sqrt (∑ i, ∑ j, (G⁻¹ i j) ^ 2) ≤ Real.sqrt (Fintype.card iota) / c := by
  classical
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hG.det_pos)
  have hcol : ∀ l : iota,
      ((fun e => G⁻¹ e l) ⬝ᵥ (fun e => G⁻¹ e l)) ≤ (1 / c) ^ 2 := by
    intro l
    set w : iota → ℝ := fun e => G⁻¹ e l with hw
    have hGw : G.mulVec w = Pi.single l 1 := by
      have h1 : w = G⁻¹.mulVec (Pi.single l 1) := by
        funext e
        simp [hw, Matrix.mulVec_single]
      rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hq := h w
    rw [hGw, show w ⬝ᵥ Pi.single l 1 = w l from by
      simp [dotProduct, Pi.single_apply]] at hq
    have hself : (w l) ^ 2 ≤ w ⬝ᵥ w := by
      have hle := Finset.single_le_sum (f := fun e => w e * w e)
        (fun e _ => mul_self_nonneg _) (Finset.mem_univ l)
      simpa [dotProduct, sq] using hle
    have hS0 : (0 : ℝ) ≤ w ⬝ᵥ w :=
      Finset.sum_nonneg fun e _ => mul_self_nonneg _
    have h1 : (c * (w ⬝ᵥ w)) * (c * (w ⬝ᵥ w)) ≤ (w l) * (w l) :=
      mul_self_le_mul_self (mul_nonneg hc.le hS0) hq
    have h3 : c ^ 2 * (w ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w := by nlinarith [h1, hself]
    rcases hS0.lt_or_eq with hSpos | hS0'
    · rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      nlinarith [h3, hSpos]
    · rw [← hS0']
      positivity
  have hsq : (∑ i, ∑ j, (G⁻¹ i j) ^ 2) ≤
      (Real.sqrt (Fintype.card iota) / c) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_comm]
    calc (∑ l : iota, ∑ e : iota, (G⁻¹ e l) ^ 2)
        ≤ ∑ _l : iota, (1 / c) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have := hcol l
          simpa [dotProduct, sq] using this
      _ = (Fintype.card iota : ℝ) * (1 / c) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card iota : ℝ) / c ^ 2 := by ring
  calc Real.sqrt (∑ i, ∑ j, (G⁻¹ i j) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (Fintype.card iota) / c) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card iota) / c := Real.sqrt_sq
        (div_nonneg (Real.sqrt_nonneg _) hc.le)

end DifferentialGeometry.Matrix
