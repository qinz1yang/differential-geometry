module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.TensorField.Coordinates

open scoped BigOperators

theorem abs_riemannPolynomial_sub_le
    {ι : Type*} [Fintype ι]
    (f f' : ι → ι → ι → ℝ) (df df' : ι → ι → ι → ι → ℝ)
    {L Mg Cd J : ℝ} (hL : 0 ≤ L) (hMg : 0 ≤ Mg) (hJ : 0 ≤ J)
    (hL' : ∀ a b c, |f a b c - f' a b c| ≤ L * J)
    (hf : ∀ a b c, |f a b c| ≤ Mg) (hf' : ∀ a b c, |f' a b c| ≤ Mg)
    (hd : ∀ d a b c, |df d a b c - df' d a b c| ≤ Cd * J) (i j k l : ι) :
    |(df j i k l - df k i j l + ∑ m, (f j m l * f i k m - f k m l * f i j m)) -
      (df' j i k l - df' k i j l + ∑ m, (f' j m l * f' i k m - f' k m l * f' i j m))| ≤
      (2 * Cd + 4 * (Fintype.card ι : ℝ) * L * Mg) * J := by
  classical
  have hprod {a b c d : ℝ} (hac : |a - c| ≤ L * J) (hbd : |b - d| ≤ L * J)
      (hb : |b| ≤ Mg) (hc : |c| ≤ Mg) :
      |a * b - c * d| ≤ (2 * L * Mg) * J := by
    have hsplit : a * b - c * d = (a - c) * b + c * (b - d) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add
      (mul_le_mul hac hb (abs_nonneg _) (mul_nonneg hL hJ))
      (mul_le_mul hc hbd (abs_nonneg _) hMg)).trans_eq (by ring)
  have hfour (a b c d : ℝ) : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
    have heq : (a - b) - (c - d) = (a - c) + -(b - d) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hsum : |(∑ m, (f j m l * f i k m - f k m l * f i j m)) -
      ∑ m, (f' j m l * f' i k m - f' k m l * f' i j m)| ≤
      (4 * (Fintype.card ι : ℝ) * L * Mg) * J := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ m ∈ (Finset.univ : Finset ι),
        |(f j m l * f i k m - f k m l * f i j m) -
          (f' j m l * f' i k m - f' k m l * f' i j m)| ≤ (4 * L * Mg) * J := by
      intro m _
      exact (hfour _ _ _ _).trans <| (add_le_add
        (hprod (hL' j m l) (hL' i k m) (hf i k m) (hf' j m l))
        (hprod (hL' k m l) (hL' i j m) (hf i j m) (hf' k m l))).trans_eq (by ring)
    refine (Finset.sum_le_sum hstep).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have heq (a b c d e g : ℝ) : (a - b + e) - (c - d + g) =
      ((a - b) - (c - d)) + (e - g) := by ring
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add
    ((hfour _ _ _ _).trans (add_le_add (hd j i k l) (hd k i j l))) hsum)).trans_eq (by ring)

end DifferentialGeometry.Geometry.TensorField.Coordinates
