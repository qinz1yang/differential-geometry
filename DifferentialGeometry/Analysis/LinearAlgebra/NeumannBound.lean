module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis

open scoped BigOperators

theorem abs_le_two_mul_sum_of_row_sum_le_half {ι : Type*} [Fintype ι]
    {α β : ι → ℝ} {D : ι → ι → ℝ}
    (hsplit : ∀ l, α l = β l + ∑ m, α m * D m l)
    (hD : ∑ m, ∑ l, |D m l| ≤ (1 / 2 : ℝ)) (k : ι) :
    |α k| ≤ 2 * ∑ l, |β l| := by
  classical
  set Phi : ℝ := ∑ l, |β l| with hPhi
  have hPhi0 : 0 ≤ Phi := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set n : ℝ := ∑ l, α l * α l with hn
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  set q : ℝ := Real.sqrt n with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = n := Real.mul_self_sqrt hn0
  have habs : ∀ l, |α l| ≤ q := by
    intro l
    have hle : α l * α l ≤ n := by
      rw [hn]
      exact Finset.single_le_sum (f := fun m => α m * α m)
        (fun m _ => mul_self_nonneg _) (Finset.mem_univ l)
    have h2 : |α l| * |α l| ≤ n := by
      rw [abs_mul_abs_self]
      exact hle
    nlinarith [abs_nonneg (α l), hq0, hqq]
  have hkey : n = (∑ l, α l * β l) + ∑ l, ∑ m, α l * (α m * D m l) := by
    rw [hn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc α l * α l = α l * (β l + ∑ m, α m * D m l) := by
          rw [← hsplit l]
      _ = α l * β l + ∑ m, α l * (α m * D m l) := by
          rw [mul_add, Finset.mul_sum]
  have hb1 : |∑ l, α l * β l| ≤ q * Phi := by
    calc |∑ l, α l * β l| ≤ ∑ l, |α l * β l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, q * |β l| := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (habs l) (abs_nonneg _)
      _ = q * Phi := by rw [hPhi, Finset.mul_sum]
  have hb2 : |∑ l, ∑ m, α l * (α m * D m l)| ≤ n * (1 / 2) := by
    have hstep : |∑ l, ∑ m, α l * (α m * D m l)| ≤
        ∑ l, ∑ m, n * |D m l| := by
      calc |∑ l, ∑ m, α l * (α m * D m l)|
          ≤ ∑ l, |∑ m, α l * (α m * D m l)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, ∑ m, n * |D m l| := by
            refine Finset.sum_le_sum fun l _ => ?_
            calc |∑ m, α l * (α m * D m l)|
                ≤ ∑ m, |α l * (α m * D m l)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m, n * |D m l| := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  rw [abs_mul, abs_mul]
                  have hpos : 0 ≤ |α m| * |D m l| :=
                    mul_nonneg (abs_nonneg _) (abs_nonneg _)
                  have hm : |α m| * |D m l| ≤ q * |D m l| :=
                    mul_le_mul_of_nonneg_right (habs m) (abs_nonneg _)
                  calc |α l| * (|α m| * |D m l|)
                      ≤ q * (|α m| * |D m l|) :=
                        mul_le_mul_of_nonneg_right (habs l) hpos
                    _ ≤ q * (q * |D m l|) := mul_le_mul_of_nonneg_left hm hq0
                    _ = n * |D m l| := by rw [← mul_assoc, hqq]
    have hsum : (∑ l, ∑ m, n * |D m l|) = n * ∑ m, ∑ l, |D m l| := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    refine hstep.trans ?_
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hD hn0
  have hfinal : n ≤ q * Phi + n * (1 / 2) := by
    have h := abs_le.mp hb1
    have h' := abs_le.mp hb2
    rw [hkey]
    linarith [h.2, h'.2]
  have hqle : q ≤ 2 * Phi := by
    rcases eq_or_lt_of_le hq0 with hz | hpos
    · nlinarith [hPhi0]
    · nlinarith [hqq, hpos]
  exact (habs k).trans hqle

end DifferentialGeometry.Analysis
