module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace Finset

theorem weighted_sq_le_card_mul_sum {ι : Type*} (S : Finset ι)
    {ρ q : ι → ℝ} {a v C : ℝ}
    (hsum : ∑ i ∈ S, ρ i = 1) (ha : a ≤ 1) (hv : 0 ≤ v)
    (h : ∀ i ∈ S, ρ i ^ 2 * v ≤ C * q i) :
    a * v ≤ (S.card : ℝ) * C * ∑ i ∈ S, q i := by
  classical
  have h_one : (1 : ℝ) ≤ (S.card : ℝ) * ∑ i ∈ S, (ρ i) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) ρ
  calc a * v
      ≤ v := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hv
    _ ≤ ((S.card : ℝ) * ∑ i ∈ S, (ρ i) ^ 2) * v := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h_one hv
    _ = (S.card : ℝ) * ∑ i ∈ S, (ρ i) ^ 2 * v := by
      rw [mul_assoc, Finset.sum_mul]
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, C * q i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)
    _ = (S.card : ℝ) * C * ∑ i ∈ S, q i := by
      rw [← Finset.mul_sum, ← mul_assoc]

end Finset
