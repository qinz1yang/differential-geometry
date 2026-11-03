module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

namespace Matrix

open scoped BigOperators

theorem abs_entry_le_of_posSemidef_quadraticForm_le
    {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {C : ℝ} (hA : A.PosSemidef)
    (hquad : ∀ ξ : n → ℝ,
      (∑ i, ∑ j, A i j * ξ i * ξ j) ≤ C * ∑ i, ξ i ^ 2) :
    ∀ i j, |A i j| ≤ C := by
  classical
  have hdiag_nonneg (k : n) : 0 ≤ A k k := hA.diag_nonneg
  have hdiag_le (k : n) : A k k ≤ C := by
    simpa [Pi.single_apply] using hquad (Pi.single k (1 : ℝ))
  intro i j
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg (hdiag_nonneg i)]
    exact hdiag_le i
  have hsymm : A j i = A i j := by
    simpa using hA.isHermitian.apply i j
  let ei : n → ℝ := Pi.single i (1 : ℝ)
  let ej : n → ℝ := Pi.single j (1 : ℝ)
  have hei_sq : ∑ p : n, ei p ^ 2 = 1 := by
    simp [ei, Pi.single_apply]
  have hej_sq : ∑ p : n, ej p ^ 2 = 1 := by
    simp [ej, Pi.single_apply]
  have hcross : ∑ p : n, ei p * ej p = 0 := by
    rw [Finset.sum_eq_single i]
    · simp [ei, ej, hij]
    · intro p _ hpi
      simp [ei, hpi]
    · simp
  have hcross_two : ∑ p : n, 2 * ei p * ej p = 0 := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hcross, mul_zero]
  have hplus_norm : ∑ p : n, (ei p + ej p) ^ 2 = 2 := by
    simp_rw [add_sq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hei_sq, hej_sq]
    rw [hcross_two]
    ring
  have hminus_norm : ∑ p : n, (ei p - ej p) ^ 2 = 2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hei_sq, hej_sq]
    rw [hcross_two]
    ring
  have hplus_eval :
      (∑ p : n, ∑ q : n, A p q * (ei p + ej p) * (ei q + ej q)) =
        A i i + A i j + A j i + A j j := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    simp [ei, ej, Pi.single_apply]
    ring
  have hminus_eval :
      (∑ p : n, ∑ q : n, A p q * (ei p - ej p) * (ei q - ej q)) =
        A i i - A i j - A j i + A j j := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp [ei, ej, Pi.single_apply]
    ring
  by_cases hentry : 0 ≤ A i j
  · have hplus := hquad (ei + ej)
    change (∑ p : n, ∑ q : n, A p q * (ei p + ej p) * (ei q + ej q)) ≤
      C * ∑ p : n, (ei p + ej p) ^ 2 at hplus
    rw [hplus_eval, hplus_norm, hsymm] at hplus
    rw [abs_of_nonneg hentry]
    nlinarith [hdiag_nonneg i, hdiag_nonneg j]
  · have hminus := hquad (ei - ej)
    change (∑ p : n, ∑ q : n, A p q * (ei p - ej p) * (ei q - ej q)) ≤
      C * ∑ p : n, (ei p - ej p) ^ 2 at hminus
    rw [hminus_eval, hminus_norm, hsymm] at hminus
    rw [abs_of_neg (lt_of_not_ge hentry)]
    nlinarith [hdiag_nonneg i, hdiag_nonneg j]

end Matrix
