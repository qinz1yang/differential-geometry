module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace Matrix

theorem sum_sq_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (c : κ → ℝ) {K : ℝ} (hA : ∀ i j, |A i j| ≤ K) :
    ∑ i, (∑ j, A i j * c j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * K ^ 2 *
        ∑ j, (c j) ^ 2 := by
  classical
  by_cases hι : Nonempty ι
  · by_cases hκ : Nonempty κ
    · let i0 := Classical.choice hι
      let j0 := Classical.choice hκ
      have hK : 0 ≤ K := (abs_nonneg (A i0 j0)).trans (hA i0 j0)
      have hAsq : ∀ i j, A i j ^ 2 ≤ K ^ 2 := by
        intro i j
        have h := (sq_le_sq₀ (abs_nonneg (A i j)) hK).2 (hA i j)
        simpa [sq_abs] using h
      have hrow : ∀ i, (∑ j, A i j * c j) ^ 2 ≤
          (Fintype.card κ : ℝ) * K ^ 2 * ∑ j, (c j) ^ 2 := by
        intro i
        have hsumAsq : ∑ j, A i j ^ 2 ≤
            (Fintype.card κ : ℝ) * K ^ 2 := by
          calc ∑ j, A i j ^ 2 ≤ ∑ _ : κ, K ^ 2 :=
                Finset.sum_le_sum (fun j _ => hAsq i j)
            _ = (Fintype.card κ : ℝ) * K ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset κ) (fun j => A i j) c
        have hcs' : (∑ j, A i j * c j) ^ 2 ≤
            (∑ j, A i j ^ 2) * ∑ j, (c j) ^ 2 := by
          simpa using hcs
        exact hcs'.trans (mul_le_mul_of_nonneg_right hsumAsq
          (Finset.sum_nonneg (fun j _ => sq_nonneg (c j))))
      calc ∑ i, (∑ j, A i j * c j) ^ 2
          ≤ ∑ _ : ι, (Fintype.card κ : ℝ) * K ^ 2 * ∑ j, (c j) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hrow i)
        _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * K ^ 2 *
              ∑ j, (c j) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    · have hκe : IsEmpty κ := not_nonempty_iff.mp hκ
      simp
  · have hιe : IsEmpty ι := not_nonempty_iff.mp hι
    simp


end Matrix
