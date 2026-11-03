module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

theorem exists_pos_forall_mul_pow_le {i : Type*} [Finite i]
    (a : i → ℝ) (n : i → ℕ) (c : i → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hn : ∀ j, 0 < n j) (hc : ∀ j, 0 < c j) :
    ∃ x : ℝ, 0 < x ∧ ∀ j, a j * x ^ n j ≤ c j := by
  classical
  by_cases hne : Nonempty i
  · let s : Finset i := by
      letI : Fintype i := Fintype.ofFinite i
      exact Finset.univ
    have hS : s.Nonempty := ⟨hne.some, by simp [s]⟩
    let B0 : ℝ := s.inf' hS fun j => c j / (a j + 1)
    let B : ℝ := min 1 B0
    let N : ℕ := ∑ j ∈ s, n j
    let x : ℝ := B ^ N
    have hB0pos : 0 < B0 := by
      dsimp only [B0]
      rw [Finset.lt_inf'_iff hS]
      intro j _
      exact div_pos (hc j) (by linarith [ha j])
    have hBpos : 0 < B := lt_min one_pos hB0pos
    have hBleOne : B ≤ 1 := min_le_left _ _
    have hBleRatio : ∀ j, B ≤ c j / (a j + 1) := fun j =>
      (min_le_right _ _).trans (by
        dsimp only [B0]
        exact Finset.inf'_le _ (by simp [s]))
    have hNpos : 0 < N := by
      dsimp only [N]
      exact Finset.sum_pos (fun j _ => hn j) hS
    have hNone : 1 ≤ N := Nat.succ_le_of_lt hNpos
    refine ⟨x, pow_pos hBpos N, ?_⟩
    intro j
    have hden : 0 < a j + 1 := by linarith [ha j]
    have hNnj : 1 ≤ N * n j := by
      have h := Nat.mul_le_mul hNone (hn j)
      simpa using h
    have hxpow : x ^ n j ≤ c j / (a j + 1) := by
      calc x ^ n j = B ^ (N * n j) := by
            dsimp only [x]
            rw [pow_mul]
        _ ≤ B := pow_le_of_le_one hBpos.le hBleOne (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hNnj))
        _ ≤ c j / (a j + 1) := hBleRatio j
    calc a j * x ^ n j ≤ a j * (c j / (a j + 1)) :=
          mul_le_mul_of_nonneg_left hxpow (ha j)
      _ = a j * c j / (a j + 1) := by rw [mul_div_assoc']
      _ ≤ c j := by
          rw [div_le_iff₀ hden]
          nlinarith [ha j, (hc j).le]
  · refine ⟨1, one_pos, ?_⟩
    intro j
    exact (hne ⟨j⟩).elim

end DifferentialGeometry.Analysis.Order
