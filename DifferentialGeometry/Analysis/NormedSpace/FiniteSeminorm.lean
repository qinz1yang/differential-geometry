module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry.Analysis

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem sum_sq_seminorm_add_le
    (p : ι → V → ℝ) (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (hp_add : ∀ i x y, p i (x + y) ≤ p i x + p i y)
    (_hp_smul : ∀ i c x, p i (c • x) = |c| * p i x) (x y : V) :
    ∑ i, p i (x + y) ^ 2 ≤
      2 * (∑ i, p i x ^ 2 + ∑ i, p i y ^ 2) := by
  calc
    ∑ i, p i (x + y) ^ 2 ≤
        ∑ i, 2 * (p i x ^ 2 + p i y ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro i _
      have hxy := hp_add i x y
      have hx := hp_nonneg i x
      have hy := hp_nonneg i y
      have hsquare : p i (x + y) ^ 2 ≤ (p i x + p i y) ^ 2 :=
        pow_le_pow_left₀ (hp_nonneg i (x + y)) hxy 2
      nlinarith [sq_nonneg (p i x - p i y)]
    _ = 2 * (∑ i, p i x ^ 2 + ∑ i, p i y ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]

theorem sum_sq_seminorm_smul
    (p : ι → V → ℝ)
    (hp_smul : ∀ i c x, p i (c • x) = |c| * p i x)
    (c : ℝ) (x : V) :
    ∑ i, p i (c • x) ^ 2 = c ^ 2 * ∑ i, p i x ^ 2 := by
  calc
    ∑ i, p i (c • x) ^ 2 = ∑ i, (|c| * p i x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hp_smul i c x]
    _ = ∑ i, |c| ^ 2 * p i x ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = |c| ^ 2 * ∑ i, p i x ^ 2 := by
      rw [Finset.mul_sum]
    _ = c ^ 2 * ∑ i, p i x ^ 2 := by
      rw [sq_abs]

theorem sum_sq_seminorm_sub_le
    (p : ι → V → ℝ) (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (hp_add : ∀ i x y, p i (x + y) ≤ p i x + p i y)
    (hp_smul : ∀ i c x, p i (c • x) = |c| * p i x) (x y : V) :
    ∑ i, p i (x - y) ^ 2 ≤
      2 * (∑ i, p i x ^ 2 + ∑ i, p i y ^ 2) := by
  have hneg : ∀ i, p i (-y) = p i y := by
    intro i
    simpa using hp_smul i (-1 : ℝ) y
  have h := sum_sq_seminorm_add_le (V := V) p hp_nonneg hp_add hp_smul x (-y)
  simpa [sub_eq_add_neg, hneg] using h

theorem sum_sq_seminorm_sum_le
    (p : ι → V → ℝ) (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (hp_add : ∀ i x y, p i (x + y) ≤ p i x + p i y)
    (hp_smul : ∀ i c x, p i (c • x) = |c| * p i x) (u : κ → V) :
    ∑ i, p i (∑ j, u j) ^ 2 ≤
      (Fintype.card κ : ℝ) * ∑ j, ∑ i, p i (u j) ^ 2 := by
  have hzero : ∀ i, p i 0 = 0 := by
    intro i
    simpa using hp_smul i (0 : ℝ) (0 : V)
  have hsum : ∀ i, p i (∑ j, u j) ≤ ∑ j, p i (u j) := by
    classical
    intro i
    have h : ∀ s : Finset κ,
        p i (∑ j ∈ s, u j) ≤ ∑ j ∈ s, p i (u j) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp [hzero i]
      · intro a s ha ih
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        calc
          p i (u a + ∑ j ∈ s, u j) ≤
              p i (u a) + p i (∑ j ∈ s, u j) := hp_add i _ _
          _ ≤ p i (u a) + ∑ j ∈ s, p i (u j) :=
            by linarith
    simpa using h (Finset.univ)
  calc
    ∑ i, p i (∑ j, u j) ^ 2 ≤
        ∑ i, (Fintype.card κ : ℝ) * ∑ j, p i (u j) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      have hsquare : p i (∑ j, u j) ^ 2 ≤ (∑ j, p i (u j)) ^ 2 :=
        pow_le_pow_left₀ (hp_nonneg i _) (hsum i) 2
      have hcard : (∑ j, p i (u j)) ^ 2 ≤
          (Fintype.card κ : ℝ) * ∑ j, p i (u j) ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun j => p i (u j)))
      exact hsquare.trans hcard
    _ = (Fintype.card κ : ℝ) * ∑ i, ∑ j, p i (u j) ^ 2 := by
      rw [Finset.mul_sum]
    _ = (Fintype.card κ : ℝ) * ∑ j, ∑ i, p i (u j) ^ 2 := by
      rw [Finset.sum_comm]

end DifferentialGeometry.Analysis
