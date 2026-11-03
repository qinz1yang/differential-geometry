module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace DifferentialGeometry.Analysis

theorem exists_uniform_inverse_power_bound_of_eventual_on
    (K : ℕ) (X : ℕ → Type*) (f : (j : ℕ) → (k : ℕ) → X j → ℝ)
    (R : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (P : (j : ℕ) → X j → ℝ → ℝ → Prop)
    (hB : ∀ j, 0 ≤ B j) (hf : ∀ j k, k ≤ K → ∀ x, f j k x ≤ B j)
    (eventual : ∀ w, 0 < w → ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ j, N ≤ j → ∀ k, k ≤ K → ∀ (x : X j) (r : ℝ), 0 < r → r ≤ R j w →
        P j x w r → f j k x ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < w → 0 < A w) ∧
      ∀ w, 0 < w → ∀ (j : ℕ) (k : ℕ), k ≤ K → ∀ (x : X j) (r : ℝ), 0 < r →
        r ≤ R j w → P j x w r → f j k x ≤ A w * (r ^ (k + 2))⁻¹ := by
  classical
  choose! N C hCpos hbound using eventual
  let D : ℕ → ℝ → ℝ := fun j w => B j * (max 1 (R j w)) ^ (K + 2)
  have hD : ∀ j w, 0 ≤ D j w := fun j w =>
    mul_nonneg (hB j)
      (pow_nonneg (le_trans zero_le_one (le_max_left 1 (R j w))) _)
  let A : ℝ → ℝ := fun w =>
    if 0 < w then max (C w) (∑ i ∈ Finset.range (N w), D i w) + 1 else 1
  refine ⟨A, ?_, ?_⟩
  · intro w hw
    simp only [A, ite_eq_left hw]
    have : 0 ≤ max (C w) (∑ i ∈ Finset.range (N w), D i w) :=
      le_max_of_le_right (Finset.sum_nonneg fun i _ => hD i w)
    linarith
  · intro w hw j k hk x r hr hrR hP
    have hA : A w = max (C w) (∑ i ∈ Finset.range (N w), D i w) + 1 := by
      simp only [A, ite_eq_left hw]
    rw [hA]
    have hrk : 0 < r ^ (k + 2) := pow_pos hr _
    rcases le_or_gt (N w) j with hj | hj
    · have htail := hbound w hw j hj k hk x r hr hrR hP
      refine le_trans htail ?_
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hrk.le)
      have : C w ≤ max (C w) (∑ i ∈ Finset.range (N w), D i w) := le_max_left _ _
      linarith
    · have h1 := hf j k hk x
      refine le_trans h1 ?_
      rw [le_mul_inv_iff₀ hrk]
      have hrR' : r ≤ max 1 (R j w) := le_trans hrR (le_max_right _ _)
      have hpow : r ^ (k + 2) ≤ (max 1 (R j w)) ^ (K + 2) := by
        calc
          r ^ (k + 2) ≤ (max 1 (R j w)) ^ (k + 2) :=
            pow_le_pow_left₀ hr.le hrR' _
          _ ≤ (max 1 (R j w)) ^ (K + 2) :=
            pow_le_pow_right₀ (le_max_left 1 (R j w))
              (Nat.add_le_add_right hk 2)
      have hDj : B j * r ^ (k + 2) ≤ D j w :=
        mul_le_mul_of_nonneg_left hpow (hB j)
      have hsum : D j w ≤ ∑ i ∈ Finset.range (N w), D i w :=
        Finset.single_le_sum (fun i _ => hD i w) (Finset.mem_range.2 hj)
      have : ∑ i ∈ Finset.range (N w), D i w ≤
          max (C w) (∑ i ∈ Finset.range (N w), D i w) := le_max_right _ _
      linarith

theorem exists_uniform_inverse_power_bound_of_eventual
    (K : ℕ) (X : ℕ → Type*) (f : (j : ℕ) → (k : ℕ) → X j → ℝ)
    (R : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ j, 0 ≤ B j) (hf : ∀ j k, k ≤ K → ∀ x, f j k x ≤ B j)
    (eventual : ∀ w, 0 < w → ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ j, N ≤ j → ∀ k, k ≤ K → ∀ (x : X j) (r : ℝ), 0 < r → r ≤ R j w →
        f j k x ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < w → 0 < A w) ∧
      ∀ w, 0 < w → ∀ (j : ℕ) (k : ℕ), k ≤ K → ∀ (x : X j) (r : ℝ), 0 < r →
        r ≤ R j w → f j k x ≤ A w * (r ^ (k + 2))⁻¹ := by
  simpa using
    (exists_uniform_inverse_power_bound_of_eventual_on K X f R B
      (fun _ _ _ _ => True) hB hf (by
        intro w hw
        obtain ⟨N, C, hC, h⟩ := eventual w hw
        exact ⟨N, C, hC, fun j hj k hk x r hr hrR _ => h j hj k hk x r hr hrR⟩))

end DifferentialGeometry.Analysis
