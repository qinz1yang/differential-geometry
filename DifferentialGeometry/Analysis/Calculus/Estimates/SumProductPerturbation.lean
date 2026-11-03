module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

theorem abs_sum_mul_sub_sum_mul_le {ι : Type*} [Fintype ι]
    (A₁ A₂ B₁ B₂ : ι → ℝ) {Ca Cb Ma Mb jet : ℝ}
    (hjet : 0 ≤ jet) (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hA : ∀ i, |A₁ i - A₂ i| ≤ Ca * jet)
    (hB : ∀ i, |B₁ i - B₂ i| ≤ Cb * jet)
    (hA₂ : ∀ i, |A₂ i| ≤ Ma) (hB₁ : ∀ i, |B₁ i| ≤ Mb) :
    |(∑ i, A₁ i * B₁ i) - (∑ i, A₂ i * B₂ i)| ≤
      (Fintype.card ι : ℝ) * ((Ca * Mb + Ma * Cb) * jet) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum
    (g := fun _ : ι => (Ca * Mb + Ma * Cb) * jet) (fun i _ => ?_)) ?_
  · have hsplit : A₁ i * B₁ i - A₂ i * B₂ i =
        (A₁ i - A₂ i) * B₁ i + A₂ i * (B₁ i - B₂ i) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(A₁ i - A₂ i) * B₁ i| ≤ Ca * Mb * jet := by
      rw [abs_mul]
      calc |A₁ i - A₂ i| * |B₁ i|
          ≤ (Ca * jet) * Mb := mul_le_mul (hA i) (hB₁ i) (abs_nonneg _)
              (mul_nonneg hCa hjet)
        _ = Ca * Mb * jet := by ring
    have h2 : |A₂ i * (B₁ i - B₂ i)| ≤ Ma * Cb * jet := by
      rw [abs_mul]
      calc |A₂ i| * |B₁ i - B₂ i|
          ≤ Ma * (Cb * jet) := mul_le_mul (hA₂ i) (hB i) (abs_nonneg _) hMa
        _ = Ma * Cb * jet := by ring
    calc |(A₁ i - A₂ i) * B₁ i| + |A₂ i * (B₁ i - B₂ i)|
        ≤ Ca * Mb * jet + Ma * Cb * jet := add_le_add h1 h2
      _ = (Ca * Mb + Ma * Cb) * jet := by ring
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_rfl

end DifferentialGeometry.Analysis.Calculus
