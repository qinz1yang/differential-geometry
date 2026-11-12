module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

theorem norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem exists_pair_nonneg_mul (a : Fin 3 → ℝ) : ∃ i j : Fin 3, i ≠ j ∧ 0 ≤ a i * a j := by
  rcases le_total 0 (a 0) with h0 | h0 <;> rcases le_total 0 (a 1) with h1 | h1 <;>
    rcases le_total 0 (a 2) with h2 | h2 <;>
    first
      | exact ⟨0, 1, by decide, by nlinarith⟩
      | exact ⟨0, 2, by decide, by nlinarith⟩
      | exact ⟨1, 2, by decide, by nlinarith⟩

theorem not_three_in_upper_halfplane {R ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : 2 * R ^ 2 ≤ ρ ^ 2)
    (z : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hz : ∀ i, 0 ≤ z i 1) (hR : ∀ i, ‖z i‖ ≤ R)
    (hfar : ∀ i j, i ≠ j → ρ < ‖z i - z j‖) : False := by
  obtain ⟨i, j, hij, hp⟩ := exists_pair_nonneg_mul (fun k => z k 0)
  have hdiff : ‖z i - z j‖ ^ 2 = ‖z i‖ ^ 2 + ‖z j‖ ^ 2 - 2 * (z i 0 * z j 0 + z i 1 * z j 1) := by
    rw [norm_sq_fin_two, norm_sq_fin_two, norm_sq_fin_two]
    simp only [PiLp.sub_apply]
    ring
  have hi := hR i
  have hj := hR j
  have hi0 := norm_nonneg (z i)
  have hj0 := norm_nonneg (z j)
  have hmul : 0 ≤ z i 1 * z j 1 := mul_nonneg (hz i) (hz j)
  have hf := hfar i j hij
  have hsq : ρ ^ 2 < ‖z i - z j‖ ^ 2 := by nlinarith
  simp only at hp
  nlinarith

end DifferentialGeometry.MetricGeometry
