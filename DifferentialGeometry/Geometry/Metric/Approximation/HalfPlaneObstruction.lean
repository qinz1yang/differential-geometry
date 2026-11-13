module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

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

section Pure

theorem halfplane_numbers : 551 * Real.sqrt 2 / 100 < 5 * Real.sqrt 3 - 19 / 25 := by
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem halfplane_numbers_sq :
    2 * (551 / 100 : ℝ) ^ 2 ≤ (5 * Real.sqrt 3 - 19 / 25) ^ 2 := by
  have h := halfplane_numbers
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ 551 * Real.sqrt 2 / 100 := by positivity
  have := pow_le_pow_left₀ h0 h.le 2
  nlinarith

theorem not_three_in_upper_halfplane_of_bounded_norm (z : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hz : ∀ i, 0 ≤ z i 1) (hR : ∀ i, ‖z i‖ ≤ 551 / 100)
    (hfar : ∀ i j, i ≠ j → 5 * Real.sqrt 3 - 19 / 25 < ‖z i - z j‖) : False := by
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact not_three_in_upper_halfplane (R := 551 / 100) (by linarith) halfplane_numbers_sq
    z hz hR hfar

theorem norm_sq_mk (a b : ℝ) : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_fin_two]
  simp

theorem halfdisc_third_point_close (c : EuclideanSpace ℝ (Fin 2)) (hc : 0 ≤ c 1)
    (hcR : ‖c‖ ≤ 551 / 100) :
    ‖c - !₂[-11 / 2, 0]‖ ≤ 5 * Real.sqrt 3 - 19 / 25 ∨
      ‖c - !₂[11 / 2, 0]‖ ≤ 5 * Real.sqrt 3 - 19 / 25 := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hA : ‖(!₂[-11 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 11 / 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_sq_mk]; norm_num
  have hB : ‖(!₂[11 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 11 / 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_sq_mk]; norm_num
  have hAB : ‖(!₂[-11 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[11 / 2, 0]‖ = 11 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_sq_fin_two]
    simp
    norm_num
  refine not_three_in_upper_halfplane_of_bounded_norm ![c, !₂[-11 / 2, 0], !₂[11 / 2, 0]] ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [hc]
  · intro i
    fin_cases i
    · simpa using hcR
    · change ‖(!₂[-11 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 551 / 100
      rw [hA]; norm_num
    · change ‖(!₂[11 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 551 / 100
      rw [hB]; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using hcon.1
    · simpa using hcon.2
    · rw [norm_sub_rev]; simpa using hcon.1
    · exact absurd rfl hij
    · change 5 * Real.sqrt 3 - 19 / 25 <
        ‖(!₂[-11 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[11 / 2, 0]‖
      rw [hAB]
      linarith
    · rw [norm_sub_rev]; simpa using hcon.2
    · change 5 * Real.sqrt 3 - 19 / 25 <
        ‖(!₂[11 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[-11 / 2, 0]‖
      rw [norm_sub_rev, hAB]
      linarith
    · exact absurd rfl hij

end Pure

end DifferentialGeometry.MetricGeometry
