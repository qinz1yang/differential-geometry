module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Algebra.Group

theorem spherical_triple_dvd_two {b c : ℤ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b * c < 2 * b + 2 * c) :
    (2 * b + 2 * c - b * c) ∣ 2 * b * c ∧ (2 * b + 2 * c - b * c) ∣ 4 * c ∧
      (2 * b + 2 * c - b * c) ∣ 4 * b := by
  rcases eq_or_lt_of_le hb with rfl | hb3
  · refine ⟨⟨c, by ring⟩, ⟨c, by ring⟩, ⟨2, by ring⟩⟩
  rcases eq_or_lt_of_le hc with rfl | hc3
  · refine ⟨⟨b, by ring⟩, ⟨2, by ring⟩, ⟨b, by ring⟩⟩
  have hb5 : b ≤ 5 := by nlinarith
  have hc5 : c ≤ 5 := by nlinarith
  interval_cases b <;> interval_cases c <;> omega

private theorem spherical_triple_eq_two {a b c : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : a * b * c < b * c + a * c + a * b) : a = 2 ∨ b = 2 ∨ c = 2 := by
  by_cases ha2 : a = 2
  · exact Or.inl ha2
  by_cases hb2 : b = 2
  · exact Or.inr (Or.inl hb2)
  by_cases hc2 : c = 2
  · exact Or.inr (Or.inr hc2)
  exfalso
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hc3 : 3 ≤ c := by omega
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ha3) (by omega : (0 : ℤ) ≤ b))
      (by omega : (0 : ℤ) ≤ c),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hb3) (by omega : (0 : ℤ) ≤ a))
      (by omega : (0 : ℤ) ≤ c),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hc3) (by omega : (0 : ℤ) ≤ a))
      (by omega : (0 : ℤ) ≤ b)]

theorem spherical_triple_dvd {a b c : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : a * b * c < b * c + a * c + a * b) :
    (b * c + a * c + a * b - a * b * c) ∣ 2 * b * c ∧
      (b * c + a * c + a * b - a * b * c) ∣ 2 * a * c ∧
        (b * c + a * c + a * b - a * b * c) ∣ 2 * a * b := by
  rcases spherical_triple_eq_two ha hb hc h with rfl | rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := spherical_triple_dvd_two hb hc (by linarith)
    have e : b * c + 2 * c + 2 * b - 2 * b * c = 2 * b + 2 * c - b * c := by ring
    rw [e]
    exact ⟨h1, by rw [show 2 * 2 * c = 4 * c by ring]; exact h2,
      by rw [show 2 * 2 * b = 4 * b by ring]; exact h3⟩
  · obtain ⟨h1, h2, h3⟩ := spherical_triple_dvd_two ha hc (by linarith)
    have e : 2 * c + a * c + a * 2 - a * 2 * c = 2 * a + 2 * c - a * c := by ring
    rw [e]
    exact ⟨by rw [show 2 * 2 * c = 4 * c by ring]; exact h2, h1,
      by rw [show 2 * a * 2 = 4 * a by ring]; exact h3⟩
  · obtain ⟨h1, h2, h3⟩ := spherical_triple_dvd_two ha hb (by linarith)
    have e : b * 2 + a * 2 + a * b - a * b * 2 = 2 * a + 2 * b - a * b := by ring
    rw [e]
    exact ⟨by rw [show 2 * b * 2 = 4 * b by ring]; exact h2,
      by rw [show 2 * a * 2 = 4 * a by ring]; exact h3, h1⟩

theorem cos_add_lt_neg_cos_of_pi_lt_sum {a b c : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    (hb : b ≤ Real.pi / 2) (hc : c ≤ Real.pi / 2) (hsum : Real.pi < a + b + c) :
    0 < Real.sin b * Real.sin c - Real.cos b * Real.cos c - Real.cos a := by
  have e : Real.sin b * Real.sin c - Real.cos b * Real.cos c = -Real.cos (b + c) := by
    rw [Real.cos_add]
    ring
  have h : Real.cos (b + c) < Real.cos (Real.pi - a) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [Real.cos_pi_sub] at h
  linarith

end DifferentialGeometry.Topology.Algebra.Group
