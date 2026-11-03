module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
namespace DifferentialGeometry.Analysis

theorem exists_boundedOn_ball_not_boundedOn_ball :
    ∃ F : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : ℝ) (1 / 4), ‖F z‖ ≤ C) ∧
      ¬ (∃ C : ℝ, ∀ z ∈ Metric.ball (0 : ℝ) 1, ‖F z‖ ≤ C) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hval : L 1 1 = 1 := by simp [L]
  have hLpos : 0 < ‖L‖ := by
    refine norm_pos_iff.mpr fun hzero => ?_
    rw [hzero] at hval
    simp at hval
  have hLone : 1 ≤ ‖L‖ := by
    have h1 : ‖L 1 1‖ ≤ ‖L 1‖ * ‖(1 : ℝ)‖ :=
      ContinuousLinearMap.le_opNorm (L 1) 1
    have h2 : ‖L 1‖ ≤ ‖L‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm L 1
    rw [hval, norm_one, mul_one] at h1
    rw [norm_one, mul_one] at h2
    linarith
  refine ⟨fun z => (|z - 1 / 2|)⁻¹ • L, ⟨4 * ‖L‖, by positivity, ?_⟩, ?_⟩
  · intro z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    have hzlt : z < 1 / 4 := (abs_lt.mp hz).2
    have hsub : z - 1 / 2 < 0 := by linarith
    have habs : |z - 1 / 2| = 1 / 2 - z := by rw [abs_of_neg hsub]; ring
    have hge : 1 / 4 ≤ |z - 1 / 2| := by rw [habs]; linarith
    have hpos : 0 < |z - 1 / 2| := lt_of_lt_of_le (by norm_num) hge
    have hinv : (|z - 1 / 2|)⁻¹ ≤ 4 := by
      have := one_div_le_one_div_of_le (a := (1 / 4 : ℝ)) (by norm_num) hge
      simpa using this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    nlinarith [norm_nonneg L]
  · rintro ⟨C, hC⟩
    let n : ℕ := Nat.ceil (max C 0) + 2
    let z : ℝ := 1 / 2 - (n : ℝ)⁻¹
    have hceil : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have h0 : (0 : ℝ) ≤ (Nat.ceil (max C 0) : ℝ) := Nat.cast_nonneg _
      simp only [n]
      push_cast
      linarith
    have hnpos : 0 < (n : ℝ) := by linarith
    have hznn : 0 ≤ z := by
      have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
        have := one_div_le_one_div_of_le (a := (2 : ℝ)) (by norm_num) hn2
        simpa using this
      simp only [z]
      linarith
    have hzle : z ≤ 1 / 2 := by
      have : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
      simp only [z]
      linarith
    have hmem : z ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hznn]
      linarith
    have hbound := hC z hmem
    have hdist : |z - 1 / 2| = (n : ℝ)⁻¹ := by
      have hneg : z - 1 / 2 = -((n : ℝ)⁻¹) := by simp only [z]; ring
      rw [hneg, abs_neg, abs_of_pos (inv_pos.mpr hnpos)]
    have hval2 : ‖(|z - 1 / 2|)⁻¹ • L‖ = (n : ℝ) * ‖L‖ := by
      have hpos : 0 < |z - 1 / 2| := by rw [hdist]; exact inv_pos.mpr hnpos
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hdist, inv_inv]
    simp only [] at hbound
    rw [hval2] at hbound
    have hbig : C < (n : ℝ) * ‖L‖ := by
      have hle : (n : ℝ) ≤ (n : ℝ) * ‖L‖ := by nlinarith
      have hlt : C < (n : ℝ) := by
        have h0 : (0 : ℝ) ≤ (Nat.ceil (max C 0) : ℝ) := Nat.cast_nonneg _
        simp only [n]
        push_cast
        linarith [le_max_left C 0, hceil]
      linarith
    linarith

end DifferentialGeometry.Analysis
