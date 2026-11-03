module

public import DifferentialGeometry.Analysis.Calculus.DyadicScale
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

theorem exists_dyadic_ball_volume_drop {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (mu : Measure X) (p : X) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hV0 : mu (Metric.eball p (ENNReal.ofReal r)) ≠ ⊤)
    (hlower : ∃ ε > 0, ∀ᶠ j in Filter.atTop,
      ε * (r / (2 : ℝ) ^ j) ^ n ≤
        (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal) :
    ∃ j : ℕ,
      (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal /
          (r / (2 : ℝ) ^ j) ^ n ≤
        (mu (Metric.eball p (ENNReal.ofReal r))).toReal / r ^ n ∧
      (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal <
        2 ^ (n + 1) *
          (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ (j + 1))))).toReal := by
  have _ : mu (Metric.eball p (ENNReal.ofReal r)) ≠ ⊤ := hV0
  let a : ℕ → ℝ := fun j => r / (2 : ℝ) ^ j
  let V : ℕ → ℝ := fun j =>
    (mu (Metric.eball p (ENNReal.ofReal (a j)))).toReal
  let W : ℕ → ℝ := fun j => V j / a j ^ n
  have ha : ∀ j : ℕ, 0 < a j := by
    intro j
    exact div_pos hr (pow_pos (by norm_num) j)
  have hW : ∀ j : ℕ, 0 ≤ W j := by
    intro j
    exact div_nonneg (by simpa only [V] using ENNReal.toReal_nonneg)
      (pow_nonneg (ha j).le n)
  obtain ⟨ε, hε, hlow⟩ := hlower
  have hlowW : ∀ᶠ j : ℕ in Filter.atTop, ε ≤ W j := by
    filter_upwards [hlow] with j hj
    exact (le_div_iff₀ (pow_pos (ha j) n)).2 (by simpa only [a, V] using hj)
  obtain ⟨j, hdrop, hjbase⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_drop_lower W
      (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hW hε hlowW
  refine ⟨j, ?_, ?_⟩
  · simpa only [W, V, a, pow_zero, div_one] using hjbase
  · have hdrop' : (1 / 2 : ℝ) * W j < W (j + 1) := hdrop
    have hsuc : a (j + 1) = a j / 2 := by
      simp only [a, pow_succ]
      ring
    have hpow : a (j + 1) ^ n = a j ^ n / (2 : ℝ) ^ n := by
      rw [hsuc, div_pow]
    have hVj : V j = W j * a j ^ n := by
      rw [show W j = V j / a j ^ n from rfl]
      exact (div_mul_cancel₀ (V j) (pow_ne_zero n (ha j).ne')).symm
    have hVj1 : V (j + 1) = W (j + 1) * a (j + 1) ^ n := by
      rw [show W (j + 1) = V (j + 1) / a (j + 1) ^ n from rfl]
      exact (div_mul_cancel₀ (V (j + 1)) (pow_ne_zero n (ha (j + 1)).ne')).symm
    change V j < 2 ^ (n + 1) * V (j + 1)
    rw [hVj, hVj1, hpow]
    have hscale : (1 / 2 : ℝ) * (W j * a j ^ n) <
        W (j + 1) * a j ^ n := by
      calc
        (1 / 2 : ℝ) * (W j * a j ^ n) =
            ((1 / 2 : ℝ) * W j) * a j ^ n := by ring
        _ < W (j + 1) * a j ^ n :=
          mul_lt_mul_of_pos_right hdrop' (pow_pos (ha j) n)
    rw [pow_succ]
    have htwo : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hrhs : (2 : ℝ) ^ n * 2 *
        (W (j + 1) * (a j ^ n / (2 : ℝ) ^ n)) =
        2 * (W (j + 1) * a j ^ n) := by
      field_simp [htwo.ne']
    rw [hrhs]
    have hmul := mul_lt_mul_of_pos_right hdrop' (pow_pos (ha j) n)
    nlinarith [hmul]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
