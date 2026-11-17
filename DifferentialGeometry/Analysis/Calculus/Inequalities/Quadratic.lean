module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem quadratic_add_linear_le_of_abs_bounds
    {d r h p q s R K C N V Q W : ℝ}
    (hd : d ≤ W ^ 2) (hr : |r| ≤ K * Q ^ 2 * V ^ 2)
    (hh : |h| ≤ C * Q ^ 2)
    (hp : |p| ≤ N * V * Q ^ 2) (hq : |q| ≤ N * V * Q ^ 2)
    (hs : |s| ≤ R) :
    (1 / 2 : ℝ) * (d - r) + s ^ 2 * h + s * (p - q - q) ≤
      (1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2 := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  have hsq : s ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hcurv : d - r ≤ W ^ 2 + K * Q ^ 2 * V ^ 2 := by
    linarith [neg_le_abs r]
  have hhess : s ^ 2 * h ≤ R ^ 2 * C * Q ^ 2 := by
    calc
      s ^ 2 * h ≤ s ^ 2 * (C * Q ^ 2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self h).trans hh) (sq_nonneg s)
      _ ≤ R ^ 2 * (C * Q ^ 2) :=
        mul_le_mul_of_nonneg_right hsq ((abs_nonneg h).trans hh)
      _ = R ^ 2 * C * Q ^ 2 := by ring
  have hdiff : |p - q - q| ≤ 3 * N * V * Q ^ 2 := by
    calc
      |p - q - q| ≤ |p - q| + |q| := abs_sub _ _
      _ ≤ (|p| + |q|) + |q| := _root_.add_le_add (abs_sub p q) (le_refl |q|)
      _ ≤ 3 * N * V * Q ^ 2 := by linarith
  have hdric : s * (p - q - q) ≤ 3 * R * N * V * Q ^ 2 := by
    calc
      s * (p - q - q) ≤ |s * (p - q - q)| := le_abs_self _
      _ = |s| * |p - q - q| := abs_mul _ _
      _ ≤ R * (3 * N * V * Q ^ 2) :=
        mul_le_mul hs hdiff (abs_nonneg _) hR
      _ = 3 * R * N * V * Q ^ 2 := by ring
  linarith

theorem abs_sqrt_add_sq_sub_le (u w T : ℝ) :
    |Real.sqrt ((u + w) ^ 2 + T ^ 2) - Real.sqrt (u ^ 2 + T ^ 2)| ≤ |w| := by
  have key : ∀ a b : ℝ, Real.sqrt ((a + b) ^ 2 + T ^ 2) ≤ Real.sqrt (a ^ 2 + T ^ 2) + |b| := by
    intro a b
    have ha : |a| ≤ Real.sqrt (a ^ 2 + T ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg T])
    rw [Real.sqrt_le_left (by positivity)]
    have hS := Real.sq_sqrt (show 0 ≤ a ^ 2 + T ^ 2 by positivity)
    have hab : a * b ≤ |a| * |b| := by
      rw [← abs_mul]
      exact le_abs_self _
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs b, Real.sqrt_nonneg (a ^ 2 + T ^ 2)]
  rw [abs_le]
  constructor
  · have h := key (u + w) (-w)
    rw [add_neg_cancel_right, abs_neg] at h
    linarith
  · linarith [key u w]

theorem abs_mul_sub_le_of_abs_sub_le {φX vX nX q ι' : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 2) (hv : |vX| ≤ nX) (h : |φX - vX| ≤ ι' * nX) :
    |q * φX - vX| ≤ (2 * ι' + |q - 1|) * nX := by
  have h1 : q * φX - vX = q * (φX - vX) + (q - 1) * vX := by ring
  rw [h1]
  calc |q * (φX - vX) + (q - 1) * vX| ≤ |q * (φX - vX)| + |(q - 1) * vX| := abs_add_le _ _
    _ = q * |φX - vX| + |q - 1| * |vX| := by rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    _ ≤ 2 * (ι' * nX) + |q - 1| * nX := by
        gcongr
    _ = (2 * ι' + |q - 1|) * nX := by ring

theorem value_oscillation_of_sign {Y : Type} {S : Set Y} {U u : Y → ℝ} {j : Y} {a θ : ℝ}
    (ha : a = 1 ∨ a = -1) (h : ∀ y ∈ S, |U y - a * (u y - u j)| < θ) :
    ∀ y ∈ S, ∀ y' ∈ S, |U y - U y'| < |u y - u y'| + 2 * θ := by
  intro y hy y' hy'
  have h1 := h y hy
  have h2 := h y' hy'
  have hsplit : U y - U y' = (U y - a * (u y - u j)) - (U y' - a * (u y' - u j)) +
      a * (u y - u y') := by ring
  have habs : |a * (u y - u y')| = |u y - u y'| := by
    rcases ha with rfl | rfl
    · simp
    · simp [abs_sub_comm]
  calc |U y - U y'| ≤ |(U y - a * (u y - u j)) - (U y' - a * (u y' - u j))| +
        |a * (u y - u y')| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ |U y - a * (u y - u j)| + |U y' - a * (u y' - u j)| + |a * (u y - u y')| := by
        gcongr; exact abs_sub _ _
    _ < θ + θ + |u y - u y'| := by rw [habs]; linarith
    _ = |u y - u y'| + 2 * θ := by ring

end DifferentialGeometry.Analysis
