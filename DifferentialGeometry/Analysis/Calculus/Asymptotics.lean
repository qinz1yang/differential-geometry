module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis.Calculus

theorem eventually_le_sub_of_sub_le_inv
    {α : Type*} {l : Filter α} {f s t R : α → ℝ}
    (hclose : ∀ᶠ x in l, s x - t x ≤ 1 / R x)
    (h : ∀ T : ℝ, 0 < T → ∀ᶠ x in l, f x ≤ s x - T / R x) :
    ∀ T : ℝ, 0 < T → ∀ᶠ x in l, f x ≤ t x - T / R x := by
  intro T hT
  filter_upwards [h (T + 1) (by linarith), hclose] with x hx hcx
  have hdiv : (T + 1) / R x = T / R x + 1 / R x := by
    rw [add_div]
  linarith

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis

theorem eventually_two_mul_max_lt_of_tendsto_mul_forall
    {ι : ℕ → Type*} {R : ℕ → ℝ} {s : ∀ n, ι n → ℝ}
    (hR : Tendsto R atTop atTop)
    (hsep : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ i : ι n, M * R n < s n i)
    {r Qb : ℝ} (hr : 0 < r) (hQb : 0 ≤ Qb) :
    ∀ᶠ n in atTop, ∀ i : ι n,
      2 * max (3 / r ^ 2) (2 * (Qb * R n)) < s n i := by
  filter_upwards [hsep (2 * (3 / r ^ 2) + 4 * Qb), hR.eventually_ge_atTop 1] with n hn hRn
  intro i
  have hle : 2 * max (3 / r ^ 2) (2 * (Qb * R n)) ≤
      (2 * (3 / r ^ 2) + 4 * Qb) * R n := by
    have ha : 0 < 3 / r ^ 2 := by positivity
    have h1 : 0 ≤ 3 / r ^ 2 * (R n - 1) :=
      mul_nonneg ha.le (by linarith)
    have h2 : 0 ≤ Qb * R n := mul_nonneg hQb (by linarith)
    rcases le_total (3 / r ^ 2) (2 * (Qb * R n)) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  exact hle.trans_lt (hn i)

theorem eventually_two_mul_max_lt_of_tendsto_mul
    {R s : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hsep : ∀ M : ℝ, ∀ᶠ n in atTop, M * R n < s n)
    {r Qb : ℝ} (hr : 0 < r) (hQb : 0 ≤ Qb) :
    ∀ᶠ n in atTop, 2 * max (3 / r ^ 2) (2 * (Qb * R n)) < s n := by
  have h := eventually_two_mul_max_lt_of_tendsto_mul_forall
    (ι := fun _ => Unit) (R := R) (s := fun n _ => s n) hR
    (fun M => by simpa using hsep M) hr hQb
  simpa using h

end DifferentialGeometry.Analysis
