module

public import Mathlib.Topology.Order.MonotoneConvergence
public import DifferentialGeometry.Geometry.Comparison.ModelAngleStability
public import DifferentialGeometry.Analysis.Sequences.MonotoneRecurrence

@[expose] public section

set_option autoImplicit false

open Set Filter Real Metric Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem cradle_step_bounds_three_fifths {ℓ a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hlower : 3 * ℓ / 5 ≤ a + b) (hupper : a + b < ℓ) :
    let h := (3 * ℓ / 5 - a) / 3
    ℓ / 30 < h ∧ h ≤ ℓ / 5 ∧ h < b ∧ a + h < 8 * ℓ / 15 ∧
      a + 2 * h < 17 * ℓ / 30 ∧ ℓ / 10 ≤ b - h := by
  dsimp only
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem cradle_recurrence_deficit_and_arms_three_fifths
    {ℓ : ℝ} (hℓ : 0 < ℓ) {a b c : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 3 * ℓ / 5 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (3 * ℓ / 5 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (3 * ℓ / 5 - a n) / 3)) :
    Tendsto (fun n => a n + b n - (a (n + 1) + b (n + 1))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, a n ∈ Icc (ℓ / 60) ℓ ∧ b n ∈ Icc (ℓ / 60) ℓ := by
  obtain ⟨hδ, harms⟩ :=
    DifferentialGeometry.Analysis.tendsto_deficit_zero_of_monotone_recurrence
      (L := 3 * ℓ / 5) (by positivity) hwindow hc harec hbrec
  refine ⟨hδ, ?_⟩
  filter_upwards [harms] with n hn
  exact ⟨⟨by linarith [hn.1.1], hn.1.2⟩, ⟨by linarith [hn.2.1], hn.2.2⟩⟩

theorem tendsto_comparisonAngleNegCurvature_pi_of_cradle_recurrence_three_fifths
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {a b c : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 3 * ℓ / 5 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (3 * ℓ / 5 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (3 * ℓ / 5 - a n) / 3)) :
    Tendsto (fun n => comparisonAngleNegCurvature κ (a n)
      ((3 * ℓ / 5 - a n) / 3) (c n)) atTop (𝓝 Real.pi) := by
  obtain ⟨hδ, harms⟩ := cradle_recurrence_deficit_and_arms_three_fifths hℓ hwindow hc harec hbrec
  apply tendsto_comparisonAngleNegCurvature_pi_of_deficit hκ (by positivity : 0 < ℓ / 60)
    (Lmax := ℓ)
  · filter_upwards [harms] with n hn
    have hw := hwindow n
    have hs := cradle_step_bounds_three_fifths hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    exact ⟨hn.1, ⟨by linarith [hs.1], by linarith [hs.2.1]⟩, hc n⟩
  · convert hδ using 1
    funext n
    rw [harec, hbrec, min_add_max]
    ring

end DifferentialGeometry.Geometry.Comparison.Toponogov
