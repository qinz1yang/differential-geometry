module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis

theorem exists_raised_threshold_of_eventually_forall
    {ι : ℕ → Sort*} (t : ∀ n, ι n → ℝ) (b T₀ : ℕ → ℝ)
    (P : ∀ n, ι n → Prop) (hb : ∀ n i, t n i ≤ b n)
    (h : ∀ᶠ n in Filter.atTop, ∀ i, T₀ n ≤ t n i → P n i) :
    ∃ N, ∀ n i,
      (if n < N then max (T₀ n) (b n + 1) else T₀ n) ≤ t n i → P n i := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n i hi => ?_⟩
  by_cases hn : n < N
  · exfalso
    have hle : max (T₀ n) (b n + 1) ≤ t n i := by simpa [hn] using hi
    have hb1 : b n + 1 ≤ t n i := (le_max_right _ _).trans hle
    exact absurd (lt_of_lt_of_le (lt_add_one (b n)) (hb1.trans (hb n i))) (lt_irrefl (b n))
  · exact hN n (not_lt.mp hn) i (by simpa [hn] using hi)

end DifferentialGeometry.Analysis
