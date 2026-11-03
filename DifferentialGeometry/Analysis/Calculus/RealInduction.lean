module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem le_of_local_step {P : ℝ → Prop} {delta : ℝ} (hdelta : 0 < delta)
    (h0 : ∀ t, t ∈ Set.Icc 0 (delta / 2) → P t)
    (hstep : ∀ t, P t → ∀ s, s ∈ Set.Icc t (t + delta) → P s)
    {Theta : ℝ} (_hTheta : 0 < Theta) :
    ∀ t, t ∈ Set.Icc 0 Theta → P t := by
  have hcover : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 (delta / 2 + n * delta), P t := by
    intro n
    induction n with
    | zero =>
      simpa using h0
    | succ n ih =>
      intro t ht
      by_cases htn : t ≤ delta / 2 + n * delta
      · exact ih t ⟨ht.1, htn⟩
      · have hleft : delta / 2 + n * delta ∈ Set.Icc 0 (delta / 2 + n * delta) := by
          constructor
          · positivity
          · exact le_rfl
        have hP : P (delta / 2 + n * delta) := ih _ hleft
        have ht' : t ∈ Set.Icc (delta / 2 + n * delta)
            ((delta / 2 + n * delta) + delta) := by
          constructor
          · exact le_of_lt (lt_of_not_ge htn)
          · have hshift : delta / 2 + (n + 1 : ℕ) * delta =
                (delta / 2 + n * delta) + delta := by
              push_cast
              ring
            simpa only [hshift] using ht.2
        exact hstep _ hP t ht'
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / delta)
  have htle : t ≤ delta / 2 + n * delta := by
    have htlt : t < n * delta := (div_lt_iff₀ hdelta).mp hn
    linarith
  exact hcover n t ⟨ht.1, htle⟩

end DifferentialGeometry.Analysis
