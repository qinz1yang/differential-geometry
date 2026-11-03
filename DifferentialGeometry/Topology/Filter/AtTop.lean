module

public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

set_option autoImplicit false

namespace Filter

theorem eventually_atTop_add_nat_iff {P : ℕ → Prop} (N : ℕ) :
    (∀ᶠ n in atTop, P (n + N)) ↔ ∀ᶠ n in atTop, P n := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
    have hle : N ≤ n := (Nat.le_add_left N M).trans hn
    have h' := hM (n - N) (Nat.le_sub_of_add_le hn)
    rwa [Nat.sub_add_cancel hle] at h'
  · intro h
    exact (tendsto_add_atTop_nat N).eventually h

end Filter
