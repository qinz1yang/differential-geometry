module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_diag_pick {Bad : ℕ → ℕ → Prop} {E Fd : ℕ → ℝ → ℕ → Prop}
    (hB : ∀ m, ∃ᶠ k in atTop, Bad m k) (hE : ∀ m (T : ℝ), 0 < T → ∀ᶠ k in atTop, E m T k)
    (hF : ∀ m (T : ℝ), ∀ᶠ k in atTop, Fd m T k) :
    ∃ κ : ℕ → ℕ, ∀ m, Bad m (κ m) ∧ E m ((m : ℝ) + 1) (κ m) ∧ Fd m ((m : ℝ) + 1) (κ m) ∧
      m ≤ κ m := by
  have h : ∀ m, ∃ k, Bad m k ∧ E m ((m : ℝ) + 1) k ∧ Fd m ((m : ℝ) + 1) k ∧ m ≤ k := fun m =>
    ((hB m).and_eventually ((hE m ((m : ℝ) + 1) (by positivity)).and
      ((hF m ((m : ℝ) + 1)).and (eventually_ge_atTop m)))).exists
  choose κ hκ using h
  exact ⟨κ, hκ⟩

theorem eventually_of_diag {E : ℕ → ℝ → ℕ → Prop} {κ : ℕ → ℕ}
    (hmono : ∀ m (T T' : ℝ) k, T ≤ T' → E m T' k → E m T k)
    (hdiag : ∀ m, E m ((m : ℝ) + 1) (κ m)) :
    ∀ T : ℝ, 0 < T → ∀ᶠ m in atTop, E m T (κ m) := by
  intro T _
  obtain ⟨N, hN⟩ := exists_nat_ge T
  filter_upwards [eventually_ge_atTop N] with m hm
  refine hmono m T _ (κ m) ?_ (hdiag m)
  have : (N : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem tendsto_of_diag {L : ℕ → ℕ → ℝ} {κ : ℕ → ℕ}
    (hdiag : ∀ m : ℕ, (m : ℝ) + 1 ≤ L m (κ m)) :
    Tendsto (fun m : ℕ => L m (κ m)) atTop atTop := by
  refine tendsto_atTop_mono hdiag ?_
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

end DifferentialGeometry.RicciFlow.LongTime
