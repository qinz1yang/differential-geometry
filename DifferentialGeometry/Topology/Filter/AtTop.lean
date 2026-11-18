module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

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

theorem eventually_nat_add_one_ge (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  filter_upwards [eventually_ge_atTop N] with n hn
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem tendsto_sqrt_div_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => Real.sqrt (f n) / c) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp hf).atTop_div_const hc

end Filter
