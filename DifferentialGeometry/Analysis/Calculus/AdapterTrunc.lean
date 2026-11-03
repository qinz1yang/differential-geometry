module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem tendsto_sub_depth {s Q : ℕ → ℝ} {B : ℝ} (hQ : ∀ n, 0 < Q n)
    (hs : Tendsto s atTop atTop) (hsQ : Tendsto (fun n => s n * Q n) atTop atTop) :
    Tendsto (fun n => s n - B / Q n) atTop atTop := by
  have h2 : Tendsto (fun n => (1 / 2 : ℝ) * s n) atTop atTop := hs.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h2
  filter_upwards [hsQ.eventually_ge_atTop (2 * B)] with n hn
  have hq := hQ n
  have hBQ : B / Q n ≤ s n / 2 := by
    rw [div_le_iff₀ hq, div_mul_eq_mul_div, le_div_iff₀ two_pos]
    linarith
  calc (1 / 2 : ℝ) * s n = s n - s n / 2 := by ring
    _ ≤ s n - B / Q n := sub_le_sub_left hBQ _

theorem eventually_window_events_late {s Q : ℕ → ℝ} {B : ℝ}
    (hQ : ∀ n, 0 < Q n) (hs : Tendsto s atTop atTop)
    (hsQ : Tendsto (fun n => s n * Q n) atTop atTop) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ τ : ℝ, s n - B / Q n ≤ τ → T ≤ τ := by
  filter_upwards [(tendsto_sub_depth hQ hs hsQ).eventually_ge_atTop T] with n hn τ hτ
  exact hn.trans hτ

theorem eventually_window_records {s Q : ℕ → ℝ} {B T : ℝ}
    (hQ : ∀ n, 0 < Q n) (hs : Tendsto s atTop atTop)
    (hsQ : Tendsto (fun n => s n * Q n) atTop atTop) (R : ℝ → Prop)
    (hrec : ∀ τ, T ≤ τ → R τ) :
    ∀ᶠ n in atTop, ∀ τ : ℝ, s n - B / Q n ≤ τ → R τ :=
  (eventually_window_events_late hQ hs hsQ T).mono fun _ h τ hτ => hrec τ (h τ hτ)

end DifferentialGeometry.RicciFlow.Surgery.Topology
