module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Filter.AtTopBot.Ring
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section
section AdapterTrunc



set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis.Calculus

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

end DifferentialGeometry.Analysis.Calculus
end
end AdapterTrunc

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis

theorem tendsto_margin_of_eventually_selection {T s r Q L : ℕ → ℝ}
    (hQ : ∀ᶠ n in atTop, 0 < Q n)
    (hsel : ∀ᶠ n in atTop, T n - r n ^ 2 / 2 ≤ s n - L n ^ 2 / Q n)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => Q n * (s n - (T n - r n ^ 2 / 2))) atTop atTop := by
  have hL2 : Tendsto (fun n => L n ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hL
  refine tendsto_atTop_mono' atTop ?_ hL2
  filter_upwards [hQ, hsel] with n hq hs
  have h : L n ^ 2 / Q n ≤ s n - (T n - r n ^ 2 / 2) := by linarith
  calc L n ^ 2 = Q n * (L n ^ 2 / Q n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hq.le

theorem tendsto_mul_margin_atTop_iff_forall_window
    {α : Type*} {l : Filter α} {t s r Q : α → ℝ}
    (hQ : ∀ᶠ x in l, 0 < Q x) :
    Tendsto (fun x => Q x * (s x - (t x - r x ^ 2 / 2))) l atTop ↔
      ∀ T : ℝ, 0 < T → ∀ᶠ x in l, t x - r x ^ 2 / 2 ≤ s x - T / Q x := by
  constructor
  · intro h T _
    filter_upwards [hQ, h.eventually_ge_atTop T] with x hq hm
    have h' : T / Q x ≤ s x - (t x - r x ^ 2 / 2) := by
      rw [div_le_iff₀ hq]
      linarith
    linarith
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hQ, h (max b 1) (lt_max_of_lt_right one_pos)] with x hq hw
    have h' : max b 1 / Q x ≤ s x - (t x - r x ^ 2 / 2) := by linarith
    rw [div_le_iff₀ hq] at h'
    linarith [le_max_left b 1]

end DifferentialGeometry.Analysis
