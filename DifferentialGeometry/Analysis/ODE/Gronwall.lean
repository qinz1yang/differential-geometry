module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.WithBotTop
public import DifferentialGeometry.Analysis.ODE.DiniComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.ODE

theorem le_add_mul_of_forall_near_le {f : ℝ → ℝ≥0∞} {τ₀ t h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hstep : ∀ v ∈ Icc τ₀ t, ∀ s ∈ Icc τ₀ v, v - h ≤ s →
      f s ≤ f v + ENNReal.ofReal (c * (v - s))) :
    ∀ s ∈ Icc τ₀ t, f s ≤ f t + ENNReal.ofReal (c * (t - s)) := by
  have key : ∀ n : ℕ, ∀ s ∈ Icc τ₀ t, t - s ≤ n * h →
      f s ≤ f t + ENNReal.ofReal (c * (t - s)) := by
    intro n
    induction n with
    | zero =>
      intro s hs hn
      have hst : s = t := by
        have h0 : t - s ≤ 0 := by simpa using hn
        linarith [hs.2]
      subst hst
      exact le_self_add
    | succ n ih =>
      intro s hs hn
      by_cases hle : t - s ≤ n * h
      · exact ih s hs hle
      · have hn' : t - s ≤ (n : ℝ) * h + h := by push_cast at hn; linarith
        have hvt : min t (s + h) ≤ t := min_le_left _ _
        have hsv : s ≤ min t (s + h) := le_min hs.2 (by linarith)
        have hvs : min t (s + h) - h ≤ s := by
          have := min_le_right t (s + h)
          linarith
        have htv : t - min t (s + h) ≤ n * h := by
          rcases le_total t (s + h) with h' | h'
          · rw [min_eq_left h', sub_self]
            positivity
          · rw [min_eq_right h']
            linarith
        have h1 := hstep (min t (s + h)) ⟨hs.1.trans hsv, hvt⟩ s ⟨hs.1, hsv⟩ hvs
        have h2 := ih (min t (s + h)) ⟨hs.1.trans hsv, hvt⟩ htv
        calc f s ≤ f (min t (s + h)) + ENNReal.ofReal (c * (min t (s + h) - s)) := h1
          _ ≤ (f t + ENNReal.ofReal (c * (t - min t (s + h)))) +
                ENNReal.ofReal (c * (min t (s + h) - s)) := add_le_add h2 le_rfl
          _ = f t + ENNReal.ofReal (c * (t - s)) := by
            rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg hc (by linarith))
              (mul_nonneg hc (by linarith))]
            congr 2
            ring
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - s) / h)
  exact key n s hs (by rwa [div_le_iff₀ hh] at hn)


theorem le_exp_mul_of_right_slope_bound (F : ℝ → ℝ) {s t k : ℝ} (hst : s ≤ t)
    (hcont : ContinuousOn F (Icc s t))
    (hslope : ∀ v ∈ Ico s t, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ t →
      (F (v + h) - F v) / h ≤ k * F v + ε) :
    F t ≤ Real.exp (k * (t - s)) * F s := by
  have hDini : ∀ v ∈ Ico s t, v ∉ (∅ : Finset ℝ) → ∀ ε > 0, ∃ δ > 0,
      ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ t →
        (F (v + h) - F v) / h ≤ -(-k) * F v + 0 + ε := by
    intro v hv _ ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hslope v hv ε hε
    exact ⟨δ, hδpos, fun h hh hb => by
      simpa only [neg_neg, add_zero] using hδ h hh hb⟩
  have hmain := DifferentialGeometry.Analysis.ODE.area_comparison_ode F
    (fun _ : ℝ => -k) (fun _ : ℝ => 0) s t hst
    hcont continuousOn_const continuousOn_const ∅ hDini
  have hInt : (∫ w in s..t, (-k : ℝ)) = -k * (t - s) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hzero : (∫ v in s..t, Real.exp (∫ w in s..v, (-k : ℝ)) * (0 : ℝ)) = 0 := by
    simp
  rw [hInt, hzero, add_zero] at hmain
  have hexp : Real.exp (k * (t - s)) * Real.exp (-k * (t - s)) = 1 := by
    rw [← Real.exp_add, show k * (t - s) + -k * (t - s) = 0 by ring, Real.exp_zero]
  calc F t = (Real.exp (k * (t - s)) * Real.exp (-k * (t - s))) * F t := by
        rw [hexp, one_mul]
    _ = Real.exp (k * (t - s)) * (Real.exp (-k * (t - s)) * F t) := by ring
    _ ≤ Real.exp (k * (t - s)) * F s :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_nonneg _)

end DifferentialGeometry.Analysis.ODE
