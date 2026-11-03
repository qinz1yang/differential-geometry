module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Topology.Sequences

theorem eventually_late_of_guard {nr : ℝ → ℝ}
    (hpos : ∀ s, 0 ≤ s → 0 < nr s) (hanti : AntitoneOn nr (Ici 0))
    {t r b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (hbpos : ∀ n, 0 < b n)
    (ht : ∀ n, 0 ≤ t n) (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / b n) (B : ℝ) :
    ∀ᶠ n in atTop, nr (t n) ≤ r n → B ≤ t n := by
  let T := max B 0
  have hT : 0 ≤ T := le_max_right _ _
  have hnr : 0 < nr T := hpos T hT
  filter_upwards [hb.eventually_gt_atTop (Real.sqrt T / nr T)] with n hn
  intro hguard
  by_contra hnot
  have htB : t n < B := lt_of_not_ge hnot
  have htT : t n ≤ T := htB.le.trans (le_max_left _ _)
  have hrad : nr T ≤ r n := (hanti (ht n) hT htT).trans hguard
  have hlow := mul_le_mul_of_nonneg_right hrad (hbpos n).le
  have hu : r n * b n ≤ Real.sqrt T :=
    ((le_div_iff₀ (hbpos n)).mp (hsmall n)).trans (Real.sqrt_le_sqrt htT)
  have hbig := (div_lt_iff₀ hnr).mp hn
  nlinarith

theorem guard_late_subsequence_or_eventually_not_guard {nr : ℝ → ℝ}
    (hpos : ∀ s, 0 ≤ s → 0 < nr s) (hanti : AntitoneOn nr (Ici 0))
    {t r b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (hbpos : ∀ n, 0 < b n)
    (ht : ∀ n, 0 ≤ t n) (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / b n) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, nr (t (φ n)) ≤ r (φ n)) ∧
      Tendsto (fun n => t (φ n)) atTop atTop) ∨
      ∀ᶠ n in atTop, r n < nr (t n) := by
  by_cases hfreq : ∃ᶠ n in atTop, nr (t n) ≤ r n
  · obtain ⟨φ, hφ, hguard⟩ := extraction_of_frequently_atTop hfreq
    refine Or.inl ⟨φ, hφ, hguard, tendsto_atTop.mpr ?_⟩
    intro B
    filter_upwards [hφ.tendsto_atTop.eventually
      (eventually_late_of_guard hpos hanti hb hbpos ht hsmall B)] with n hn
    exact hn (hguard n)
  · exact Or.inr (by simpa only [not_frequently, not_le] using hfreq)

end DifferentialGeometry.Topology.Sequences
