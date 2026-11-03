module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
namespace DifferentialGeometry.Analysis

theorem sublevel_comp_of_monotone {Z : Type*} {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hle : ∀ s, s ≤ 2 → ψ s ≤ 2) (hid : ∀ s, 2 ≤ s → ψ s = s) (F : Z → ℝ) {s : ℝ}
    (hs : 2 ≤ s) : {x | ψ (F x) ≤ s} = {x | F x ≤ s} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hnot
    have hsx : s < F x := lt_of_not_ge hnot
    have hsFx : s ≤ F x := by
      calc
        s = ψ s := (hid s hs).symm
        _ ≤ ψ (F x) := hmono hsx.le
        _ = F x := hid (F x) (le_trans hs hsx.le)
    have hFx : ψ (F x) = F x := hid (F x) (le_trans hs hsx.le)
    rw [hFx] at h
    linarith
  · intro h
    rcases le_total (F x) 2 with h2 | h2
    · exact (hle (F x) h2).trans hs
    · rwa [hid (F x) h2]

theorem level_comp_of_monotone {Z : Type*} {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hle : ∀ s, s ≤ 2 → ψ s ≤ 2) (hid : ∀ s, 2 ≤ s → ψ s = s) (F : Z → ℝ) {s : ℝ}
    (hs : 2 < s) : {x | ψ (F x) = s} = {x | F x = s} := by
  have hsub := sublevel_comp_of_monotone hmono hle hid F hs.le
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have hxle : F x ≤ s := (Set.ext_iff.mp hsub x).mp h.le
    have hxge : s ≤ F x := by
      by_contra hlt
      have hxlt : F x < s := lt_of_not_ge hlt
      rcases le_total (F x) 2 with h2 | h2
      · have := hle (F x) h2
        linarith
      · have := hid (F x) h2
        linarith
    linarith
  · intro h
    rw [h]
    exact hid s hs.le

end DifferentialGeometry.Analysis
