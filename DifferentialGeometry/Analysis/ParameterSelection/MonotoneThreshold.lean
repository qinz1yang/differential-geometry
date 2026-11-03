module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.ParameterSelection

theorem exists_bad_start_of_monotone {good : ℝ → Prop} {a top η : ℝ} (hη : 0 < η)
    (hat : a ≤ top) (hmono : ∀ s s', s ≤ s' → good s → good s') (htop : good top)
    (ha : ¬ good a) :
    ∃ a', a ≤ a' ∧ a' < top ∧ ¬ good a' ∧ ∀ s, a' + η ≤ s → good s := by
  classical
  set G : Set ℝ := {s | a ≤ s ∧ good s} with hG
  have hGne : G.Nonempty := ⟨top, hat, htop⟩
  have hGbdd : BddBelow G := ⟨a, fun s hs => hs.1⟩
  set st : ℝ := sInf G with hst
  have hast : a ≤ st := le_csInf hGne fun s hs => hs.1
  have hgood_above : ∀ s, st < s → good s := by
    intro s hs
    obtain ⟨s₀, hs₀, hs₀s⟩ := exists_lt_of_csInf_lt hGne hs
    exact hmono s₀ s hs₀s.le hs₀.2
  set a' : ℝ := max a (st - η / 2) with ha'
  have hbad : ¬ good a' := by
    rcases le_total (st - η / 2) a with h | h
    · rw [ha', max_eq_left h]; exact ha
    · rw [ha', max_eq_right h]
      intro hg
      have : st ≤ st - η / 2 := csInf_le hGbdd ⟨h, hg⟩
      linarith
  refine ⟨a', le_max_left _ _, ?_, hbad, ?_⟩
  · by_contra hle
    exact hbad (hmono top a' (le_of_not_gt hle) htop)
  · intro s hs
    exact hgood_above s (by have := le_max_right a (st - η / 2); linarith)

end DifferentialGeometry.Analysis.ParameterSelection
