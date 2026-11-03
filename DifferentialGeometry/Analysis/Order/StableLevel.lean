module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_stable_level_of_antitone (k : ℕ → ℕ) (hk : Antitone k) :
    ∃ m ≤ k 0, k (m + 1) = k m := by
  by_contra h
  push Not at h
  have hstep : ∀ m ≤ k 0, k (m + 1) < k m := fun m hm =>
    lt_of_le_of_ne (hk (Nat.le_succ m)) (h m hm)
  have hdec : ∀ m ≤ k 0 + 1, k m + m ≤ k 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      omega
  have := hdec (k 0 + 1) le_rfl
  omega

theorem stable_level_pow_le (k : ℕ → ℕ) (hk : Antitone k) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ m, k (m + 1) = k m ∧ lam ^ m ≤ lam ^ k 0 := by
  obtain ⟨m, hm, hkm⟩ := exists_stable_level_of_antitone k hk
  exact ⟨m, hkm, pow_le_pow_right₀ hlam hm⟩

end DifferentialGeometry.RicciFlow.LongTime
