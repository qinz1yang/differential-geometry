module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Monotone.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Calculus

namespace PrefixCompatible

theorem eq_of_le_of_le {α : Type*} {E : ℕ → ℝ} (hE : ∀ n, E n < E (n + 1))
    {L : ℕ → ℝ → α} (hpast : ∀ n t, t ≤ E n → L (n + 1) t = L n t)
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ E m) : L n t = L m t := by
  have hmono : Monotone E := monotone_nat_of_le_succ fun k => (hE k).le
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    exact (hpast k t (ht.trans (hmono hmk))).trans ih

end PrefixCompatible

theorem antitoneOn_diagonal
    {p : ℕ → ℝ → ℝ}
    (hcompat : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ), p m t = p n t)
    (hanti : ∀ (n : ℕ), AntitoneOn (p n) (Icc (0 : ℝ) (n : ℝ))) :
    AntitoneOn (fun t => p (Nat.ceil t) t) (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  change p (Nat.ceil t) t ≤ p (Nat.ceil s) s
  rw [hcompat _ _ (Nat.ceil_mono hst) s ⟨hs, Nat.le_ceil s⟩]
  exact hanti (Nat.ceil t) ⟨hs, hst.trans (Nat.le_ceil t)⟩ ⟨ht, Nat.le_ceil t⟩ hst

end DifferentialGeometry.Analysis.Calculus
