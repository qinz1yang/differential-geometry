module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import DifferentialGeometry.Topology.Compactness.SubsequenceUniformBound

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Topology

theorem exists_const_ge_one_eventually_of_subseq (P : ℝ → ℕ → Prop)
    (hmono : ∀ (C C' : ℝ) (n : ℕ), C ≤ C' → P C n → P C' n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C : ℝ, ∀ᶠ k in atTop, P C (φ (ψ k))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, P C n := by
  obtain ⟨C, hC⟩ :=
    DifferentialGeometry.Topology.exists_const_eventually_of_subseq P hmono hsub
  exact ⟨max C 1, le_max_right _ _, hC.mono fun n h => hmono C _ n (le_max_left _ _) h⟩

theorem exists_const_ge_one_eventually_of_subseq_tail {P : ℕ → ℝ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C₀ : ℝ,
      ∀ᶠ i in atTop, ∀ C : ℝ, C₀ ≤ C → P (φ (ψ i)) C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, P n C := by
  by_contra hcon
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ¬ P n ((k : ℝ) + 1) := by
    intro k
    refine Filter.not_eventually.mp fun hev => hcon ⟨(k : ℝ) + 1, ?_, hev⟩
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_forall_of_frequently hfreq
  obtain ⟨ψ, hψ, C₀, hev⟩ := h φ hφ
  obtain ⟨N, hN⟩ := exists_nat_ge C₀
  obtain ⟨i, hi, hiN⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hψi : (N : ℝ) ≤ (ψ i : ℝ) := by exact_mod_cast hiN.trans (hψ.id_le i)
  exact hbad (ψ i) (hi _ (by linarith))

end DifferentialGeometry.Topology
