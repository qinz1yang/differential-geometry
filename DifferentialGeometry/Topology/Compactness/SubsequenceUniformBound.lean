module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Topology

theorem exists_const_eventually_of_subseq (P : ℝ → ℕ → Prop)
    (hmono : ∀ (C C' : ℝ) (n : ℕ), C ≤ C' → P C n → P C' n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C : ℝ, ∀ᶠ k in atTop, P C (φ (ψ k))) :
    ∃ C : ℝ, ∀ᶠ n in atTop, P C n := by
  by_contra hcon
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ¬ P (k : ℝ) n := by
    intro k
    by_contra hk
    exact hcon ⟨(k : ℝ), not_frequently.mp hk |>.mono fun _ h => not_not.mp h⟩
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfreq
  obtain ⟨ψ, hψ, C, hC⟩ := hsub φ hφ
  have hψC : ∀ᶠ k in atTop, C ≤ ((ψ k : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually_ge_atTop C
  obtain ⟨k, hk1, hk2⟩ := (hC.and hψC).exists
  exact hφP (ψ k) (hmono C _ _ hk2 hk1)

end DifferentialGeometry.Topology
