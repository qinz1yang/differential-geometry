module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

set_option autoImplicit false

open Filter Set

namespace DifferentialGeometry.Analysis

theorem exists_uniform_parameter_interval_of_eventual_witnesses
    {X : ℕ → Type*} (Good : ∀ α, X α → ℝ → Prop) (T : ℝ)
    (hseq : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ p : ∀ i, X (a i),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ℝ, T ≤ R ∧
        ∀ᶠ j in atTop, Good (a (φ j)) (p (φ j)) R) :
    ∃ V : ℝ, T ≤ V ∧ ∃ α₀ : ℕ, ∀ α, α₀ < α → ∀ p : X α,
      ∃ s ∈ Set.Icc T V, Good α p s := by
  by_contra h
  push Not at h
  have hex : ∀ i : ℕ, ∃ α : ℕ, i < α ∧ ∃ p : X α,
      ∀ s ∈ Set.Icc T (T + i), ¬ Good α p s :=
    fun i => h (T + i) (by linarith) i
  choose α hα using hex
  choose p hp using fun i => (hα i).2
  have hα' : Tendsto α atTop atTop :=
    tendsto_atTop_mono (fun i => (hα i).1.le) tendsto_id
  obtain ⟨φ, hφ, R, hR, hgood⟩ := hseq α hα' p
  rw [eventually_atTop] at hgood
  obtain ⟨N, hN⟩ := hgood
  obtain ⟨j, hj⟩ := exists_nat_ge (max (R - T) (N : ℝ))
  have hjN : N ≤ j := by exact_mod_cast (le_max_right (R - T) (N : ℝ)).trans hj
  have hjR : R - T ≤ (j : ℝ) := (le_max_left (R - T) (N : ℝ)).trans hj
  have hφj : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
  have hRle : R ≤ T + (φ j : ℝ) := by linarith
  exact hp (φ j) R ⟨hR, hRle⟩ (hN j hjN)

end DifferentialGeometry.Analysis
