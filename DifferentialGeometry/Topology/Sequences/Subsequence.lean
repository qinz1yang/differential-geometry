module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Topology.Sequences

theorem exists_strict_mono_eq_of_mem_finite {ι : Type*} {S : Set ι} (hS : S.Finite)
    {w : ℕ → ι} (hw : ∀ n, w n ∈ S) : ∃ i ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, w (φ n) = i := by
  have hfreq : ∃ i ∈ S, ∃ᶠ n in atTop, w n = i := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ n in atTop, ∀ i ∈ S, w n ≠ i := (eventually_all_finite hS).mpr hcon
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (w n) (hw n) rfl
  obtain ⟨i, hi, hf⟩ := hfreq
  obtain ⟨φ, hφ, hφi⟩ := extraction_of_frequently_atTop hf
  exact ⟨i, hi, φ, hφ, hφi⟩

theorem natCast_le_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) :
    (n : ℝ) ≤ (φ n : ℝ) := by
  exact_mod_cast hφ.id_le n

theorem tendsto_mul_neg_inv_pow_of_tendsto_one
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 (1 : ℝ))) (q : ℕ) :
    Tendsto (fun i => a i * (-(a i)⁻¹) ^ q) atTop (𝓝 ((-1 : ℝ) ^ q)) := by
  simpa only [inv_one, one_mul] using ha.mul ((ha.inv₀ one_ne_zero).neg.pow q)

theorem exists_strict_mono_lt_or_bdd (u b : ℕ → ℝ) (_hb : Tendsto b atTop atTop) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, b n < u (ψ n)) ∨
      ∃ M : ℝ, ∀ᶠ k in atTop, u k ≤ M := by
  by_cases h : ∀ M : ℝ, ∃ᶠ k in atTop, M < u k
  · exact Or.inl (extraction_forall_of_frequently fun n => h (b n))
  · simp only [not_forall, not_frequently, not_lt] at h
    exact Or.inr h

end DifferentialGeometry.Topology.Sequences
