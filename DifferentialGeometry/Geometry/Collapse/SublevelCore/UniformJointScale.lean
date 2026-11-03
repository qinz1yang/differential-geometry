module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Sequences

@[expose] public section

set_option autoImplicit false

open Filter Set

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_uniform_scale_interval_of_eventual_witnesses {X : ℕ → Type*}
    (Good : ∀ α, X α → ℝ → Prop) (T : ℝ)
    (hseq : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ p : ∀ i, X (a i),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ℝ, T ≤ R ∧ ∀ᶠ j in atTop, Good (a (φ j)) (p (φ j)) R) :
    ∃ V : ℝ, T ≤ V ∧ ∃ α₀ : ℕ, ∀ α, α₀ < α → ∀ p : X α, ∃ s ∈ Icc T V, Good α p s := by
  by_contra hfail
  push Not at hfail
  have hbad : ∀ i : ℕ, ∃ α, i < α ∧ ∃ p : X α, ∀ s ∈ Icc T (T + i), ¬ Good α p s := by
    intro i
    obtain ⟨α, hα, p, hp⟩ := hfail (T + i) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) i
    exact ⟨α, hα, p, hp⟩
  choose a ha p hp using hbad
  have hatop : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun i => (ha i).le) tendsto_id
  obtain ⟨φ, hφ, R, hTR, hgood⟩ := hseq a hatop p
  obtain ⟨N, hN⟩ := exists_nat_ge (R - T)
  obtain ⟨j, hj, hjN⟩ := (hgood.and (eventually_ge_atTop N)).exists
  have hφj : (N : ℝ) ≤ φ j := by exact_mod_cast hjN.trans (hφ.id_le j)
  exact hp (φ j) R ⟨hTR, by linarith⟩ hj

end DifferentialGeometry.Geometry.Collapse
