module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Calculus.CalculusOfVariations

theorem isMinOn_finset_sum_forall_isMinOn
    {ι : Type*} {X : ι → Type*}
    (s : Finset ι) (f : (j : ι) → (ℝ → X j) → ℝ)
    (D : Set ((j : ι) → ℝ → X j))
    (gamma : (j : ι) → ℝ → X j)
    (hmin : IsMinOn (fun alpha => ∑ j ∈ s, f j (alpha j)) D gamma) :
    ∀ t ⊆ s, IsMinOn (fun alpha => ∑ j ∈ t, f j (alpha j))
      {alpha | alpha ∈ D ∧ ∀ j ∈ s, j ∉ t → alpha j = gamma j} gamma := by
  classical
  intro t ht
  rw [isMinOn_iff]
  intro alpha halpha
  have hle := (isMinOn_iff.mp hmin) alpha halpha.1
  have hsupp : ∀ j ∈ s \ t, alpha j = gamma j := by
    intro j hj
    exact halpha.2 j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  have hsplit_alpha : (∑ j ∈ s, f j (alpha j)) =
      (∑ j ∈ s \ t, f j (gamma j)) + ∑ j ∈ t, f j (alpha j) := by
    rw [← Finset.sum_sdiff ht]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [hsupp j hj])
  have hsplit_gamma : (∑ j ∈ s, f j (gamma j)) =
      (∑ j ∈ s \ t, f j (gamma j)) + ∑ j ∈ t, f j (gamma j) := by
    rw [← Finset.sum_sdiff ht]
  rw [hsplit_gamma, hsplit_alpha] at hle
  exact (add_le_add_iff_left _).mp hle

end DifferentialGeometry.Analysis.Calculus.CalculusOfVariations
