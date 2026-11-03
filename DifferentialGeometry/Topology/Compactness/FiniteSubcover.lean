module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem exists_finset_uniform_positive_le_of_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (hcover : K ⊆ ⋃ x, U x) (T : X → ℝ) (hT : ∀ x, 0 < T x) :
    ∃ S : Finset X, K ⊆ ⋃ x ∈ S, U x ∧ ∃ ε > 0, ∀ x ∈ S, ε ≤ T x := by
  classical
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hcover
  by_cases hSe : S.Nonempty
  · refine ⟨S, hS, S.inf' hSe T, ?_, fun x hx => Finset.inf'_le _ hx⟩
    change 0 < S.inf' hSe T
    rw [Finset.lt_inf'_iff]
    exact fun x _ => hT x
  · refine ⟨S, hS, 1, one_pos, ?_⟩
    intro x hx
    exact absurd ⟨x, hx⟩ hSe

end DifferentialGeometry.Topology
