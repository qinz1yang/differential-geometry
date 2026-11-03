module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import DifferentialGeometry.Analysis.Calculus.IntervalDecomposition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology

namespace DifferentialGeometry.Topology

theorem exists_Icc_decomposition {A F : Set ℝ} (hA : IsClosed A) (hAb : A ⊆ Icc 0 1)
    (hF : F.Finite) (hfr : frontier A ⊆ F)
    (hiso : ∀ t ∈ A, ∀ δ > 0, ∃ t' ∈ A, t' ≠ t ∧ |t' - t| < δ) :
    ∃ (N : ℕ) (s e : Fin N → ℝ), (∀ i, s i < e i) ∧
      (∀ i, s i ∈ frontier A ∧ e i ∈ frontier A) ∧ A = ⋃ i, Icc (s i) (e i) ∧
      Pairwise fun i j => Disjoint (Icc (s i) (e i)) (Icc (s j) (e j)) :=
  DifferentialGeometry.Analysis.exists_Icc_decomposition_of_finite_frontier hA hAb hF hfr hiso

end DifferentialGeometry.Topology
