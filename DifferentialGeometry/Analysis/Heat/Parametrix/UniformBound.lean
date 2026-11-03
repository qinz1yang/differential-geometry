module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import DifferentialGeometry.Topology.Compactness.UniformBound

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.HeatEquation

theorem exists_uniform_linear_time_bound_of_compact_cover
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {U : X → Set X} (hU : ∀ x ∈ K, IsOpen (U x))
    (hcover : K ⊆ ⋃ x ∈ K, U x) {F : ℝ → X → ℝ} {T : ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, ∀ y ∈ U x, abs (F t y) ≤ t * C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ y ∈ K, abs (F t y) ≤ t * C := by
  simpa only [Real.norm_eq_abs] using
    DifferentialGeometry.Topology.exists_uniform_linear_bound_of_compact_cover
      (Y := ℝ) hK hU hcover hlocal

end DifferentialGeometry.Analysis.HeatEquation
