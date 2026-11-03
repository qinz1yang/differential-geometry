module

public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import DifferentialGeometry.Geometry.Affine.Crystallographic.ParallelPeriods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.FlatSurface

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem parallel_lattice_periods_coprime (b : Basis (Fin 3) ℝ E3) (u v : E3)
    (hu : u ∈ Submodule.span ℤ (Set.range b))
    (hv : v ∈ Submodule.span ℤ (Set.range b)) (hu0 : u ≠ 0)
    (hparallel : ∃ c : ℝ, v = c • u) :
    ∃ (t : E3) (m n : ℤ), t ∈ Submodule.span ℤ (Set.range b) ∧
      u = m • t ∧ v = n • t ∧ Int.gcd m n = 1 := by
  obtain ⟨t, ht, m, n, hmt, hnt, hcop⟩ :=
    DifferentialGeometry.Geometry.Affine.exists_coprime_period_of_parallel_lattice_vectors
      b u v hu hv hu0 hparallel
  exact ⟨t, m, n, ht, hmt, hnt, hcop⟩

end DifferentialGeometry.Geometry.FlatSurface
