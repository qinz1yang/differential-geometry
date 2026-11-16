module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.isConnected_interior {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {C B : Set M} (hC : IsPLCellOn 3 C B) :
    IsConnected (interior C) := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := hC
  rw [← hu.image_interior]
  exact ((show IsPLBall 3 P from ⟨r, hr⟩).isConnected_interior_of_finrank
    (by simp)).image u (hu.continuousOn.mono interior_subset)

theorem IsPLCellOn.interior_eq_empty_of_lt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {d : ℕ} {S B : Set M} (h : IsPLCellOn d S B)
    (hd : d < 3) : interior S = ∅ := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := h
  rw [← hu.image_interior, IsPLBall.interior_eq_empty_of_lt_finrank ⟨r, hr⟩ (by simpa using hd),
    image_empty]

end DifferentialGeometry.Topology.PiecewiseLinear
