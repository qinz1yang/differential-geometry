module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellIntersectionBoundary

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

private theorem IsPLCellOn.threeCell_subset_closure_interior {S B : Set M}
    (h : IsPLCellOn 3 S B) : S ⊆ closure (interior S) := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := h
  have hball : IsPLBall 3 P := ⟨r, hr⟩
  rw [← hu.image_interior]
  have hcont : ContinuousOn u (closure (interior P)) := by
    rw [hball.closure_interior]
    exact hu.continuousOn
  have h := hcont.image_closure
  rwa [hball.closure_interior] at h

theorem IsPLCellOn.inter_subset_boundaries_of_lt [T2Space M]
    {A AB B BB D : Set M} {d : ℕ} (hA : IsPLCellOn 3 A AB) (hB : IsPLCellOn 3 B BB)
    (hI : IsPLCellOn d (A ∩ B) D) (hd : d < 3) : A ∩ B ⊆ AB ∩ BB := by
  have hIempty := hI.interior_eq_empty_of_lt hd
  intro x hx
  rw [hA.boundary_eq_frontier, hB.boundary_eq_frontier,
    hA.isCompact.isClosed.frontier_eq, hB.isCompact.isClosed.frontier_eq]
  refine ⟨⟨hx.1, fun hxi => ?_⟩, hx.2, fun hxi => ?_⟩
  · obtain ⟨z, hzA, hzB⟩ := mem_closure_iff.mp
      (hB.threeCell_subset_closure_interior hx.2) _ isOpen_interior hxi
    have hz : z ∈ interior (A ∩ B) := by rw [interior_inter]; exact ⟨hzA, hzB⟩
    simp only [hIempty, mem_empty_iff_false] at hz
  · obtain ⟨z, hzB, hzA⟩ := mem_closure_iff.mp
      (hA.threeCell_subset_closure_interior hx.1) _ isOpen_interior hxi
    have hz : z ∈ interior (A ∩ B) := by rw [interior_inter]; exact ⟨hzA, hzB⟩
    simp only [hIempty, mem_empty_iff_false] at hz

end DifferentialGeometry.Topology.PiecewiseLinear
