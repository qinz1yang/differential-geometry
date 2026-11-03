module

public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_isPLBall_subset_interior_avoiding_finite
    {A U F : Set E3} (hA : IsPLBall 3 A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hF : F.Finite) (hAF : Disjoint A F) :
    ∃ B, IsPLBall 3 B ∧ A ⊆ interior B ∧ B ⊆ U ∧ Disjoint B F := by
  classical
  have hU' : IsOpen (U \ F) := hU.sdiff hF.isClosed
  have hAU' : A ⊆ U \ F := fun x hx =>
    ⟨hAU hx, fun hxF => Set.disjoint_left.mp hAF hx hxF⟩
  obtain ⟨B, hB, hAB, hBU⟩ := hA.exists_isPLBall_subset_interior_of_isOpen hU' hAU'
  exact ⟨B, hB, hAB, hBU.trans sdiff_subset,
    Set.disjoint_left.mpr fun x hxB hxF => (hBU hxB).2 hxF⟩

end DifferentialGeometry.Topology.PiecewiseLinear
