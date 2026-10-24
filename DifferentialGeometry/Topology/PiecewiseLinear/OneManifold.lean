import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.SimplicialComplex.EdgeGraph

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

namespace IsCombinatorialManifoldWithBoundary

open Classical in
theorem edgeGraph_neighborSet_ncard_eq_one_or_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifoldWithBoundary 1 G) (v : G.vertices) :
    ((SimplicialComplex.edgeGraph G).neighborSet v).ncard = 1 ∨
      ((SimplicialComplex.edgeGraph G).neighborSet v).ncard = 2 := by
  rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
  rcases (isCombinatorialManifoldWithBoundary_one_iff G).mp hG |>.2 v v.property with
    ⟨a, ha⟩ | ⟨a, b, hab, habset⟩
  · exact Or.inl (by rw [ha, Set.ncard_singleton])
  · exact Or.inr (by rw [habset, Set.ncard_pair hab])

end IsCombinatorialManifoldWithBoundary

end DifferentialGeometry.Topology.PiecewiseLinear
