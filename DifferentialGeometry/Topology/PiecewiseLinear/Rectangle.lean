module

public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Prism

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_rectangle_of_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {δ : ℝ → E} (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) :
    ∃ r : (Fin 3 → ℝ) → E × ℝ,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (A ×ˢ Icc (0 : ℝ) 1) ∧
      r '' stdSimplexBoundary 2 =
        ({δ 0, δ 1} ×ˢ Icc (0 : ℝ) 1) ∪ (A ×ˢ ({0, 1} : Set ℝ)) := by
  obtain ⟨r, hr⟩ := isPLBall_unit_square
  have hprod : IsPLHomeomorphOn (Prod.map δ id)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (A ×ˢ Icc (0 : ℝ) 1) :=
    hδ.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  refine ⟨Prod.map δ id ∘ r, hr.trans hprod, ?_⟩
  rw [image_comp, hr.image_stdSimplexBoundary_eq_frontier_real_prod, frontier_prod_eq,
    frontier_Icc zero_le_one, isClosed_Icc.closure_eq, image_union,
    prodMap_image_prod, prodMap_image_prod]
  simp only [image_pair, hδ.image_eq, id_eq, image_id']
  exact union_comm _ _

end DifferentialGeometry.Topology.PiecewiseLinear
