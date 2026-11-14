module

public import DifferentialGeometry.Topology.PiecewiseLinear.FreeFaceArc

@[expose] public section

open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology

theorem image_stdSimplex_subset_closure_image_openSimplex {n : ℕ} {X : Type*}
    [TopologicalSpace X] {g : (Fin (n + 2) → ℝ) → X}
    (hg : ContinuousOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))) :
    g '' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) ⊆
      closure (g '' Analysis.Convex.openSimplex (stdVertices n)) := by
  have hcl : closure (Analysis.Convex.openSimplex (stdVertices n)) ⊆
      Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
    closure_minimal openSimplex_stdVertices_subset_stdSimplex
      (Convexity.StdSimplex.isCompact_coordinateSet ℝ _).isClosed
  exact (image_mono (stdSimplex_subset_closure_openSimplex n)).trans
    (hg.mono hcl).image_closure

end DifferentialGeometry.Topology
