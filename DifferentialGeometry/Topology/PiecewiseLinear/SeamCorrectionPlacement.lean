import DifferentialGeometry.Topology.PiecewiseLinear.RectangleArcPair
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.SeamCorrectionPlacementArcs
import DifferentialGeometry.Topology.PiecewiseLinear.SquareChart

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_seam_correction_rectangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hcover : A ∪ B = (boundaryComplex 2 K).space) (hAB : A ∩ B = {δ 0, δ 1}) :
    ∃ (θ : ℝ × ℝ → E) (r s : ℝ),
      IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      θ (1 / 2, 0) = δ 0 ∧
      θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) =
        ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (0 : ℝ) (1 / 2) ×ˢ {0}) = ε '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (1 / 2 : ℝ) 1 ×ˢ {0}) = δ '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (0 : ℝ) 1 ×ˢ {1}) = δ '' Icc (1 / 2 : ℝ) (3 / 4) ∧
      Disjoint (θ '' (Icc (0 : ℝ) 1 ×ˢ {1})) ({δ 0, δ 1} : Set E) ∧
      θ '' (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ {0}) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 0) ∧
      r ∈ ({0, 1} : Set ℝ) ∧ s ∈ Ioo (0 : ℝ) 1 ∧ θ (r, s) = δ 1 ∧
      θ '' ({r} ×ˢ Icc (s / 2) ((s + 1) / 2)) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 1) :=
  exists_square_chart_of_two_boundary_arcs K hK hδ hε hεzero hεone hcover hAB

end DifferentialGeometry.Topology.PiecewiseLinear
