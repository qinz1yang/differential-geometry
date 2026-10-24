import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar
import DifferentialGeometry.Topology.PiecewiseLinear.MarkedAnnulusRecognition
import DifferentialGeometry.Topology.PiecewiseLinear.Collar

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_lateral_complement_of_rim_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {W : Set (E × ℝ)} {ρ : (E × ℝ) × ℝ → E × ℝ}
    (hρ : IsPLHomeomorphOn ρ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ (z, c) = z)
    (hWA : W ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hWtop : Disjoint W ((r '' stdSimplexBoundary 2) ×ˢ {b})) :
    ∃ η : (Fin 3 → ℝ) × ℝ → E × ℝ,
      IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (closure (((r '' stdSimplexBoundary 2) ×ˢ Icc a b) \ W)) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {0}) =
        ρ '' (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ {d}) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {1}) = (r '' stdSimplexBoundary 2) ×ˢ {b} ∧
      closure (((r '' stdSimplexBoundary 2) ×ˢ Icc a b) \ W) ∩ W =
        ρ '' (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ {d}) ∧
      W ∪ closure (((r '' stdSimplexBoundary 2) ×ˢ Icc a b) \ W) =
        (r '' stdSimplexBoundary 2) ×ˢ Icc a b :=
  exists_lateral_collar_complement hr hab hcd hρ hzero hWA hWtop

end DifferentialGeometry.Topology.PiecewiseLinear
