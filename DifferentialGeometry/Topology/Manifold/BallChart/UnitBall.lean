module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import DifferentialGeometry.Topology.Manifold.BallChart.Defs

@[expose] public section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Topology
namespace Manifold

theorem norm_univUnitBall_lt_one (w : EuclideanSpace ℝ (Fin 2)) :
    ‖OpenPartialHomeomorph.univUnitBall w‖ < 1 :=
  mem_ball_zero_iff.mp (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))

end Manifold
end Topology
end DifferentialGeometry
