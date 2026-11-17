module

public import DifferentialGeometry.Topology.Manifold.Orientation

@[expose] public section

set_option autoImplicit false

open scoped Manifold ContDiff

namespace DifferentialGeometry.ManifoldOrientation

def cast {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n m : ℕ} (h : n = m)
    (o : ManifoldOrientation I M n) : ManifoldOrientation I M m :=
  h ▸ o

end DifferentialGeometry.ManifoldOrientation
