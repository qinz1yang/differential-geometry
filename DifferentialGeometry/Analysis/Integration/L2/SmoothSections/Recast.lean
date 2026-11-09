module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Integral
namespace L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def SmoothCcTensor.recast {g g' : SmoothRiemannianMetric I M} {r s : ℕ}
    (T : SmoothCcTensor g r s) : SmoothCcTensor g' r s where
  toSection := T.toSection
  hasCompactSupport := T.hasCompactSupport

@[simp] lemma SmoothCcTensor.recast_toSection
    {g g' : SmoothRiemannianMetric I M} {r s : ℕ} (T : SmoothCcTensor g r s) :
    (T.recast (g' := g')).toSection = T.toSection := rfl

end L2
end Integral
end DifferentialGeometry

end
