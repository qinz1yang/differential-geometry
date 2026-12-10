module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs

@[expose] public section

set_option autoImplicit false

section

open Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def recast {g g' : SmoothRiemannianMetric I M} {r s : ℕ}
    (T : SmoothCcTensor g r s) : SmoothCcTensor g' r s where
  toSection := T.toSection
  hasCompactSupport := T.hasCompactSupport

@[simp] lemma recast_toSection
    {g g' : SmoothRiemannianMetric I M} {r s : ℕ} (T : SmoothCcTensor g r s) :
    (T.recast (g' := g')).toSection = T.toSection := rfl



end DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor

end
