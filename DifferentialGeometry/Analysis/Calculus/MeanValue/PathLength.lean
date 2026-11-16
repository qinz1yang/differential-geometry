module

public import DifferentialGeometry.Geometry.Comparison.MeanValue
import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ENNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end DifferentialGeometry.Analysis
