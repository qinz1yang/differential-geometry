module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import DifferentialGeometry.Topology.Manifold.ProductSectionEmbedding

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace Manifold

variable {𝕜 E F H K M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F K} {n : ℕ∞ω}
  [IsManifold I n M] [IsManifold J n N]

end Manifold
