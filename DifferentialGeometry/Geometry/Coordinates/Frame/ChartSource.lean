module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

@[expose] public section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem eventually_extChartAt_symm_mem_chartAt_source (α : M) :
    ∀ᶠ y in 𝓝 (extChartAt I α α), (extChartAt I α).symm y ∈ (chartAt H α).source := by
  have hsrc : (chartAt H α).source ∈ 𝓝 ((extChartAt I α).symm (extChartAt I α α)) := by
    rw [extChartAt_to_inv]
    exact (chartAt H α).open_source.mem_nhds (mem_chart_source H α)
  exact (continuousAt_extChartAt_symm (I := I) α).eventually hsrc

end DifferentialGeometry
