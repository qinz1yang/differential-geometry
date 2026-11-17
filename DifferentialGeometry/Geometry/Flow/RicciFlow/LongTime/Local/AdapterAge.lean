module

public import DifferentialGeometry.Analysis.Calculus.SelectionScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem half_le_age_ratio {a₀ s t Q B : ℝ} (has : 0 < a₀ + s) (hQ : 0 < Q)
    (hB : 2 * B ≤ (a₀ + s) * Q) (ht : s - B / Q ≤ t) :
    1 / 2 ≤ (a₀ + t) / (a₀ + s) := by
  rw [le_div_iff₀ has]
  have hBQ : B / Q ≤ (a₀ + s) / 2 := by
    rw [div_le_iff₀ hQ]
    linarith
  linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology
