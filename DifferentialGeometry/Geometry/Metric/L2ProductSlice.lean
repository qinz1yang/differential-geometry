module

public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

theorem isometryEquiv_residual {N W : Type*} [MetricSpace N] [MetricSpace W]
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    Nonempty (W ≃ᵢ {x : N // (e x).fst = 0}) :=
  ⟨e.l2ProductSlice 0⟩

end DifferentialGeometry.Geometry.Metric
