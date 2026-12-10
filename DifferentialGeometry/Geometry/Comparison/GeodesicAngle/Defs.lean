module

public import DifferentialGeometry.Geometry.Comparison.CanonicalGermAngle
public import DifferentialGeometry.Geometry.Metric.GeodesicRepresentative

@[expose] public section

set_option autoImplicit false

open Set Filter Topology Metric

namespace Metric

variable {X : Type*} [MetricSpace X] {p : X}

noncomputable def GeodesicRepresentative.angle (σ τ : GeodesicRepresentative p) : ℝ :=
  DifferentialGeometry.Geometry.Comparison.germComparisonAngle 0 σ.path τ.path

class HasAnglesAt (p : X) : Prop where
  tendsto_angle : ∀ σ τ : GeodesicRepresentative p,
    Tendsto (fun z : ℝ × ℝ => DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature 0 z.1 z.2
      (dist (σ.path z.1) (τ.path z.2)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (σ.angle τ))

end Metric
