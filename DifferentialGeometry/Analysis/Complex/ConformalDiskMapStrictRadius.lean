module

public import DifferentialGeometry.Analysis.Complex.StrictRadius
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.ConformalHarmonic
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.HarmonicConformalOrientation
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Order.LiminfSum
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Analysis.Complex.ConformalStrictRadius

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

theorem conformal_disk_map_strict_radius {f : ℂ → ℂ} {D Ω : Set ℂ} {x : ℂ} {r : ℝ}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hDense : D ⊆ closure Ω) (hf : ContDiffOn ℝ 2 f D)
    (hconf : ∀ z ∈ Ω, ConformalAt f z) (hx : x ∈ Ω)
    (hbound : ∀ z ∈ D, ‖f z‖ ≤ r) : ∀ z ∈ D, ‖f z‖ < r :=
  DifferentialGeometry.Analysis.norm_lt_of_contDiffOn_of_dense_conformalAt hD hconn hΩ hΩD
    hDense hf hconf hx hbound

end DifferentialGeometry.RicciFlow.LongTime
