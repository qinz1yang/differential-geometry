module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
public import DifferentialGeometry.Topology.Connected.LevelComponentTransport

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem slice_level_point {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) (p : s.stage.Carrier) {ρ a b c : ℝ} (hρ : 0 < ρ)
    {y₁ y₂ : s.stage.Carrier} (hy₁ : y₁ ∈ riemannianBallOf s.metric p ρ)
    (hy₂ : y₂ ∈ riemannianBallOf s.metric p ρ)
    (h₁ : metricScalarAt s.metric y₁ ≤ a) (h₂ : b ≤ metricScalarAt s.metric y₂) (hac : a ≤ c)
    (hcb : c ≤ b) :
    ∃ z ∈ riemannianBallOf s.metric p ρ, metricScalarAt s.metric z = c ∧
      z ∈ connectedComponent p :=
  DifferentialGeometry.Topology.exists_level_point_between s.metric p hρ hy₁ hy₂ h₁ h₂ hac hcb

end DifferentialGeometry.RicciFlow.LongTime
