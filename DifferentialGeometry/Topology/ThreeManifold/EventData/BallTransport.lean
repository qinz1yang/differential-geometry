module

public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u

theorem metricBall_heq {P Q : OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hPQ : P = Q) (hgh : HEq g h) {p x : P.Carrier} {q y : Q.Carrier}
    (hpq : HEq p q) (hxy : HEq x y) (r : ℝ) :
    x ∈ DifferentialGeometry.riemannianBallOf g p r ↔
      y ∈ DifferentialGeometry.riemannianBallOf h q r := by
  subst Q
  cases hgh
  cases hpq
  cases hxy
  rfl

theorem ballVolume_heq {P Q : OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hPQ : P = Q) (hgh : HEq g h) {p : P.Carrier} {q : Q.Carrier}
    (hpq : HEq p q) (r : ℝ) :
    DifferentialGeometry.Geometry.Collapse.ballVolume g p r =
      DifferentialGeometry.Geometry.Collapse.ballVolume h q r := by
  subst Q
  cases hgh
  cases hpq
  rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage
