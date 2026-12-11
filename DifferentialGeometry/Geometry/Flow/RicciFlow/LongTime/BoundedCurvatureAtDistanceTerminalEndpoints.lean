module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Scaling.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem endpoint_scalar_eq_limit {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (A : P.ClosedSlab a s)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    metricScalarAt (A.endpointTerminalLimitMetric P).metric x = A.flow.scalar s x.val :=
  RicciRestriction.metricScalarAt_restrictOpen _ _ _

theorem endpoint_ball_subset_of_scaled_limit_ball {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {a s : ℝ} (A : P.ClosedSlab a s) {Q : ℝ} (hQ : 0 < Q)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (U : Set P.Carrier)
    {Rad r : ℝ} (hr : Real.sqrt Q * r ≤ Rad)
    (hU : ∀ y ∈ riemannianBallOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x
      Rad, y.val ∈ U) :
    riemannianBallOf (A.flow.metric s) x.val r ⊆ U := by
  let U' : Set ((A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :=
    {y | y.val ∈ U}
  have hU' : riemannianBallOf (scaleMetric Q hQ
      (A.endpointTerminalLimitMetric P).metric) x Rad ⊆ U' := by
    intro y hy
    exact hU y hy
  have hsub : riemannianBallOf (A.endpointTerminalLimitMetric P).metric x r ⊆ U' :=
    DifferentialGeometry.riemannianBallOf_subset_of_scaled_ball
      (A.endpointTerminalLimitMetric P).metric hQ hr hU'
  intro w hw
  have hmem : w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := by
    change w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
    rw [A.terminalRegularRegion_eq_univ P]
    trivial
  have hw' : riemannianEDistOf (A.endpointTerminalLimitMetric P).metric x ⟨w, hmem⟩ <
      ENNReal.ofReal r := by
    rw [A.riemannianEDistOf_endpointTerminalLimitMetric]
    exact hw
  exact hsub hw'

end DifferentialGeometry.RicciFlow.LongTime
