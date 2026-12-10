module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.InitialScalarBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.SlabScalarLowerBarrier
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

public section

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Curvature

theorem InitialIdentification.metricScalarAt_map {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {H : EventData.ObservedHistory.{u}} (d : InitialIdentification P g H) (x : P.Carrier) :
    metricScalarAt (H.initialMetric 0) (d.map x) = metricScalarAt g x := by
  have hmetric : g = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.initialMetric 0) d.map := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
    exact (d.metric_eq y v w).symm
  have h := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricScalarAt_pullback
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.initialMetric 0) d.map x
  rw [← hmetric] at h
  exact h.symm

theorem InitialIdentification.stageZero_scalarLowerBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {H : EventData.ObservedHistory.{u}} (d : InitialIdentification P g H) {c : ℝ}
    (h : Extinction.Families.InitialScalarBarrier g c) :
    ∀ y : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + c)) ≤ metricScalarAt (H.initialMetric 0) y := by
  intro y
  obtain ⟨x, rfl⟩ := d.map.toEquiv.surjective y
  have hmap : metricScalarAt (H.initialMetric 0) (d.map.toEquiv x) = metricScalarAt g x :=
    d.metricScalarAt_map x
  rw [hmap, H.time_zero, zero_add]
  exact h x

theorem InitialIdentification.historyScalarLowerBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {H : EventData.ObservedHistory.{u}} (d : InitialIdentification P g H) {parameters : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {c : ℝ} (hc : 0 < c) (h : Extinction.Families.InitialScalarBarrier g c) :
    Extinction.Families.HistoryScalarLowerBound H c :=
  (DifferentialGeometry.RicciFlow.historyScalarLowerBound_of_history cutoff hc
    (d.stageZero_scalarLowerBound h)).1

theorem ObservationTower.historyScalarLowerBound_of_initialScalarBarrier
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c) (h : Extinction.Families.InitialScalarBarrier g c) :
    ∀ (b : ℝ) (hb : 0 < b), Extinction.Families.HistoryScalarLowerBound (T.observe b hb.le) c :=
  fun b hb => (T.observeInitial b hb.le).historyScalarLowerBound (cutoff b hb) hc h

end DifferentialGeometry.RicciFlow.Surgery.Topology
