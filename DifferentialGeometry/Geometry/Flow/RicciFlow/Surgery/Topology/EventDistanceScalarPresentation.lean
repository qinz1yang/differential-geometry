module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Topology.Metric.LipschitzExtension
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem scalar_data_transport
    {P Q : OrientedThreeStage.{u}} {α : Type u} [TopologicalSpace α]
    {U V : TopologicalSpace.Opens P.Carrier} (hU : U = V)
    {old old' : Set α} (hold : old = old')
    {g : SmoothRiemannianMetric ThreeModel U}
    {g' : SmoothRiemannianMetric ThreeModel V} (hg : HEq g g')
    {output output' : Q.Metric} (hout : output = output')
    {i : C(old, U)} {i' : C(old', V)} (hi : HEq i i')
    {o : C(old, Q.Carrier)} {o' : C(old', Q.Carrier)} (ho : HEq o o')
    {C : ℝ≥0}
    (h : ∀ (p : U) (N : ℝ≥0), ∃ G : Q.Carrier → ℝ,
      (∀ z : old, G (o z) =
        (min (riemannianEDistOf g (i z) p) (N : ℝ≥0∞)).toReal) ∧
      ∀ y z, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf output y z) :
    ∀ (p : V) (N : ℝ≥0), ∃ G : Q.Carrier → ℝ,
      (∀ z : old', G (o' z) =
        (min (riemannianEDistOf g' (i' z) p) (N : ℝ≥0∞)).toReal) ∧
      ∀ y z, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf output' y z := by
  cases hU
  cases hold
  cases eq_of_heq hg
  cases hout
  cases eq_of_heq hi
  cases eq_of_heq ho
  exact h

theorem MetricCutCapEvent.HasUniformDistanceScalar.oldTerminal_edist_le
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} {C : ℝ≥0}
    {E : MetricCutCapEvent P Q a s} (h : E.HasUniformDistanceScalar C)
    (z w : E.old) :
    riemannianEDistOf E.terminal.metric (E.oldTerminal z) (E.oldTerminal w) ≤
      (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric (E.oldOutput z) (E.oldOutput w) := by
  exact DifferentialGeometry.Topology.edist_le_of_forall_truncated_distance_lipschitz
    E.oldTerminal E.oldOutput
    (fun y z => riemannianEDistOf E.terminal.metric y z)
    (fun y z => riemannianEDistOf E.outputMetric y z)
    C (fun p => riemannianEDistOf_self E.terminal.metric p)
    (fun p N => h p N) z w

theorem MetricCutCapEvent.SamePresentation.hasUniformDistanceScalar
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ} {C : ℝ≥0}
    {E : MetricCutCapEvent P Q a s} {F : MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F) (h : E.HasUniformDistanceScalar C) :
    F.HasUniformDistanceScalar C := by
  cases R.incomingStage_eq
  cases R.outgoingStage_eq
  cases R.leftTime_eq
  cases R.eventTime_eq
  cases E
  cases F
  cases R.discarded_eq
  cases R.capped_eq
  cases eq_of_heq R.transition_heq
  exact scalar_data_transport (eq_of_heq R.terminalRegion_heq)
    (eq_of_heq R.old_heq) R.terminalMetric_heq (eq_of_heq R.outputMetric_heq)
    R.oldTerminal_heq R.oldOutput_heq h

end DifferentialGeometry.RicciFlow.Surgery.Topology
