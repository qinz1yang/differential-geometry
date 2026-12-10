module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapFrameReversing
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BoundaryFrameReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCappingCompletion
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCapInstance
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (standardNeckCapSum_false_apply)

attribute [local instance] Topology.ThreeManifold.Surgery.threeBallChartedSpace Topology.ThreeManifold.Surgery.threeBall_isManifold

theorem SmoothCutCapTransition.boundaryFrameReversing_of_attaching_eq_refl
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : ∀ b, X.attaching b = Diffeomorph.refl (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (hout : (SphericalTubeSystem.ofSmoothCutCapTransition X)
      |>.outwardNormalFirstIsStandardSphereOrientation) :
    X.boundaryFrameReversing :=
  (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.boundaryFrameReversing_iff_attachingFrameReversing
    X hout).mpr
    (X.attachingFrameReversing_of_attaching_eq_refl h)

theorem MetricCutCapEvent.hasCutCapCompletion_of_attaching_eq_refl
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (h : ∀ b, E.transition.attaching b = Diffeomorph.refl (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (hout : (SphericalTubeSystem.ofSmoothCutCapTransition E.transition)
      |>.outwardNormalFirstIsStandardSphereOrientation) :
    E.hasCutCapCompletion :=
  E.transition.nonempty_smoothCutCapCompletion_of_attaching_eq_refl h hout

theorem RetainedCoreEvent.toMetricCutCapEvent_hasCutCapCompletion_of_attaching_eq_refl
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : RetainedCoreEvent P Q a s)
    (h : ∀ b, E.transition.attaching b = Diffeomorph.refl (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (hout : (SphericalTubeSystem.ofSmoothCutCapTransition E.transition)
      |>.outwardNormalFirstIsStandardSphereOrientation) :
    E.toMetricCutCapEvent.hasCutCapCompletion :=
  E.transition.nonempty_smoothCutCapCompletion_of_attaching_eq_refl h hout

theorem RetainedCoreHistory.boundaryFrameReversing_of_attaching_eq_refl
    (H : RetainedCoreHistory.{u})
    (h : ∀ (i : Fin H.eventCount) (b : (H.coreEvent i).transition.trace.tubes.Boundary),
      (H.coreEvent i).transition.attaching b = Diffeomorph.refl (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (hout : ∀ i : Fin H.eventCount,
      (SphericalTubeSystem.ofSmoothCutCapTransition (H.coreEvent i).transition)
        |>.outwardNormalFirstIsStandardSphereOrientation) :
    ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing :=
  fun i => (H.coreEvent i).transition.boundaryFrameReversing_of_attaching_eq_refl (h i) (hout i)

end DifferentialGeometry.RicciFlow.Surgery.Topology
