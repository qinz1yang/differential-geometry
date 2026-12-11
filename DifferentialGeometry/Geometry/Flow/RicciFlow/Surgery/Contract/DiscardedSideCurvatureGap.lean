module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.DiscardedSideGeometry
public import DifferentialGeometry.Topology.Manifold.ComponentDiffeomorph
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature (admitsConstantPositiveSectionalCurvature
  constantPositiveSectionalCurvatureMetric)

universe u

theorem isStandardFactor_of_constantPositiveSectionalCurvature
    {M : ConnectedClosedOrientedManifold.{u} 3} {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M.Carrier}
    (hg : constantPositiveSectionalCurvatureMetric g) : isStandardFactor M :=
  DifferentialGeometry.Geometry.Metric.isStandardFactor_of_admitsConstantPositiveSectionalCurvature (M := M) ⟨g, hg⟩

theorem isStandardFactor_component_of_discardedComponentsRoundOrSphereProduct
    (D : ClosedOrientedManifold.{u} 3) (h : DiscardedComponentsRoundOrSphereProduct D)
    (C : ConnectedComponents D.Carrier) : isStandardFactor (D.component C) :=
  (h C).elim
    (fun hp => DifferentialGeometry.Geometry.Metric.isStandardFactor_of_admitsConstantPositiveSectionalCurvature (M := D.component C) hp)
    isStandardFactor_of_isSphereTwoTimesCircleFactor

theorem componentwiseStandardFactor_of_discardedComponentsRoundOrSphereProduct
    (D : ClosedOrientedManifold.{u} 3) (h : DiscardedComponentsRoundOrSphereProduct D) :
    D.componentwiseStandardFactor :=
  D.componentwiseStandardFactor_iff.mpr
    fun C => isStandardFactor_component_of_discardedComponentsRoundOrSphereProduct D h C

theorem poincareControlled_of_discardedComponentsRoundOrSphereProduct
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
    (h : DiscardedComponentsRoundOrSphereProduct E.discarded) : E.poincareControlled :=
  E.poincareControlled_of_componentwiseConnectedSumStandardFactor
    (componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor E.discarded
      (componentwiseStandardFactor_of_discardedComponentsRoundOrSphereProduct E.discarded h))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.finite_discardedComponents {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) : Finite (ConnectedComponents E.discarded.Carrier) :=
  ClosedOrientedManifold.finite_components E.discarded.toClosedOrientedManifold

end DifferentialGeometry.RicciFlow.Surgery.Contract
