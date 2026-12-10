module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.PoincareStandardControl
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardComponentwise
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactCanonicalCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedModelGeometry
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature (admitsConstantPositiveSectionalCurvature
  admitsConstantPositiveSectionalCurvature_of_diffeomorph
  admitsConstantPositiveSectionalCurvature_standardThreeSphereLift)

def DiscardedComponentsRoundOrSphereProduct (D : ClosedOrientedManifold.{u} 3) : Prop :=
  ∀ C : ConnectedComponents D.Carrier,
    admitsConstantPositiveSectionalCurvature (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (D.component C).Carrier) ∨
      isSphereTwoTimesCircleFactor (D.component C)

theorem componentwisePositiveCurvatureOrSphereProduct_of_discardedComponentsRoundOrSphereProduct
    (D : ClosedOrientedManifold.{u} 3) (h : DiscardedComponentsRoundOrSphereProduct D) :
    componentwisePositiveCurvatureOrSphereProduct D := by
  intro C
  rcases h C with hp | hcy
  · exact ⟨[D.component C], fun F hF => by
      rw [List.mem_singleton] at hF
      subst hF
      exact Or.inl hp, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
  · exact ⟨[D.component C], fun F hF => by
      rw [List.mem_singleton] at hF
      subst hF
      exact Or.inr hcy, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.poincareStandardDiscarded_of_discardedComponentsRoundOrSphereProduct
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (h : DiscardedComponentsRoundOrSphereProduct E.discarded.toClosedOrientedManifold) :
    E.poincareStandardDiscarded :=
  EventData.MetricCutCapEvent.poincareStandardDiscarded_of_componentwisePositiveCurvatureOrSphereProduct
    E
    (componentwisePositiveCurvatureOrSphereProduct_of_discardedComponentsRoundOrSphereProduct
      E.discarded.toClosedOrientedManifold h)

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreObservationTower.discardedSideGeometry {P : ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} (T : Surgery.Topology.RetainedCoreObservationTower P g) : Prop :=
  ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
    DiscardedComponentsRoundOrSphereProduct
      ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreObservationTower.hasPoincareStandardDiscarded_of_discardedSideGeometry
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : Surgery.Topology.RetainedCoreObservationTower P g)
    (h : T.discardedSideGeometry) : T.hasPoincareStandardDiscarded :=
  fun n j => EventData.MetricCutCapEvent.poincareStandardDiscarded_of_discardedComponentsRoundOrSphereProduct
    _ (h n j)

theorem discardedComponentsRoundOrSphereProduct_standardThreeSphereLift :
    DiscardedComponentsRoundOrSphereProduct
      standardThreeSphereLift.{u}.toClosedOrientedManifold := by
  intro C
  exact Or.inl (admitsConstantPositiveSectionalCurvature_of_diffeomorph
    (M := standardThreeSphereLift.toClosedOrientedManifold.component C)
    (N := standardThreeSphereLift)
    ((standardThreeSphereLift.toClosedOrientedManifold.componentOrientedDiffeomorph C).1)
    admitsConstantPositiveSectionalCurvature_standardThreeSphereLift)

theorem discardedComponentsRoundOrSphereProduct_sphereTwoTimesCircleLift :
    DiscardedComponentsRoundOrSphereProduct
      sphereTwoTimesCircleLift.toClosedOrientedManifold := by
  intro C
  exact Or.inr (isSphereTwoTimesCircleFactor_of_orientedDiffeomorph
    ⟨sphereTwoTimesCircleLift.toClosedOrientedManifold.componentOrientedDiffeomorph C⟩
    isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift)

theorem discardedSideGeometry_empty (P : ThreeManifold.EventData.OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) :
    (Surgery.Topology.RetainedCoreObservationTower.empty P g).discardedSideGeometry :=
  fun n j => Fin.elim0 (Fin.cast (Surgery.Topology.RetainedCoreObservationTower.empty_eventCount P g n) j)

end DifferentialGeometry.RicciFlow.Surgery.Contract

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_discardedSideGeometry
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing)
    (h : T.discardedSideGeometry)
    (hextinct : Extinction.Families.towerExtinct T.toObservationTower) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_retainedCoreTower_cutCap M g T hbfr
    (T.hasPoincareStandardDiscarded_of_discardedSideGeometry h) hextinct

end DifferentialGeometry.RicciFlow.Surgery
