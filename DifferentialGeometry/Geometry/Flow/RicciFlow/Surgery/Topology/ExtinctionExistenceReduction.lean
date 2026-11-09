module

public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.TowerWidthExtinction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedWidthDini
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.ObservedComparisonRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.Width
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreExtinctHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreUniformRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.InitialScalarBarrier
public import DifferentialGeometry.Geometry.Curvature.ScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurgeryContinuationTower

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_initialScalarBarrier_of_compact
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M] [CompactSpace M] [T2Space M]
    [Nonempty M] (g : SmoothRiemannianMetric ThreeModel M) :
    ∃ c : ℝ, 0 < c ∧ InitialScalarBarrier g c := by
  obtain ⟨c, hc, hbar⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_pos_scalarBarrier_of_compact
      (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt g x)
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth g).continuous
  exact ⟨c, hc, hbar⟩

theorem exists_initialScalarBarrier_of_connectedClosedOrientedManifold
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) :
    ∃ c : ℝ, 0 < c ∧ InitialScalarBarrier g c :=
  letI : Nonempty M.Carrier := M.connected.toNonempty
  exists_initialScalarBarrier_of_compact g

def RetainedCoreObservationTower.HasUniformHistoryScalarLowerBound
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (c : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b),
    HistoryScalarLowerBound (T.toObservationTower.observe b hb.le) c

def HasMorganTianExtinctionInput (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (T : RetainedCoreObservationTower P g) (parameters : ℝ → CutoffParameters)
    (_cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.toObservationTower.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b))
    (c : ℝ),
    0 < c ∧ T.hasBoundaryFrameReversing ∧ T.hasPoincareStandardDiscarded ∧
      T.HasUniformHistoryScalarLowerBound c

def HasUniformRecordsSurgeryTower (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (T : RetainedCoreObservationTower P g) (c A : ℝ),
    T.hasBoundaryFrameReversing ∧ T.hasPoincareStandardDiscarded ∧
      T.toObservationTower.UniformRecordsAbove c A

theorem hasSurgeryContinuationTower_of_isEmpty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) : HasSurgeryContinuationTower P g := by
  obtain ⟨q⟩ := nonempty_cutoffParameters
  refine ⟨RetainedCoreObservationTower.empty P g, fun _ => q, ?_,
    (fun _ j => Fin.elim0 j), (fun _ j => Fin.elim0 j)⟩
  intro b hb i
  exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_observe_eventCount P g b hb.le) i)

theorem hasMorganTianExtinctionInput_of_isEmpty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) : HasMorganTianExtinctionInput P g := by
  obtain ⟨q⟩ := nonempty_cutoffParameters
  refine ⟨RetainedCoreObservationTower.empty P g, fun _ => q, ?_, 1, one_pos,
    (fun _ j => Fin.elim0 j), (fun _ j => Fin.elim0 j), ?_⟩
  · intro b hb i
    exact Fin.elim0 (Fin.cast (RetainedCoreObservationTower.empty_observe_eventCount P g b hb.le) i)
  · intro b hb
    exact fun _ _ x => (hP.false x).elim

theorem hasUniformRecordsSurgeryTower_of_isEmpty (P : OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) : HasUniformRecordsSurgeryTower P g :=
  ⟨RetainedCoreObservationTower.empty P g, 1, 1, (fun _ j => Fin.elim0 j),
    (fun _ j => Fin.elim0 j), ObservationTower.uniformRecordsAbove_empty P g 1 1⟩

theorem hasMorganTianExtinctionInput_of_hasSurgeryContinuationTower
    {P : OrientedThreeStage.{u}} [Nonempty P.Carrier] {g : P.Metric}
    (h : HasSurgeryContinuationTower P g) : HasMorganTianExtinctionInput P g := by
  obtain ⟨T, parameters, cutoff, hbfr, hctrl⟩ := h
  obtain ⟨c, hc, hbarrier⟩ := exists_initialScalarBarrier_of_compact g
  exact ⟨T, parameters, cutoff, c, hc, hbfr, hctrl,
    T.toObservationTower.historyScalarLowerBound_of_initialScalarBarrier
      parameters cutoff hc hbarrier⟩

theorem hasExtinctRetainedCoreHistory_of_hasUniformRecordsSurgeryTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : HasUniformRecordsSurgeryTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g) :
    HasExtinctRetainedCoreHistory M g := by
  obtain ⟨T, _c, _A, hbfr, hctrl, hrec⟩ := h
  exact RetainedCoreObservationTower.hasExtinctRetainedCoreHistory M T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_uniformRecordsAbove hrec)

theorem hasUniformRecordsSurgeryTower_of_hasMorganTianExtinctionInput
    {P : OrientedThreeStage.{u}} [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier]
    {g : P.Metric} (h : HasMorganTianExtinctionInput P g) :
    HasUniformRecordsSurgeryTower P g := by
  obtain ⟨T, parameters, cutoff, c, hc, hbfr, hctrl, hscalar⟩ := h
  obtain ⟨Γ₀, hrec⟩ := T.toObservationTower.uniformRecordsAbove_of_scalarLowerBound
    parameters cutoff hc hscalar
  exact ⟨T, c, Extinction.Width.familyMaximum g Γ₀.1, hbfr, hctrl, hrec⟩

theorem hasExtinctRetainedCoreHistory_of_hasMorganTianExtinctionInput
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    [SimplyConnectedSpace M.Carrier]
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : HasMorganTianExtinctionInput
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g) :
    HasExtinctRetainedCoreHistory M g :=
  letI : ConnectedSpace (OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold).Carrier := M.connected
  letI : SimplyConnectedSpace (OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold).Carrier := inferInstanceAs (SimplyConnectedSpace M.Carrier)
  hasExtinctRetainedCoreHistory_of_hasUniformRecordsSurgeryTower M g
    (hasUniformRecordsSurgeryTower_of_hasMorganTianExtinctionInput h)

end DifferentialGeometry.RicciFlow.Surgery.Topology
