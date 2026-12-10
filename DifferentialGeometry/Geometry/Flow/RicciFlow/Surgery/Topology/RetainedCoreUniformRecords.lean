module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerExtinctionHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerWidthReconstruction
public import DifferentialGeometry.Topology.ThreeManifold.RetainedCoreUniformRecords
public import DifferentialGeometry.Analysis.ODE.DiniComparison
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real

@[expose] public section

open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Analysis.ODE

set_option autoImplicit false

noncomputable section

open Set Filter
open Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

def ObservationTower.UniformScalarComparisonsAbove {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (c A : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
    ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      ∃ W : ℝ → ℝ,
        ScalarComparisonHypotheses c (T.observe b hb.le).horizon
          (T.observe b hb.le).eventTimes W ∧ W 0 ≤ A

def ObservationTower.UniformSlopeBoundsAbove {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (c A : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
    ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      ∃ W : ℝ → ℝ,
        (∀ t ∈ Icc 0 (T.observe b hb.le).horizon, 0 ≤ W t) ∧
        (∀ t ∈ Icc 0 (T.observe b hb.le).horizon, t ∉ (T.observe b hb.le).eventTimes →
          ContinuousWithinAt W (Icc 0 (T.observe b hb.le).horizon) t) ∧
        (∀ t ∈ Ico 0 (T.observe b hb.le).horizon, ContinuousWithinAt W (Ici t) t) ∧
        (∀ e ∈ (T.observe b hb.le).eventTimes,
          (W e : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] e)) ∧
        (∀ t ∈ Ico 0 (T.observe b hb.le).horizon, t ∉ (T.observe b hb.le).eventTimes →
          DifferentialGeometry.Topology.ThreeManifold.UpperRightDiniSlopeBound W c t) ∧
        W 0 ≤ A

theorem ObservationTower.uniformRecordsAbove_iff_uniformScalarComparisonsAbove
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ} :
    T.UniformRecordsAbove c A ↔ T.UniformScalarComparisonsAbove c A := by
  constructor
  · intro h b hb hlt terminal
    obtain ⟨R⟩ := h b hb hlt terminal
    exact ⟨R.value, R.hypotheses, R.initial_le⟩
  · intro h b hb hlt terminal
    obtain ⟨W, hW, hinit⟩ := h b hb hlt terminal
    exact ⟨{ value := W, hypotheses := hW, initial_le := hinit }⟩

theorem ObservationTower.uniformRecordsAbove_iff_isEmpty_above_threshold
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ} :
    T.UniformRecordsAbove c A ↔
      ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
        IsEmpty ((T.observe b hb.le).stage
          (Fin.last (T.observe b hb.le).eventCount)).Carrier :=
  ⟨fun h b hb hlt => (T.records_iff_empty_of_threshold_lt b hb.le hlt).mp (h b hb hlt),
    T.uniformRecordsAbove_of_records_vacuous⟩

theorem ObservationTower.not_uniformRecordsAbove_of_nonempty_above_threshold
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ}
    (h : ∃ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b ∧
      Nonempty ((T.observe b hb.le).stage
        (Fin.last (T.observe b hb.le).eventCount)).Carrier) :
    ¬ T.UniformRecordsAbove c A := by
  rintro hrec
  obtain ⟨b, hb, hlt, hne⟩ := h
  exact hne.elim fun x =>
    (T.uniformRecordsAbove_iff_isEmpty_above_threshold.mp hrec b hb hlt).false x

theorem ObservationTower.uniformRecordsAbove_of_uniformSlopeBoundsAbove
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) {c A : ℝ}
    (hc : 0 < c) (h : T.UniformSlopeBoundsAbove c A) : T.UniformRecordsAbove c A := by
  rw [T.uniformRecordsAbove_iff_uniformScalarComparisonsAbove]
  intro b hb hlt terminal
  obtain ⟨W, hnonneg, hcont, hrcont, hjump, hslope, hinit⟩ := h b hb hlt terminal
  refine ⟨W, DifferentialGeometry.Analysis.ODE.scalarComparisonHypotheses_of_slopeBound hc (by simpa using hb)
    (EventData.ObservedHistory.eventTimes_finite (T.observe b hb.le))
    (EventData.ObservedHistory.eventTimes_subset_Ioc (T.observe b hb.le))
    hnonneg hcont hrcont hjump hslope, hinit⟩

theorem observedComparisonRecord_nonempty_of_slopeBound {H : EventData.ObservedHistory.{u}} {c A : ℝ}
    {W : ℝ → ℝ} (hc : 0 < c) (hH : 0 < H.horizon)
    (hnonneg : ∀ t ∈ Icc 0 H.horizon, 0 ≤ W t)
    (hcont : ∀ t ∈ Icc 0 H.horizon, t ∉ H.eventTimes →
      ContinuousWithinAt W (Icc 0 H.horizon) t)
    (hrcont : ∀ t ∈ Ico 0 H.horizon, ContinuousWithinAt W (Ici t) t)
    (hjump : ∀ e ∈ H.eventTimes, (W e : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] e))
    (hslope : ∀ t ∈ Ico 0 H.horizon, t ∉ H.eventTimes → DifferentialGeometry.Topology.ThreeManifold.UpperRightDiniSlopeBound W c t)
    (hinit : W 0 ≤ A) :
    Nonempty (Extinction.Families.ObservedComparisonRecord H c A) :=
  ⟨{ value := W
     hypotheses := DifferentialGeometry.Analysis.ODE.scalarComparisonHypotheses_of_slopeBound hc hH
       (EventData.ObservedHistory.eventTimes_finite H) (EventData.ObservedHistory.eventTimes_subset_Ioc H)
       hnonneg hcont hrcont hjump hslope
     initial_le := hinit }⟩

theorem ObservationTower.uniformRecordsAbove_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    [hP : IsEmpty P.Carrier] (g : P.Metric) (c A : ℝ) :
    (RetainedCoreObservationTower.empty P g).toObservationTower.UniformRecordsAbove c A :=
  ObservationTower.uniformRecordsAbove_of_records_vacuous _
    (fun b hb _ => by
      have h0 : IsEmpty (((RetainedCoreObservationTower.empty P g).toObservationTower.observe 0
          le_rfl).stage
          (Fin.last ((RetainedCoreObservationTower.empty P g).toObservationTower.observe 0
            le_rfl).eventCount)).Carrier :=
        ⟨fun x => hP.false x⟩
      exact @ObservationTower.empty_absorbing P g
        ((RetainedCoreObservationTower.empty P g).toObservationTower) 0 b le_rfl hb.le hb.le h0)

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hasCoreCompatibleObservationTower_of_retainedCoreTower_uniformRecordsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (hrec : T.toObservationTower.UniformRecordsAbove c A) :
    hasCoreCompatibleObservationTower M g :=
  hasCoreCompatibleObservationTower_of_retainedCoreTower_cutCap M g T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_uniformRecordsAbove hrec)

theorem hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (hrec : T.toObservationTower.UniformRecordsAbove c A) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_cutCap M g T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_uniformRecordsAbove hrec)

theorem hasExtinctObservationTower_of_retainedCoreTower_uniformScalarComparisonsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (h : T.toObservationTower.UniformScalarComparisonsAbove c A) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl
    (T.toObservationTower.uniformRecordsAbove_iff_uniformScalarComparisonsAbove.mpr h)

theorem hasExtinctObservationTower_of_retainedCoreTower_uniformSlopeBoundsAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (hc : 0 < c) (h : T.toObservationTower.UniformSlopeBoundsAbove c A) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl
    (T.toObservationTower.uniformRecordsAbove_of_uniformSlopeBoundsAbove hc h)

theorem hasExtinctObservationTower_of_retainedCoreTower_isEmpty_above_threshold
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (h : ∀ (b : ℝ) (hb : 0 < b), extinctionThreshold c A < b →
      (T.toObservationTower.observe b hb.le).IsExtinctAtHorizon) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl
    (T.toObservationTower.uniformRecordsAbove_iff_isEmpty_above_threshold.mpr h)

end DifferentialGeometry.RicciFlow.Surgery
