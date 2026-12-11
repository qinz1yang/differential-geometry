module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Width.HistoryWidthJumpComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.ObservedWidthDini
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.WidthDeformation

@[expose] public section

noncomputable section

open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Analysis.ODE

open Set Filter
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Width

open Surgery.Topology
open DifferentialGeometry.RicciFlow.Extinction.Families

universe u

def HistoryWidthEventJumpFrontier (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) : Prop :=
  ∀ i : Fin H.eventCount,
    ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) ≤
      liminf (fun t : Icc (0 : ℝ) H.horizon =>
        ENNReal.ofReal (historyWidth H h0 terminal t))
        (𝓝[<] (historyStageTime H i.succ))

def HistoryWidthIncrementFrontier (H : EventData.ObservedHistory.{u}) : Prop :=
  (∀ (i : Fin H.eventCount)
      (p : ConnectedComponents (H.stage i.castSucc).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier),
      ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ ε > 0, ∃ δ > 0,
        ∀ h ∈ Ioo (0 : ℝ) δ, t + h < H.time i.succ →
          (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
              ((H.event i).incoming.flow.metric (t + h)) p hSC -
            DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
              ((H.event i).incoming.flow.metric t) p hSC) / h ≤
            -2 * Real.pi - componentHalfScalar (H.stage i.castSucc)
              (H.event i).incoming.flow p t *
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
                ((H.event i).incoming.flow.metric t) p hSC + ε) ∧
  (∀ (hfin : H.time (Fin.last H.eventCount) < H.horizon)
      (p : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (hSC : SimplyConnectedSpace
        ((H.stage (Fin.last H.eventCount)).component p).Carrier),
      ∀ t ∈ Ico (H.time (Fin.last H.eventCount)) H.horizon, ∀ ε > 0, ∃ δ > 0,
        ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ H.horizon →
          (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
              ((H.finalSlab hfin).flow.metric (t + h)) p hSC -
            DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
              ((H.finalSlab hfin).flow.metric t) p hSC) / h ≤
            -2 * Real.pi - componentHalfScalar (H.stage (Fin.last H.eventCount))
              (H.finalSlab hfin).flow p t *
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
                ((H.finalSlab hfin).flow.metric t) p hSC + ε)

def HistoryWidthDiniFrontier (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (c : ℝ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) H.horizon, t ∉ H.eventTimes →
    UpperRightDiniLE (Families.observedHistoryWidthValue H h0 terminal) t
      (-2 * Real.pi + 3 * Families.observedHistoryWidthValue H h0 terminal t / (4 * (t + c)))

theorem historyWidthEventJumpFrontier_of_childComparison (H : EventData.ObservedHistory.{u})
    (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (hchild : ∀ i : Fin H.eventCount, ChildComparisonData (cutoff i)) :
    HistoryWidthEventJumpFrontier H h0 terminal :=
  fun i => historyWidth_event_jump_of_childComparison H parameters cutoff h0 terminal i (hchild i)

theorem historyWidthIncrementFrontier_of_rampDeformation (H : EventData.ObservedHistory.{u})
    (hinc : ∀ (i : Fin H.eventCount)
      (p : ConnectedComponents (H.stage i.castSucc).Carrier)
      (_hSC : SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier),
      ComponentInteriorRampDeformation (H.stage i.castSucc) (H.time i.castSucc)
        (H.time i.succ) (H.event i).incoming.lt p)
    (hclosed : ∀ (hfin : H.time (Fin.last H.eventCount) < H.horizon)
      (p : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (_hSC : SimplyConnectedSpace
        ((H.stage (Fin.last H.eventCount)).component p).Carrier),
      ComponentInteriorRampDeformation (H.stage (Fin.last H.eventCount))
        (H.time (Fin.last H.eventCount)) H.horizon (H.finalSlab hfin).lt p) :
    HistoryWidthIncrementFrontier H :=
  ⟨fun i p hSC => Families.incoming_component_incrementBound_of_rampFamilyDeformation
      (H.event i).incoming p hSC (hinc i p hSC),
    fun hfin p hSC => Families.closed_component_incrementBound_of_rampFamilyDeformation
      (H.finalSlab hfin) p hSC (hclosed hfin p hSC)⟩

theorem historyWidthDiniFrontier_of_incrementFrontier (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c : ℝ} (hc : 0 < c) (hscalar : Families.HistoryScalarLowerBound H c)
    (hincrement : HistoryWidthIncrementFrontier H) :
    HistoryWidthDiniFrontier H h0 terminal c :=
  Families.observedHistoryWidthValue_upperRightDiniLE_of_slabIncrementBounds H h0 terminal hc hscalar
    hincrement.1 hincrement.2

theorem observedComparisonRecord_of_historyWidthFrontiers (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c A : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hinitial : historyWidth H h0 terminal (historyStageTime H 0) ≤ A)
    (hjump : HistoryWidthEventJumpFrontier H h0 terminal)
    (hdini : HistoryWidthDiniFrontier H h0 terminal c) :
    Nonempty (Families.ObservedComparisonRecord H c A) :=
  Families.observedComparisonRecord_of_historyWidth H h0 terminal hc hHpos hinitial
    (fun t ht => Families.observedHistoryWidthValue_not_event_continuousAt H h0 terminal t ht)
    (fun i _ => historyWidth_rightContinuousAt_event H h0 terminal i)
    hjump hdini

theorem scalarComparisonHypotheses_of_historyWidthFrontiers (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hjump : HistoryWidthEventJumpFrontier H h0 terminal)
    (hdini : HistoryWidthDiniFrontier H h0 terminal c) :
    ∃ W : ℝ → ℝ, ScalarComparisonHypotheses c H.horizon H.eventTimes W :=
  ⟨_, (observedComparisonRecord_of_historyWidthFrontiers H h0 terminal hc hHpos le_rfl
    hjump hdini).some.hypotheses⟩

theorem scalarWeightedWidth_antitoneOn_of_historyWidthFrontiers (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hjump : HistoryWidthEventJumpFrontier H h0 terminal)
    (hdini : HistoryWidthDiniFrontier H h0 terminal c) :
    ∃ W : ℝ → ℝ, AntitoneOn (scalarWeightedWidth c W) (Icc 0 H.horizon) := by
  obtain ⟨W, h⟩ :=
    scalarComparisonHypotheses_of_historyWidthFrontiers H h0 terminal hc hHpos hjump hdini
  exact ⟨W, scalarWeightedWidth_antitoneOn h⟩

theorem observedComparisonRecord_of_childComparison_of_incrementFrontier
    (H : EventData.ObservedHistory.{u}) (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c A : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hscalar : Families.HistoryScalarLowerBound H c)
    (hinitial : historyWidth H h0 terminal (historyStageTime H 0) ≤ A)
    (hchild : ∀ i : Fin H.eventCount, ChildComparisonData (cutoff i))
    (hincrement : HistoryWidthIncrementFrontier H) :
    Nonempty (Families.ObservedComparisonRecord H c A) :=
  observedComparisonRecord_of_historyWidthFrontiers H h0 terminal hc hHpos hinitial
    (historyWidthEventJumpFrontier_of_childComparison H parameters cutoff h0 terminal hchild)
    (historyWidthDiniFrontier_of_incrementFrontier H h0 terminal hc hscalar hincrement)

theorem historyWidthEventJumpFrontier_of_eventCount_eq_zero (H : EventData.ObservedHistory.{u})
    (hcount : H.eventCount = 0)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    HistoryWidthEventJumpFrontier H h0 terminal :=
  fun i => Fin.elim0 (hcount ▸ i)

theorem historyWidthEventJumpFrontier_atZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (h0 : ∀ c : ConnectedComponents ((EventData.ObservedHistory.atZero P g).stage 0).Carrier,
      SimplyConnectedSpace (((EventData.ObservedHistory.atZero P g).stage 0).component c).Carrier)
    (terminal : ConnectedComponents ((EventData.ObservedHistory.atZero P g).stage
      (Fin.last (EventData.ObservedHistory.atZero P g).eventCount)).Carrier) :
    HistoryWidthEventJumpFrontier (EventData.ObservedHistory.atZero P g) h0 terminal :=
  fun i => Fin.elim0 i

theorem historyWidthIncrementFrontier_atZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    HistoryWidthIncrementFrontier (EventData.ObservedHistory.atZero P g) := by
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  intro hfin
  exact absurd hfin (lt_irrefl 0)

theorem historyWidthDiniFrontier_atZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (h0 : ∀ c : ConnectedComponents ((EventData.ObservedHistory.atZero P g).stage 0).Carrier,
      SimplyConnectedSpace (((EventData.ObservedHistory.atZero P g).stage 0).component c).Carrier)
    (terminal : ConnectedComponents ((EventData.ObservedHistory.atZero P g).stage
      (Fin.last (EventData.ObservedHistory.atZero P g).eventCount)).Carrier) (c : ℝ) :
    HistoryWidthDiniFrontier (EventData.ObservedHistory.atZero P g) h0 terminal c := by
  intro t ht
  exact absurd ht.2 (not_lt_of_ge ht.1)

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Width
