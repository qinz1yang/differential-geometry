module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricExistence

open DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {T : ℝ}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.smoothUpTo_flowTo (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T) :
    P.MetricSmoothUpTo F.S.metric (Ico 0 T) := by
  have hj := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    F.S.metric (Ico 0 T) F.joint
  intro p t ht
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hb : 0 < b := ht.1.trans_lt htb
  obtain ⟨U, hU, hpU, hUbase, V, hV, htV, A, hA, hEq⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.MetricSmoothUpTo.of_contMDiffOn_Ico P F.S.metric hb hbT hj p t ⟨ht.1, htb.le⟩
  refine ⟨U, hU, hpU, hUbase, V ∩ Iio b, hV.inter isOpen_Iio,
    ⟨htV, htb⟩, A, ?_, ?_⟩
  · intro i j
    exact (hA i j).mono (Set.prod_mono inter_subset_left subset_rfl)
  · intro s hs x hx i j
    exact hEq s ⟨hs.1.1, hs.2.1, hs.1.2.le⟩ x hx i j

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.incomingSlabOfFlowTo (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T) :
    P.IncomingSlab 0 T where
  lt := F.time_pos
  flow := F.S
  equation := F.isSolution
  smoothUpTo := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.smoothUpTo_flowTo F

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.incomingSlabOfFlowTo_metric (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T)
    (t : ℝ) : (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.incomingSlabOfFlowTo F).flow.metric t = F.S.metric t := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.incomingSlabOfFlowTo_initial (F : FlowTo (I := ThreeModel) (M := P.Carrier) g T) :
    (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.incomingSlabOfFlowTo F).flow.metric 0 = g := F.start

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.singularEndpoint_of_maximal {a s : ℝ}
    (G : P.IncomingSlab a s) (hmax : isMaximalAtTerminalTime G.flow a s) :
    G.SingularEndpoint := by
  intro L hL d hd
  obtain ⟨b, hdb, hbs⟩ := exists_between hd.2
  have hab : a < b := hd.1.trans_lt hdb
  obtain ⟨K, hK, hbound⟩ := (G.closedPrefix b hab hbs).curvature_bound P
  have hunbounded := rmUnbounded_of_maximal (I := ThreeModel) (by simp)
    G.equation hmax (rm04Realizes_metric G.flow)
  obtain ⟨t, x, hat, hts, hN⟩ := hunbounded (max (L ^ 2) (K ^ 2))
  have hN0 : 0 ≤ curvatureNormSq G.flow G.flow.rm04 t x :=
    (sq_nonneg L).trans ((le_max_left _ _).trans hN.le)
  have hroot : Real.sqrt (curvatureNormSq G.flow G.flow.rm04 t x) ^ 2 =
      curvatureNormSq G.flow G.flow.rm04 t x := Real.sq_sqrt hN0
  have hlate : b < t := by
    by_contra ht
    have hB := hbound t ⟨hat, le_of_not_gt ht⟩ x
    change Real.sqrt (curvatureNormSq G.flow G.flow.rm04 t x) ≤ K at hB
    have hNK := (le_max_right (L ^ 2) (K ^ 2)).trans_lt hN
    have hNsq : curvatureNormSq G.flow G.flow.rm04 t x ≤ K ^ 2 := by
      calc curvatureNormSq G.flow G.flow.rm04 t x
          = Real.sqrt (curvatureNormSq G.flow G.flow.rm04 t x) ^ 2 :=
            (Real.sq_sqrt hN0).symm
        _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
    exact (not_le_of_gt hNK) hNsq
  refine ⟨t, ⟨hdb.trans hlate, hts⟩, x, ?_⟩
  change L < Real.sqrt (curvatureNormSq G.flow G.flow.rm04 t x)
  have hNL := (le_max_left (L ^ 2) (K ^ 2)).trans_lt hN
  exact Real.lt_sqrt_of_sq_lt hNL

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_closedSlab_or_maximal_incomingSlab
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) {B : ℝ} (hB : 0 < B) :
    (∃ G : P.ClosedSlab 0 B, G.flow.metric 0 = g) ∨
      ∃ (s : ℝ) (G : P.IncomingSlab 0 s), s ≤ B ∧
        G.flow.metric 0 = g ∧ isMaximalAtTerminalTime G.flow 0 s := by
  rcases exists_flowTo_beyond_or_maximal_before g B with ⟨T, hBT, F⟩ | ⟨s, F, hsB, hmax⟩
  · let Q := F.some
    have hj := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
      Q.S.metric (Ico 0 T) Q.joint
    exact Or.inl ⟨DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.ofClosedOpen P Q.time_pos Q.S Q.isSolution hj hB hBT, Q.start⟩
  · exact Or.inr ⟨s, DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.incomingSlabOfFlowTo F, hsB, F.start, hmax⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_closedSlab_or_singular_incomingSlab
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) {B : ℝ} (hB : 0 < B) :
    (∃ G : P.ClosedSlab 0 B, G.flow.metric 0 = g) ∨
      ∃ (s : ℝ) (G : P.IncomingSlab 0 s), s ≤ B ∧
        G.flow.metric 0 = g ∧ G.SingularEndpoint := by
  rcases DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_closedSlab_or_maximal_incomingSlab P g hB with h | ⟨s, G, hs, hinit, hmax⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, G, hs, hinit, G.singularEndpoint_of_maximal hmax⟩

end OrientedThreeStage

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_closedSlab_or_singular_incomingSlab_from_time
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) {a B : ℝ} (haB : a < B) :
    (∃ G : P.ClosedSlab a B, G.flow.metric a = g) ∨
      ∃ (s : ℝ) (G : P.IncomingSlab a s), s ≤ B ∧
        G.flow.metric a = g ∧ G.SingularEndpoint := by
  obtain h | ⟨s, G, hs, hinit, hsing⟩ :=
    P.exists_closedSlab_or_singular_incomingSlab g (sub_pos.mpr haB)
  · obtain ⟨G, hinit⟩ := h
    have hout : ∃ H : P.ClosedSlab (0 + a) ((B - a) + a),
        H.flow.metric a = g := by
      refine ⟨G.timeTranslate a, ?_⟩
      rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.timeTranslate_metric, sub_self]
      exact hinit
    rw [zero_add, sub_add_cancel] at hout
    exact Or.inl hout
  · have hout : ∃ H : P.IncomingSlab (0 + a) (s + a),
        H.flow.metric a = g ∧ H.SingularEndpoint := by
      refine ⟨G.timeTranslate a, ?_, (G.timeTranslate_singularEndpoint_iff a).mpr hsing⟩
      rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.timeTranslate_metric, sub_self]
      exact hinit
    rw [zero_add] at hout
    obtain ⟨H, hinit', hsing'⟩ := hout
    exact Or.inr ⟨s + a, H, by linarith, hinit', hsing'⟩

theorem RetainedCoreHistory.exists_extension_or_singular_incomingSlab
    (H : RetainedCoreHistory.{u})
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    {B : ℝ} (hB : H.horizon < B) :
    (∃ K : RetainedCoreHistory.{u}, K.horizon = B ∧
      H.toHistory.IsPrefixOf K.toHistory ∧ K.eventCount = H.eventCount) ∨
      ∃ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s),
        s ≤ B ∧ G.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) ∧ G.SingularEndpoint := by
  have hab : H.time (Fin.last H.eventCount) < B := htime.trans_lt hB
  obtain ⟨G, hinit⟩ | ⟨s, G, hs, hinit, hsing⟩ :=
    (H.stage (Fin.last H.eventCount)).exists_closedSlab_or_singular_incomingSlab_from_time
      (H.initialMetric (Fin.last H.eventCount)) hab
  · let K := H.extendHorizon B hB.le G hinit
    have hcompat := H.extendHorizonCompatible_of_time_eq_horizon B G hinit htime
    exact Or.inl ⟨K, rfl, H.extendHorizon_isPrefixOf B hB.le G hinit hcompat, rfl⟩
  · exact Or.inr ⟨s, G, hs, hinit, hsing⟩

theorem RetainedCoreHistory.exists_extension_or_oneStepIncoming
    (H : RetainedCoreHistory.{u})
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    (parameters : CutoffParameters) {B : ℝ} (hB : H.horizon < B) :
    (∃ K : RetainedCoreHistory.{u}, K.horizon = B ∧
      H.toHistory.IsPrefixOf K.toHistory ∧ K.eventCount = H.eventCount) ∨
      ∃ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s)
        (L : G.TerminalLimitMetric) (D : Contract.OneStepIncoming.{u}),
        H.horizon < s ∧ s ≤ B ∧
        G.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) ∧
        D.stage = H.stage (Fin.last H.eventCount) ∧
        D.startTime = H.time (Fin.last H.eventCount) ∧ D.endTime = s ∧
        HEq D.slab G ∧ HEq D.terminal L ∧ D.parameters = parameters ∧
        HEq (D.slab.flow.metric D.startTime) (H.initialMetric (Fin.last H.eventCount)) := by
  rcases H.exists_extension_or_singular_incomingSlab htime hB with h | ⟨s, G, hs, hinit, hsing⟩
  · exact Or.inl h
  · obtain ⟨L⟩ := G.nonempty_terminalLimitMetric
    let D : Contract.OneStepIncoming.{u} := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := htime.symm ▸ H.horizon_nonneg
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := parameters }
    exact Or.inr ⟨s, G, L, D, htime ▸ G.lt, hs, hinit, rfl, rfl, rfl,
      HEq.rfl, HEq.rfl, rfl, heq_of_eq hinit⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
