module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NormalizedTotalVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarCurvature

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}

theorem scalar_nonnegative_on_Ico {a b : ℝ} (ha : 0 ≤ a)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    (hcar : Ico a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hinit : ∀ x, 0 ≤ metricScalarAt (S.metric a) x)
    {t : ℝ} (ht : t ∈ Ico a b) (x : P.Carrier) :
    0 ≤ metricScalarAt (S.metric t) x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < 3 / ε := div_pos (by norm_num) hε
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hb := scalarLowerBarrier_le_on_slab ha hc S hS hcar hreg
    (fun y => (scalarLowerBarrier_neg hc ha).le.trans (hinit y)) ht x
  have hden : 0 < 2 * (t + 3 / ε) := by positivity
  have hsmall : 3 / (2 * (t + 3 / ε)) ≤ ε := by
    rw [div_le_iff₀ hden]
    have he : ε * (3 / ε) = 3 := by field_simp
    nlinarith [mul_nonneg hε.le ht0]
  rw [neg_div] at hb
  linarith

theorem scalar_nonnegative_on_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hinit : ∀ x, 0 ≤ metricScalarAt (S.metric a) x) :
    ∀ t ∈ Icc a b, ∀ x, 0 ≤ metricScalarAt (S.metric t) x := by
  rcases hab.eq_or_lt with rfl | hab
  · intro t ht x
    have : t = a := le_antisymm ht.2 ht.1
    subst t
    exact hinit x
  intro t ht x
  have hcont : ContinuousOn (fun v => S.scalar v x) (Icc a b) := by
    have hmap : Continuous (fun v : ℝ => (v, x)) := continuous_id.prodMk continuous_const
    have hc : ContinuousOn (fun p : ℝ × P.Carrier => S.scalar p.1 p.2)
        (Icc a b ×ˢ univ) := hS.scalarCont.mono (Set.prod_mono hcar Set.Subset.rfl)
    have hh := hc.comp hmap.continuousOn (fun v hv => ⟨hv, mem_univ x⟩)
    simpa only [Function.comp_def] using hh
  have hlow : ∀ v ∈ Ioo a b, 0 ≤ S.scalar v x := by
    intro v hv
    rw [solution_scalar_eq]
    exact scalar_nonnegative_on_Ico ha S hS
      (fun z hz => hcar ⟨hz.1, hz.2.le⟩) hreg hinit ⟨hv.1.le, hv.2⟩ x
  have hclosure : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  rw [← solution_scalar_eq]
  exact le_on_closure hlow continuousOn_const (by rw [hclosure]; exact hcont)
    (by rw [hclosure]; exact ht)

theorem flowVolume_antitone_of_nonnegative {a b : ℝ}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hR : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ metricScalarAt (S.metric t) x) :
    AntitoneOn (flowVolume S) (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    ((S.continuousOn_volume hS).mono hcar) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (flowVolume_hasDerivAt S hS (hreg ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(flowVolume_hasDerivAt S hS (hreg ht)).deriv]
    have h := integral_neg_scalar_le S t (k := 0) le_rfl
      (fun x => by rw [neg_zero, solution_scalar_eq]; exact hR t ht x)
    simpa only [zero_mul] using h

theorem smooth_nonnegative_volume {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hinit : ∀ x, 0 ≤ metricScalarAt (S.metric a) x) :
    (∀ x, 0 ≤ metricScalarAt (S.metric b) x) ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (S.metric b) univ ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (S.metric a) univ := by
  have hR := scalar_nonnegative_on_Icc ha hab S hS hcar hreg hinit
  refine ⟨hR b ⟨hab, le_rfl⟩, ?_⟩
  have hanti := flowVolume_antitone_of_nonnegative S hS hcar hreg
    (fun t ht => hR t ⟨ht.1.le, ht.2.le⟩)
  have hfin (t : ℝ) :
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (S.metric t) univ ≠ ⊤ :=
    (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) _).measure_univ_lt_top.ne
  exact (ENNReal.toReal_le_toReal (hfin b) (hfin a)).mp
    (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

theorem event_nonnegative_of_eventually {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {parameters : CutoffParameters}
    (R : GeometricCutoffRecord H i parameters)
    (hR : ∀ᶠ t in 𝓝[<] H.time i.succ,
      ∀ x, 0 ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x) :
    ∀ x, 0 ≤ metricScalarAt (H.initialMetric i.succ) x := by
  apply R.scalar_lower_bound_output_of_incoming (b := fun _ => 0) le_rfl tendsto_const_nhds
  intro x
  filter_upwards [hR] with t ht
  exact ht x.val

theorem event_volume_le_of_eventually {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {parameters : CutoffParameters}
    (R : GeometricCutoffRecord H i parameters) (V : ℝ≥0∞)
    (hV : ∀ᶠ t in 𝓝[<] H.time i.succ,
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.castSucc).Carrier
        ((H.event i).incoming.flow.metric t) univ ≤ V) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier
      (H.initialMetric i.succ) univ ≤ V := by
  let G := (H.event i).incoming
  let : SigmaCompactSpace G.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        G.terminalRegularOpen.isOpen)
  obtain ⟨K, hK, hKle⟩ := event_volume_le_compact R
  have hterm := (H.event i).terminal.volume_compact_le_of_eventually_volume_le hK hV
  rw [H.event_output i] at hKle
  exact hKle.trans hterm

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem stage_nonnegative_volume (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) {a b : ℝ}
    (ha : a ∈ H.stageDomain j) (hb : b ∈ H.stageDomain j) (hab : a ≤ b)
    (hinit : ∀ x, 0 ≤ metricScalarAt (H.stageMetric j a) x) :
    (∀ x, 0 ≤ metricScalarAt (H.stageMetric j b) x) ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier (H.stageMetric j b) univ ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier (H.stageMetric j a) univ := by
  have ha0 : 0 ≤ a := (H.stageDomain_subset j ha).1
  cases j using Fin.lastCases with
  | cast i =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc, mem_Ico] at ha hb
    simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc] at hinit ⊢
    exact smooth_nonnegative_volume ha0 hab (H.event i).incoming.flow
      (H.event i).incoming.equation
      (fun t ht => ⟨ha.1.trans ht.1, ht.2.trans_lt hb.2⟩)
      (fun t ht => ⟨ha.1.trans_lt ht.1, ht.2.trans hb.2⟩) hinit
  | last =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc] at ha hb
    simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last] at hinit ⊢
    split_ifs at hinit ⊢ with h
    · exact smooth_nonnegative_volume ha0 hab (H.finalSlab h).flow
        (H.finalSlab h).equation
        (fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
        (fun t ht => ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩) hinit
    · exact ⟨hinit, le_rfl⟩

theorem history_nonnegative_volume (H : EventData.ObservedHistory.{u})
    {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (a : Icc (0 : ℝ) H.horizon) (V : ℝ≥0∞)
    (hinit : ∀ x, 0 ≤ metricScalarAt (H.stageMetric (H.activeStage a) a) x)
    (hV : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage (H.activeStage a)).Carrier
      (H.stageMetric (H.activeStage a) a) univ ≤ V) :
    ∀ j : Fin (H.eventCount + 1), H.activeStage a ≤ j →
      ∀ t ∈ H.stageDomain j, a.val ≤ t →
        (∀ x, 0 ≤ metricScalarAt (H.stageMetric j t) x) ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier
            (H.stageMetric j t) univ ≤ V := by
  have hbase (j : Fin (H.eventCount + 1)) (hj : j = H.activeStage a)
      (t : ℝ) (ht : t ∈ H.stageDomain j) (hat : a.val ≤ t) :
      (∀ x, 0 ≤ metricScalarAt (H.stageMetric j t) x) ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier
          (H.stageMetric j t) univ ≤ V := by
    subst j
    obtain ⟨hs, hv⟩ := stage_nonnegative_volume H (H.activeStage a)
      (H.activeStage_mem a) ht hat hinit
    exact ⟨hs, hv.trans hV⟩
  refine Fin.induction (motive := fun j => H.activeStage a ≤ j →
    ∀ t ∈ H.stageDomain j, a.val ≤ t →
      (∀ x, 0 ≤ metricScalarAt (H.stageMetric j t) x) ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier
          (H.stageMetric j t) univ ≤ V) ?_ ?_
  · intro hj t ht hat
    exact hbase 0 (le_antisymm (Fin.zero_le _) hj) t ht hat
  · intro i ih hj t ht hat
    by_cases heq : i.succ = H.activeStage a
    · exact hbase i.succ heq t ht hat
    have hprev : H.activeStage a ≤ i.castSucc := by
      have hlt : H.activeStage a < i.succ := lt_of_le_of_ne hj (Ne.symm heq)
      change (H.activeStage a).val ≤ i.val
      change (H.activeStage a).val < i.val + 1 at hlt
      omega
    have hanext : a.val < H.time i.succ := by
      by_contra hnot
      have hle := H.le_activeStage a i.succ (not_lt.mp hnot)
      exact (not_le_of_gt (Fin.castSucc_lt_succ (i := i))) (hle.trans hprev)
    have htime : H.time i.castSucc < H.time i.succ :=
      H.time_strictMono (Fin.castSucc_lt_succ (i := i))
    have htail : ∀ᶠ v in 𝓝[<] H.time i.succ,
        (∀ x, 0 ≤ metricScalarAt ((H.event i).incoming.flow.metric v) x) ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.castSucc).Carrier
            ((H.event i).incoming.flow.metric v) univ ≤ V := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt hanext htime)] with v hv
      have hvdom : v ∈ H.stageDomain i.castSucc := by
        simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc, mem_Ico]
        exact ⟨(le_max_right _ _).trans hv.1.le, hv.2⟩
      have h := ih hprev v hvdom ((le_max_left _ _).trans hv.1.le)
      simpa only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc] using h
    have hnext := event_nonnegative_of_eventually (records i) (htail.mono fun _ h => h.1)
    have hvnext := event_volume_le_of_eventually (records i) V (htail.mono fun _ h => h.2)
    rw [← H.stageMetric_initial i.succ] at hnext hvnext
    obtain ⟨hs, hv⟩ := stage_nonnegative_volume H i.succ (EventData.ObservedHistory.time_mem_stageDomain H _)
      ht (EventData.ObservedHistory.time_le_of_mem_stageDomain H ht) hnext
    exact ⟨hs, hv.trans hvnext⟩

private theorem nonnegative_volume_transport {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (hAB : A = B) {gA : A.Metric} {gB : B.Metric} (hg : HEq gA gB) {V : ℝ≥0∞}
    (h : (∀ x, 0 ≤ metricScalarAt gA x) ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel A.Carrier gA univ ≤ V) :
    (∀ x, 0 ≤ metricScalarAt gB x) ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel B.Carrier gB univ ≤ V := by
  subst hAB
  cases eq_of_heq hg
  exact h

theorem regularSlice_tower_identification {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {O : ObservationTower P g} (s : RegularSlice O) (n : ℕ) (hn : s.time ≤ (n : ℝ)) :
    let H := O.history n
    let t : Icc (0 : ℝ) H.horizon := ⟨s.time, s.positive.le, by rw [O.horizon_eq]; exact hn⟩
    s.stage = H.stage (H.activeStage t) ∧ HEq s.metric (H.stageMetric (H.activeStage t) t) := by
  intro H t
  let R := O.observe_eq_atIndex n s.time s.positive.le hn
  let J := O.atIndex n s.time s.positive.le hn
  have hlast : Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last s.history.eventCount) =
      Fin.last J.eventCount := Fin.ext R.count_eq
  have hs := R.stage_eq (Fin.last s.history.eventCount)
  have hm := R.metric_heq (Fin.last s.history.eventCount) s.time (by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc]
    exact ⟨s.preceding.le, le_rfl⟩)
  rw [hlast] at hs hm
  have hj : Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage t).isLt) 1)
      (Fin.last (H.restrict t).eventCount) = H.activeStage t := Fin.ext rfl
  have hr := H.restrict_stageMetric t (Fin.last (H.restrict t).eventCount) s.time (by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc]
    exact ⟨H.activeStage_time_le t, le_rfl⟩)
  rw [hj] at hr
  exact ⟨hs, hm.trans hr⟩

theorem regularSlice_nonnegative_volume {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (s₀ s : RegularSlice F.observation) (ht : s₀.time ≤ s.time)
    (h₀ : ∀ x, 0 ≤ metricScalarAt s₀.metric x) :
    (∀ x, 0 ≤ metricScalarAt s.metric x) ∧ sliceTotalVolume s ≤ sliceTotalVolume s₀ := by
  let n := Nat.ceil s.time
  let H := F.observation.history n
  have hsN : s.time ≤ (n : ℝ) := Nat.le_ceil _
  have h₀N : s₀.time ≤ (n : ℝ) := ht.trans hsN
  let a : Icc (0 : ℝ) H.horizon :=
    ⟨s₀.time, s₀.positive.le, by rw [F.observation.horizon_eq]; exact h₀N⟩
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨s.time, s.positive.le, by rw [F.observation.horizon_eq]; exact hsN⟩
  obtain ⟨he₀, hm₀⟩ := regularSlice_tower_identification s₀ n h₀N
  obtain ⟨he, hm⟩ := regularSlice_tower_identification s n hsN
  have hstart := nonnegative_volume_transport he₀ hm₀ (V := sliceTotalVolume s₀)
    ⟨h₀, le_rfl⟩
  have hend := history_nonnegative_volume H (Hp.records n) a
    (sliceTotalVolume s₀) hstart.1 hstart.2 (H.activeStage b)
    (H.activeStage_mono ht) s.time (H.activeStage_mem b) ht
  exact nonnegative_volume_transport he.symm hm.symm hend

end DifferentialGeometry.RicciFlow.LongTime
