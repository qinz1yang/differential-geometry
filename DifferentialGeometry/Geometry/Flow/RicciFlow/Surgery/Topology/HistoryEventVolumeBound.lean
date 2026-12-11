module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryComponentCount
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ScalarLowerVolumeGrowth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Analysis.Estimates.ExponentialSums
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

section TerminalVolumeGrowth

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

private local instance : MeasurableSpace P.Carrier := borel P.Carrier
private local instance : BorelSpace P.Carrier := ⟨rfl⟩
private local instance : MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance : BorelSpace G.terminalRegularOpen := ⟨rfl⟩
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem volume_le_exp_mul_initial {K : ℝ}
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.metric t) x) {t : ℝ} (ht : t ∈ Ico a s) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric t) univ ≤
      ENNReal.ofReal (Real.exp (K * (t - a))) *
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric a) univ := by
  let D := Analysis.TimeInterval.RealTimeInterval.closed a t ht.1
  have hcar : D.carrier ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).carrier := by
    intro r hr
    exact ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  have hreg : D.regular ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular := by
    intro r hr
    exact ⟨hr.1, lt_trans hr.2 ht.2⟩
  have hflow : RicciFlow.IsSolutionOn
      ({ metric := G.flow.metric } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) D := by
    have h := RicciFlow.isSolutionOn_timeRestrict (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) G.equation hcar hreg
    change RicciFlow.IsSolutionOn
      ({ metric := G.flow.metric } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) D at h
    exact h
  exact DifferentialGeometry.RicciFlow.volume_le_exp_mul_volume_of_scalar_lower_bound
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (g := G.flow.metric) (a := a) (t := t) (K := K)
    ht.1 (fun r hr x => hscalar r ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩ x) hflow

theorem TerminalLimitMetric.volume_compact_le_exp_mul_initial
    (L : G.TerminalLimitMetric) {K : ℝ}
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.metric t) x)
    {F : Set G.terminalRegularOpen} (hF : IsCompact F) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric F ≤
      ENNReal.ofReal (Real.exp (K * (s - a))) *
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric a) univ := by
  have hconv : Tendsto (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (K * (t - a))) *
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric a) univ)
      (𝓝[<] s) (𝓝 (ENNReal.ofReal (Real.exp (K * (s - a))) *
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric a) univ)) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G.flow.metric a)
    apply ENNReal.Tendsto.mul_const _ (Or.inr (measure_ne_top _ _))
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    apply ContinuousAt.tendsto
    exact ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop)
  apply le_of_tendsto_of_tendsto (L.tendsto_riemannianVolumeMeasure_compact hF) hconv
  filter_upwards [Ioo_mem_nhdsLT G.lt] with t ht
  have hmap := congrArg (fun μ : Measure P.Carrier => μ univ)
    (Analysis.Integration.Measure.map_riemannianVolumeMeasure_restrictOpen (G.flow.metric t) G.terminalRegularOpen)
  rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hmap
  exact ((measure_mono (subset_univ F)).trans hmap.le).trans
    ((measure_mono (subset_univ _)).trans (G.volume_le_exp_mul_initial hscalar ⟨ht.1.le, ht.2⟩))

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end
end TerminalVolumeGrowth

section HistoryVolumeDebit

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped BigOperators ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    BorelSpace G.terminalRegularOpen := ⟨rfl⟩

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.volume_add_debit_le_exp_mul_initial
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s K d : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (hd : 0 ≤ d)
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (E.incoming.flow.metric t) x)
    {F : Set E.incoming.terminalRegularOpen} (hF : IsCompact F)
    (hdebit : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
      ENNReal.ofReal d ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F) :
    (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ).toReal + d ≤
      Real.exp (K * (s - a)) *
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier
          (E.incoming.flow.metric a) univ).toReal := by
  have hbound := hdebit.trans (E.terminal.volume_compact_le_exp_mul_initial E.incoming
    hscalar hF)
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace E.outputMetric
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (E.incoming.flow.metric a)
  have hreal := (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mpr hbound
  simpa only [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exp_mul_volume_add_sum_debit_le_initial_volume
    (H : EventData.ObservedHistory.{u}) (debit : Fin H.eventCount → ℝ) {K : ℝ}
    (hdebit : ∀ i, 0 ≤ debit i)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal (debit i) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    Real.exp (-K * H.time (Fin.last H.eventCount)) *
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
        (H.initialMetric (Fin.last H.eventCount)) univ).toReal +
      ∑ i : Fin H.eventCount, Real.exp (-K * H.time i.succ) * debit i ≤
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal := by
  simpa only [H.time_zero, mul_zero, Real.exp_zero, one_mul] using
    (DifferentialGeometry.Analysis.exp_mul_add_sum_le_of_successive_debits H.time
      (fun i => (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i).Carrier
        (H.initialMetric i) univ).toReal) debit K (by
          intro i
          obtain ⟨F, hF, hvol⟩ := hcap i
          have h := (H.event i).volume_add_debit_le_exp_mul_initial
            (hdebit i) (hscalar i) hF hvol
          simpa only [H.event_initial, H.event_output] using h))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.sum_debit_le_exp_mul_initial_volume
    (H : EventData.ObservedHistory.{u}) (debit : Fin H.eventCount → ℝ) {K T : ℝ}
    (hK : 0 ≤ K) (hT : H.horizon ≤ T) (hdebit : ∀ i, 0 ≤ debit i)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal (debit i) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    ∑ i : Fin H.eventCount, debit i ≤ Real.exp (K * T) *
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier (H.initialMetric 0) univ).toReal := by
  simpa only [H.time_zero, sub_zero] using
    (DifferentialGeometry.Analysis.sum_le_exp_mul_of_successive_debits H.time
    (fun i => (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i).Carrier
      (H.initialMetric i) univ).toReal) debit hK
    (fun i => (H.time_strictMono.monotone (Fin.le_last i.succ)).trans (H.time_le_horizon.trans hT))
    ENNReal.toReal_nonneg hdebit (by
      intro i
      obtain ⟨F, hF, hvol⟩ := hcap i
      have h := (H.event i).volume_add_debit_le_exp_mul_initial
        (hdebit i) (hscalar i) hF hvol
      simpa only [H.event_initial, H.event_output] using h))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.sum_cut_count_mul_le_exp_mul_initial_volume
    (H : EventData.ObservedHistory.{u}) {v K T : ℝ} (hv : 0 ≤ v)
    (hK : 0 ≤ K) (hT : H.horizon ≤ T)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ)) * v ≤
      Real.exp (K * T) *
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal := by
  rw [Finset.sum_mul]
  exact H.sum_debit_le_exp_mul_initial_volume
    (fun i => (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) hK hT
    (fun _ => mul_nonneg (Nat.cast_nonneg _) hv) hscalar hcap

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.sum_cut_count_mul_le_of_fixedHamiltonIveyRegion
    (H : EventData.ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    {v T : ℝ} (hv : 0 ≤ v) (hT : H.horizon ≤ T)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ)) * v ≤
      Real.exp ((3 / a₀) * T) *
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal := by
  apply H.sum_cut_count_mul_le_exp_mul_initial_volume hv (by positivity) hT ?_ hcap
  have hp := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hlower
  intro i t ht x
  have htime : 0 ≤ t := (H.time_nonneg i.castSucc).trans ht.1
  have ht' : t ∈ H.stageDomain i.castSucc := by
    simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using ht
  have hl := (hp.1 i.castSucc t ht' x).2
  simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc] at hl
  have hd : 3 / (a₀ + t) ≤ 3 / a₀ :=
    div_le_div_of_nonneg_left (by norm_num) ha₀ (by linarith)
  have hneg : -(3 / a₀) ≤ -3 / (a₀ + t) := by
    simpa only [neg_div] using neg_le_neg hd
  exact hneg.trans hl

theorem exists_pos_volume_debit_of_finite_scales
    {β : Type*} [Finite β] (scale : β → ℝ) (hscale : ∀ b, 0 < scale b) :
    ∃ v : ℝ, 0 < v ∧ (∀ b, v ≤ scale b ^ (-3 / 2 : ℝ)) ∧
      ∀ (H : EventData.ObservedHistory.{u}) (bin : Fin H.eventCount → β) {K T : ℝ},
      0 ≤ K → H.horizon ≤ T →
      (∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
        ∀ x : (H.stage i.castSucc).Carrier,
        -K ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x) →
      (∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
        IsCompact F ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
          ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) *
            scale (bin i) ^ (-3 / 2 : ℝ)) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric F) →
      (∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ)) ≤
        Real.exp (K * T) *
          (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
            (H.initialMetric 0) univ).toReal / v := by
  classical
  let := Fintype.ofFinite β
  have hex : ∃ v : ℝ, 0 < v ∧ ∀ b, v ≤ scale b ^ (-3 / 2 : ℝ) := by
    by_cases hne : (Finset.univ : Finset β).Nonempty
    · refine ⟨Finset.univ.inf' hne (fun b => scale b ^ (-3 / 2 : ℝ)), ?_, ?_⟩
      · exact (Finset.lt_inf'_iff hne).mpr (fun b _ => Real.rpow_pos_of_pos (hscale b) _)
      · intro b
        exact Finset.inf'_le _ (Finset.mem_univ b)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro b
      exact (hne ⟨b, Finset.mem_univ b⟩).elim
  obtain ⟨v, hv, hle⟩ := hex
  refine ⟨v, hv, hle, ?_⟩
  intro H bin K T hK hT hscalar hcap
  apply (le_div_iff₀ hv).mpr
  apply H.sum_cut_count_mul_le_exp_mul_initial_volume hv.le hK hT hscalar
  intro i
  obtain ⟨F, hF, hvol⟩ := hcap i
  refine ⟨F, hF, le_trans ?_ hvol⟩
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (hle (bin i)) (Nat.cast_nonneg _)

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end HistoryVolumeDebit

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped BigOperators ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    BorelSpace G.terminalRegularOpen := ⟨rfl⟩
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventCount_le_card_initial_add_volume_bound
    (H : EventData.ObservedHistory.{u}) {v K T : ℝ} (hv : 0 < v)
    (hK : 0 ≤ K) (hT : H.horizon ≤ T)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp (K * T) *
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / v) := by
  have hc : (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * ∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) := by
    exact_mod_cast H.eventCount_le_card_initial_add_two_mul_sum_card_cut
  have hvb := H.sum_cut_count_mul_le_exp_mul_initial_volume hv.le hK hT hscalar hcap
  have hb := (le_div_iff₀ hv).mpr hvb
  linarith

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventCount_le_card_initial_add_volume_bound_of_fixedHamiltonIveyRegion
    (H : EventData.ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    {v T : ℝ} (hv : 0 < v) (hT : H.horizon ≤ T)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp ((3 / a₀) * T) *
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / v) := by
  have hc : (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * ∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) := by
    exact_mod_cast H.eventCount_le_card_initial_add_two_mul_sum_card_cut
  have hvb := H.sum_cut_count_mul_le_of_fixedHamiltonIveyRegion
    records ha₀ hfixed hlower hv.le hT hcap
  have hb := (le_div_iff₀ hv).mpr hvb
  linarith

theorem exists_pos_volume_debit_and_eventCount_bound_of_finite_scales
    {β : Type*} [Finite β] (scale : β → ℝ) (hscale : ∀ b, 0 < scale b) :
    ∃ v : ℝ, 0 < v ∧ (∀ b, v ≤ scale b ^ (-3 / 2 : ℝ)) ∧
      ∀ (H : EventData.ObservedHistory.{u}) (bin : Fin H.eventCount → β) {K T : ℝ},
      0 ≤ K → H.horizon ≤ T →
      (∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
        ∀ x : (H.stage i.castSucc).Carrier,
        -K ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x) →
      (∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
        IsCompact F ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
          ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) *
            scale (bin i) ^ (-3 / 2 : ℝ)) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric F) →
      (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
        2 * (Real.exp (K * T) *
          (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
            (H.initialMetric 0) univ).toReal / v) := by
  obtain ⟨v, hv, hle, hbound⟩ := exists_pos_volume_debit_of_finite_scales scale hscale
  refine ⟨v, hv, hle, ?_⟩
  intro H bin K T hK hT hscalar hcap
  have hc : (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * ∑ i : Fin H.eventCount, (Nat.card (H.event i).transition.trace.tubes.Index : ℝ) := by
    exact_mod_cast H.eventCount_le_card_initial_add_two_mul_sum_card_cut
  have hb := hbound H bin hK hT hscalar hcap
  linarith

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventCount_le_card_initial_add_volume_bound_of_scale_le
    (H : EventData.ObservedHistory.{u}) (scale : Fin H.eventCount → ℝ)
    {Q K T : ℝ} (hQ : 0 < Q) (hscale : ∀ i, 0 < scale i)
    (hscale_le : ∀ i, scale i ≤ Q)
    (hK : 0 ≤ K) (hT : H.horizon ≤ T)
    (hscalar : ∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier,
      -K ≤ metricScalarAt ((H.event i).incoming.flow.metric t) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * scale i ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp (K * T) *
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / Q ^ (-3 / 2 : ℝ)) := by
  apply H.eventCount_le_card_initial_add_volume_bound (Real.rpow_pos_of_pos hQ _) hK hT hscalar
  intro i
  obtain ⟨F, hF, hvol⟩ := hcap i
  refine ⟨F, hF, le_trans ?_ hvol⟩
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos (hscale i) (hscale_le i) (by norm_num)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventCount_le_card_initial_add_volume_bound_of_scale_le_of_fixedHamiltonIveyRegion
    (H : EventData.ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (scale : Fin H.eventCount → ℝ) {Q T : ℝ} (hQ : 0 < Q)
    (hscale : ∀ i, 0 < scale i) (hscale_le : ∀ i, scale i ≤ Q) (hT : H.horizon ≤ T)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
        ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * scale i ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric F) :
    (H.eventCount : ℝ) ≤ Nat.card (ConnectedComponents (H.stage 0).Carrier) +
      2 * (Real.exp ((3 / a₀) * T) *
        (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
          (H.initialMetric 0) univ).toReal / Q ^ (-3 / 2 : ℝ)) := by
  apply H.eventCount_le_card_initial_add_volume_bound_of_fixedHamiltonIveyRegion
    records ha₀ hfixed hlower (Real.rpow_pos_of_pos hQ _) hT
  intro i
  obtain ⟨F, hF, hvol⟩ := hcap i
  refine ⟨F, hF, le_trans ?_ hvol⟩
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos (hscale i) (hscale_le i) (by norm_num)

end DifferentialGeometry.RicciFlow.Surgery.Topology
