import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.VolumeGrowth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.VolumeGrowth

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

private local instance : MeasurableSpace P.Carrier := borel P.Carrier
private local instance : BorelSpace P.Carrier := ⟨rfl⟩
private local instance : MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance : BorelSpace G.terminalRegularOpen := ⟨rfl⟩
private local instance : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem volume_le_exp_mul_initial {K : ℝ}
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x) {t : ℝ} (ht : t ∈ Ico a s) :
    riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric t) univ ≤
      ENNReal.ofReal (Real.exp (K * (t - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ := by
  let D := RealTimeInterval.closed a t ht.1
  have hcar : D.carrier ⊆ (RealTimeInterval.closedOpen a s G.lt).carrier := by
    intro r hr
    exact ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  have hreg : D.regular ⊆ (RealTimeInterval.closedOpen a s G.lt).regular := by
    intro r hr
    exact ⟨hr.1, lt_trans hr.2 ht.2⟩
  have hflow : IsSolutionOn
      ({ base := { metric := G.flow.base.metric } } :
        SolutionOn (I := ThreeModel) (M := P.Carrier) D) := by
    have h := isSolutionOn_timeRestrict (I := ThreeModel) (M := P.Carrier) G.equation hcar hreg
    change IsSolutionOn
      ({ base := { metric := G.flow.base.metric } } :
        SolutionOn (I := ThreeModel) (M := P.Carrier) D) at h
    exact h
  exact DifferentialGeometry.PDE.RicciFlow.volume_le_exp_mul_volume_of_scalar_lower_bound
    (I := ThreeModel) (M := P.Carrier) (g := G.flow.base.metric) (a := a) (t := t) (K := K)
    ht.1 (fun r hr x => hscalar r ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩ x) hflow

theorem TerminalLimitMetric.volume_compact_le_exp_mul_initial
    (L : G.TerminalLimitMetric) {K : ℝ}
    (hscalar : ∀ t ∈ Ico a s, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x)
    {F : Set G.terminalRegularOpen} (hF : IsCompact F) :
    riemannianVolumeMeasure ThreeModel G.terminalRegularOpen L.metric F ≤
      ENNReal.ofReal (Real.exp (K * (s - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ := by
  have hconv : Tendsto (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (K * (t - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ)
      (𝓝[<] s) (𝓝 (ENNReal.ofReal (Real.exp (K * (s - a))) *
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric a) univ)) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G.flow.base.metric a)
    apply ENNReal.Tendsto.mul_const _ (Or.inr (measure_ne_top _ _))
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    apply ContinuousAt.tendsto
    exact ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop)
  apply le_of_tendsto_of_tendsto (L.tendsto_riemannianVolumeMeasure_compact hF) hconv
  filter_upwards [Ioo_mem_nhdsLT G.lt] with t ht
  have hmap := congrArg (fun μ : Measure P.Carrier => μ univ)
    (map_riemannianVolumeMeasure_restrictOpen (G.flow.base.metric t) G.terminalRegularOpen)
  rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hmap
  exact ((measure_mono (subset_univ F)).trans hmap.le).trans
    ((measure_mono (subset_univ _)).trans (G.volume_le_exp_mul_initial hscalar ⟨ht.1.le, ht.2⟩))

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
