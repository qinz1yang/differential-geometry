module

public import DifferentialGeometry.Analysis.ODE.ScalarComparison
public import DifferentialGeometry.Analysis.ODE.ScalarRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRescaling

@[expose] public section

noncomputable section


open DifferentialGeometry.Analysis.ODE

open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventTimes_finite (H : EventData.ObservedHistory.{u}) : H.eventTimes.Finite :=
  Set.finite_range _

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventTimes_subset_Ioc (H : EventData.ObservedHistory.{u}) :
    H.eventTimes ⊆ Ioc 0 H.horizon := by
  rintro _ ⟨i, rfl⟩
  refine ⟨?_, H.time_le_horizon_at i.succ⟩
  rw [← H.time_zero]
  exact H.time_strictMono (by change 0 < i.val + 1; omega)

end ObservedHistory

structure ObservedComparisonRecord (H : EventData.ObservedHistory.{u}) (c A : ℝ) where
  value : ℝ → ℝ
  hypotheses : ScalarComparisonHypotheses c H.horizon H.eventTimes value
  initial_le : value 0 ≤ A

namespace ObservedComparisonRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {c A : ℝ}

theorem bound_nonneg (R : ObservedComparisonRecord H c A) : 0 ≤ A :=
  (R.hypotheses.nonneg 0 ⟨le_rfl, R.hypotheses.horizon_pos.le⟩).trans R.initial_le

theorem horizon_le_threshold (R : ObservedComparisonRecord H c A) :
    H.horizon ≤ extinctionThreshold c A := by
  apply (scalarComparison_horizon_le_threshold R.hypotheses).trans
  apply (extinctionThreshold_strictMonoOn R.hypotheses.c_pos).monotoneOn
  · exact R.hypotheses.nonneg 0 ⟨le_rfl, R.hypotheses.horizon_pos.le⟩
  · exact R.bound_nonneg
  · exact R.initial_le

theorem isEmpty_of_threshold_lt {H : EventData.ObservedHistory.{u}} {c A : ℝ}
    (h : extinctionThreshold c A < H.horizon) :
    IsEmpty (ObservedComparisonRecord H c A) :=
  ⟨fun R => not_lt_of_ge R.horizon_le_threshold h⟩

theorem integrated_bound (R : ObservedComparisonRecord H c A)
    {t : ℝ} (ht : t ∈ Icc 0 H.horizon) :
    R.value t / (t + c) ^ (3 / 4 : ℝ) ≤ A / c ^ (3 / 4 : ℝ) -
      8 * Real.pi * ((t + c) ^ (1 / 4 : ℝ) - c ^ (1 / 4 : ℝ)) := by
  apply (scalarComparison_integrated_bound R.hypotheses ht).trans
  exact sub_le_sub_right
    (div_le_div_of_nonneg_right R.initial_le (Real.rpow_nonneg R.hypotheses.c_pos.le _)) _

end ObservedComparisonRecord

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.empty_of_uniform_records (H : EventData.ObservedHistory.{u}) {c A : ℝ}
    (hH : extinctionThreshold c A < H.horizon)
    (records : ∀ _Q : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier,
      Nonempty (ObservedComparisonRecord H c A)) :
    IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  refine ⟨fun x => ?_⟩
  obtain ⟨R⟩ := records (ConnectedComponents.mk x)
  exact (not_lt_of_ge R.horizon_le_threshold) hH

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_extinct_prefix_of_uniform_records
    (H : EventData.ObservedHistory.{u}) {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    [Nonempty P.Carrier] (A₀ : Surgery.Topology.InitialIdentification P g H) {c A : ℝ}
    (hH : extinctionThreshold c A < H.horizon)
    (records : ∀ _Q : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier,
      Nonempty (ObservedComparisonRecord H c A)) :
    ∃ hn : 0 < H.eventCount,
      0 < (H.toFiniteHistory hn).1.horizon ∧
      (H.toFiniteHistory hn).1.horizon ≤ H.horizon ∧
      IsEmpty ((H.toFiniteHistory hn).1.stage
        (Fin.last (H.toFiniteHistory hn).1.eventCount)).Carrier ∧
      (A₀.toFiniteHistory hn).IsPrefixOf A₀ := by
  let _ := A₀.initial_nonempty
  let _ := H.empty_of_uniform_records hH records
  let hn := H.eventCount_pos_of_empty
  refine ⟨hn, H.last_time_pos hn, H.time_le_horizon, ?_, A₀.toFiniteHistory_isPrefixOf hn⟩
  rw [H.toFiniteHistory_finalStage hn]
  infer_instance

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

noncomputable section


open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

namespace ObservedComparisonRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {c A : ℝ}

def rescale (R : ObservedComparisonRecord H c A) (r : ℝ) (hr : 0 < r) :
    ObservedComparisonRecord (H.rescale r hr) (c / r) (A / r) where
  value := fun t => r⁻¹ * R.value (r * t)
  hypotheses := by
    simpa only [EventData.ObservedHistory.rescale_horizon, EventData.ObservedHistory.rescale_eventTimes]
      using R.hypotheses.rescale hr
  initial_le := scalarComparison_initial_bound_rescale hr R.initial_le

@[simp] theorem rescale_value (R : ObservedComparisonRecord H c A)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (R.rescale r hr).value t = r⁻¹ * R.value (r * t) := rfl

theorem rescale_threshold (R : ObservedComparisonRecord H c A)
    (r : ℝ) (hr : 0 < r) :
    extinctionThreshold (c / r) (A / r) = extinctionThreshold c A / r :=
  extinctionThreshold_div R.hypotheses.c_pos hr

end ObservedComparisonRecord

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
