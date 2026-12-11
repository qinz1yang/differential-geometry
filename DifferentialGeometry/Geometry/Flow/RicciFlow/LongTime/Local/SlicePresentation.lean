module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceLocalChart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPartition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefix.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u})

theorem prefix_slabs_footprint (k : Fin (K.eventCount + 1)) {a b q : ℝ} {C : ℝ≥0}
    (hkb : K.time k ≤ b) (U : Set (K.stage k).Carrier)
    (hK : ∀ x ∈ U, ∀ (v : Icc (0 : ℝ) K.toHistory.horizon)
      (hvk : K.toHistory.activeStage v ≤ k), a ≤ (v : ℝ) → (v : ℝ) ≤ b →
      ∀ tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v) k hvk x,
        K.toHistory.time (K.toHistory.activeStage v) < (v : ℝ) → (v : ℝ) < K.toHistory.horizon →
        q < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
          (tr.point (K.toHistory.activeStage v) le_rfl hvk) →
        |derivWithin (fun w =>
            metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) w)
            (tr.point (K.toHistory.activeStage v) le_rfl hvk)) (Iic (v : ℝ)) v| ≤
          C * metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (tr.point (K.toHistory.activeStage v) le_rfl hvk) ^ 2) :
    ∀ j : Fin (K.prefixAt k).eventCount,
      ∀ (first : Fin ((K.prefixAt k).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U, ∀ B : BackwardPointTrace (K.prefixAt k).toHistory first
        (Fin.last (K.prefixAt k).eventCount) (Fin.le_last first) z,
      ∀ v ∈ Ioo ((K.prefixAt k).time j.castSucc) ((K.prefixAt k).time j.succ), a ≤ v →
      q < ((K.prefixAt k).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _)) →
      |derivWithin (fun w => ((K.prefixAt k).toHistory.event j).incoming.flow.scalar w
        (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
        C * ((K.prefixAt k).toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2 := by
  intro j first hf z hz B v hv hav hR
  let jK : Fin K.eventCount := Fin.castLE (Nat.le_of_lt_succ k.isLt) j
  have hjk : jK.succ ≤ k := by
    change j.val + 1 ≤ k.val
    exact j.isLt
  have hvk : v < K.time k :=
    hv.2.trans_le (K.toHistory.time_strictMono.monotone hjk)
  have hv0 : 0 ≤ v := (K.toHistory.time_nonneg _).trans hv.1.le
  have hvH : v < K.horizon := hvk.trans_le (K.toHistory.time_le_horizon_at k)
  let vI : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, hv0, hvH.le⟩
  have hact : K.toHistory.activeStage vI = jK.castSucc :=
    (K.toHistory.mem_stageDomain_iff vI jK.castSucc).mp (by
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
        (show v ∈ Ico (K.time jK.castSucc) (K.time jK.succ) from ⟨hv.1.le, hv.2⟩))
  let Bk := K.backwardPointTraceOfPrefix k B
  have key : ∀ (m : Fin (K.eventCount + 1)) (hm : K.toHistory.activeStage vI = m)
      (hfm : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first ≤ m) (hml : m ≤ k),
      K.toHistory.time m < v →
      q < metricScalarAt (K.toHistory.stageMetric m v) (Bk.point m hfm hml) →
      |derivWithin (fun w => metricScalarAt (K.toHistory.stageMetric m w) (Bk.point m hfm hml))
          (Iic v) v| ≤
        C * metricScalarAt (K.toHistory.stageMetric m v) (Bk.point m hfm hml) ^ 2 := by
    intro m hm hfm hml
    subst hm
    exact fun h1 => hK z hz vI hml hav (hvk.le.trans hkb) (Bk.restrictFirst hfm hml) h1 hvH
  have hfK : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first ≤ jK.castSucc :=
    Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hf)
  have h := key jK.castSucc hact hfK (jK.castSucc_lt_succ.le.trans hjk) hv.1
  simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at h
  exact h hR

theorem incoming_derivative_of_window (i : Fin K.eventCount) {a b q t : ℝ} {C : ℝ≥0}
    (htb : t ≤ b) (hts : t ≤ K.time i.succ) (U : Set (K.stage i.castSucc).Carrier)
    (hK : ∀ x ∈ U, ∀ (v : Icc (0 : ℝ) K.toHistory.horizon)
      (hvk : K.toHistory.activeStage v ≤ i.castSucc), a ≤ (v : ℝ) → (v : ℝ) ≤ b →
      ∀ tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v) i.castSucc hvk x,
        K.toHistory.time (K.toHistory.activeStage v) < (v : ℝ) → (v : ℝ) < K.toHistory.horizon →
        q < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
          (tr.point (K.toHistory.activeStage v) le_rfl hvk) →
        |derivWithin (fun w =>
            metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) w)
            (tr.point (K.toHistory.activeStage v) le_rfl hvk)) (Iic (v : ℝ)) v| ≤
          C * metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (tr.point (K.toHistory.activeStage v) le_rfl hvk) ^ 2) :
    ∀ x ∈ U, ∀ v ∈ Ioo (K.time i.castSucc) t, a ≤ v →
      q < (K.toHistory.event i).incoming.flow.scalar v x →
      |derivWithin (fun w => (K.toHistory.event i).incoming.flow.scalar w x) (Iic v) v| ≤
        C * (K.toHistory.event i).incoming.flow.scalar v x ^ 2 := by
  intro x hx v hv hav hR
  have hv0 : 0 ≤ v := (K.toHistory.time_nonneg _).trans hv.1.le
  have hvi : v < K.time i.succ := hv.2.trans_le hts
  have hvH : v < K.horizon := hvi.trans_le (K.toHistory.time_le_horizon_at i.succ)
  let vI : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, hv0, hvH.le⟩
  have hact : K.toHistory.activeStage vI = i.castSucc :=
    (K.toHistory.mem_stageDomain_iff vI i.castSucc).mp (by
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
        (show v ∈ Ico (K.time i.castSucc) (K.time i.succ) from ⟨hv.1.le, hvi⟩))
  have h := hK x hx vI
  generalize hm : K.toHistory.activeStage vI = m at h
  obtain rfl : m = i.castSucc := hm.symm.trans hact
  have h2 := h le_rfl hav (hv.2.le.trans htb)
    (BackwardPointTrace.singleton K.toHistory i.castSucc x) hv.1 hvH
  simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at h2
  exact h2 hR

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
