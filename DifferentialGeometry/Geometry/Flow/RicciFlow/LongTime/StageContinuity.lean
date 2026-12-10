module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Analysis.Order.FirstFailure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TrackedBall

@[expose] public section

section

set_option autoImplicit false

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_no_event_in_Ioo (H : EventData.ObservedHistory.{u}) (s : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : Fin (H.eventCount + 1), H.time j ∉ Ioo s (s + ε) := by
  classical
  by_cases h : ∃ j : Fin (H.eventCount + 1), s < H.time j
  · obtain ⟨j, hj⟩ := h
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun j : Fin (H.eventCount + 1) => s < H.time j) H.time
      ⟨j, by simpa using hj⟩
    have hj₀s : s < H.time j₀ := by simpa using hj₀
    refine ⟨H.time j₀ - s, sub_pos.mpr hj₀s, fun k hk => ?_⟩
    have := hmin k (by simpa using hk.1)
    linarith [hk.2]
  · refine ⟨1, one_pos, fun k hk => h ⟨k, hk.1⟩⟩

theorem exists_no_event_in_Ioo_of_lt (H : EventData.ObservedHistory.{u}) (s : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : Fin (H.eventCount + 1), s < H.time j → s + ε ≤ H.time j := by
  obtain ⟨ε, hε, h⟩ := exists_no_event_in_Ioo H s
  refine ⟨ε, hε, fun j hj => ?_⟩
  by_contra hlt
  exact h j ⟨hj, not_le.mp hlt⟩

end DifferentialGeometry.RicciFlow.LongTime

end

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem actS_time_le (K : EventData.ObservedHistory.{u}) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) K.horizon) :
    K.time (actS K r) ≤ r := by
  have h := K.activeStage_time_le (clampT K r)
  rwa [clampT_val K hr] at h

theorem le_actS (K : EventData.ObservedHistory.{u}) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) K.horizon)
    {j : Fin (K.eventCount + 1)} (hj : K.time j ≤ r) : j ≤ actS K r :=
  K.le_activeStage (clampT K r) j (by rwa [clampT_val K hr])

theorem actS_mono (K : EventData.ObservedHistory.{u}) {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) K.horizon)
    (hr' : r' ∈ Icc (0 : ℝ) K.horizon) (h : r ≤ r') : actS K r ≤ actS K r' :=
  le_actS K hr' ((actS_time_le K hr).trans h)

theorem actS_eq_left_or_event (K : EventData.ObservedHistory.{u}) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) K.horizon) :
    K.time (actS K s) = s ∨
      ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc (s - ε) s, actS K r = actS K s := by
  rcases (actS_time_le K hs).eq_or_lt with h | h
  · exact Or.inl h
  · refine Or.inr ⟨s - K.time (actS K s), sub_pos.mpr h, fun r hr => ?_⟩
    have hr0 : r ∈ Icc (0 : ℝ) K.horizon :=
      ⟨(K.time_nonneg _).trans (by linarith [hr.1]), hr.2.trans hs.2⟩
    refine le_antisymm (actS_mono K hr0 hs hr.2) (le_actS K hr0 ?_)
    linarith [hr.1]

theorem exists_actS_eq_right (K : EventData.ObservedHistory.{u}) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) K.horizon) (hsh : s < K.horizon) :
    ∃ ε : ℝ, 0 < ε ∧ s + ε ≤ K.horizon ∧ ∀ r ∈ Icc s (s + ε), actS K r = actS K s := by
  obtain ⟨ε, hε, hno⟩ := exists_no_event_in_Ioo K s
  refine ⟨min (ε / 2) (K.horizon - s), lt_min (half_pos hε) (sub_pos.mpr hsh),
    by linarith [min_le_right (ε / 2) (K.horizon - s)], fun r hr => ?_⟩
  have hr0 : r ∈ Icc (0 : ℝ) K.horizon := ⟨hs.1.trans hr.1, by
    linarith [hr.2, min_le_right (ε / 2) (K.horizon - s)]⟩
  refine le_antisymm ?_ (actS_mono K hs hr0 hr.1)
  by_contra hlt
  have hlt' : actS K s < actS K r := not_le.mp hlt
  have hle : K.time (actS K r) ≤ r := actS_time_le K hr0
  have hgt : s < K.time (actS K r) := by
    by_contra hnot
    exact absurd (le_actS K hs (not_lt.mp hnot)) (not_le.mpr hlt')
  exact hno _ ⟨hgt, by linarith [hr.2, min_le_left (ε / 2) (K.horizon - s)]⟩

theorem exists_succ_of_time_actS (K : EventData.ObservedHistory.{u}) {s : ℝ} (hs0 : 0 < s) (h : K.time (actS K s) = s) :
    ∃ i : Fin K.eventCount, actS K s = i.succ := by
  have hne : actS K s ≠ 0 := by
    intro h0
    rw [h0, K.time_zero] at h
    exact hs0.ne h
  exact ⟨(actS K s).pred hne, (Fin.succ_pred _ _).symm⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem incoming_inner_ricci_continuousOn {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (z : P.Carrier) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :
    ContinuousOn (fun r => ricciTensor (G.flow.metric r) z V V) (Ico a s) ∧
      ContinuousOn (fun r => (G.flow.metric r).inner z V V) (Ico a s) := by
  refine ⟨?_, G.equation.smoothMetric.coeff_cont z V V⟩
  have heval := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.eval_continuous
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (s := 2) G.equation.ricciCont
    (P := Ico a s) (τ := fun t => t.1) (b := fun _ => z)
    continuous_subtype_val (fun t => t.2) continuous_const
    (v := fun i _ => vec2 V V i) (fun _ => continuous_const)
  have h : ContinuousOn (fun t => G.flow.ricciAt t z (vec2 V V)) (Ico a s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact heval
  refine h.congr (fun t _ => ?_)
  exact (metricRicciAt_apply_eq_ricciTensor (G.flow.metric t) z V V).symm

theorem closed_inner_ricci_continuousOn {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.ClosedSlab a s) (z : P.Carrier) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :
    ContinuousOn (fun r => ricciTensor (G.flow.metric r) z V V) (Icc a s) ∧
      ContinuousOn (fun r => (G.flow.metric r).inner z V V) (Icc a s) := by
  refine ⟨(G.ricciAt_continuousOn z V V).congr (fun t _ => ?_),
    G.equation.smoothMetric.coeff_cont z V V⟩
  exact (metricRicciAt_apply_eq_ricciTensor (G.flow.metric t) z V V).symm

theorem stage_inner_ricci_continuousOn (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    (z : (K.stage j).Carrier) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :
    ContinuousOn (fun r => ricciTensor (K.stageMetric j r) z V V) (K.stageDomain j) ∧
      ContinuousOn (fun r => (K.stageMetric j r).inner z V V) (K.stageDomain j) := by
  revert z V
  cases j using Fin.lastCases with
  | last =>
    intro z V
    have hdom : K.stageDomain (Fin.last K.eventCount) =
        Icc (K.time (Fin.last K.eventCount)) K.horizon := by
      ext τ
      exact EventData.ObservedHistory.mem_stageDomain_last K τ
    rw [hdom]
    by_cases h : K.time (Fin.last K.eventCount) < K.horizon
    · have hm : ∀ τ, K.stageMetric (Fin.last K.eventCount) τ = (K.finalSlab h).flow.metric τ :=
        fun τ => EventData.ObservedHistory.stageMetric_last_of_lt (H := K) (h := h) τ
      simp only [hm]
      exact closed_inner_ricci_continuousOn (K.finalSlab h) z V
    · have hm : ∀ τ, K.stageMetric (Fin.last K.eventCount) τ = K.initialMetric (Fin.last K.eventCount) :=
        fun τ => EventData.ObservedHistory.stageMetric_last_of_le (H := K) (not_lt.mp h) τ
      simp only [hm]
      exact ⟨continuousOn_const, continuousOn_const⟩
  | cast i =>
    intro z V
    have hdom : K.stageDomain i.castSucc = Ico (K.time i.castSucc) (K.time i.succ) := by
      rw [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    rw [hdom]
    simp only [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact incoming_inner_ricci_continuousOn (K.event i).incoming z V

theorem actS_mem_stageDomain (K : EventData.ObservedHistory.{u}) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) K.horizon) :
    r ∈ K.stageDomain (actS K r) := by
  have h1 := actS_time_le K hr
  generalize hj : actS K r = j at h1 ⊢
  cases j using Fin.lastCases with
  | last =>
    rw [EventData.ObservedHistory.mem_stageDomain_last]
    exact ⟨h1, hr.2⟩
  | cast i =>
    rw [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    refine ⟨h1, ?_⟩
    by_contra hnot
    have h2 := le_actS K hr (j := i.succ) (not_lt.mp hnot)
    rw [hj] at h2
    exact absurd h2 (not_le.mpr (Fin.castSucc_lt_succ (i := i)))

def DefectAt (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1)) (z : (K.stage j).Carrier)
    (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) (η r : ℝ) : Prop :=
  |2 * r * ricciTensor (K.stageMetric j r) z V V + (K.stageMetric j r).inner z V V| ≤
    η * (K.stageMetric j r).inner z V V

theorem defectAt_closed (K : EventData.ObservedHistory.{u}) (j : Fin (K.eventCount + 1))
    (z : (K.stage j).Carrier) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) (η : ℝ) {a s : ℝ} (has : a < s)
    (hdom : Icc a s ⊆ K.stageDomain j) (h : ∀ r ∈ Ico a s, DefectAt K j z V η r) :
    DefectAt K j z V η s := by
  obtain ⟨hR, hG⟩ := stage_inner_ricci_continuousOn K j z V
  have hF : ContinuousOn (fun r => |2 * r * ricciTensor (K.stageMetric j r) z V V +
      (K.stageMetric j r).inner z V V|) (Icc a s) :=
    (((continuousOn_const.mul continuousOn_id).mul (hR.mono hdom)).add (hG.mono hdom)).abs
  have hG' : ContinuousOn (fun r => η * (K.stageMetric j r).inner z V V) (Icc a s) :=
    continuousOn_const.mul (hG.mono hdom)
  have hcl : s ∈ closure (Ico a s) := by
    rw [closure_Ico has.ne]
    exact ⟨has.le, le_rfl⟩
  exact ContinuousWithinAt.closure_le hcl
    ((hF s ⟨has.le, le_rfl⟩).mono Ico_subset_Icc_self)
    ((hG' s ⟨has.le, le_rfl⟩).mono Ico_subset_Icc_self) h

end DifferentialGeometry.RicciFlow.LongTime
