module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regular_iff_not_mem_eventTimes {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    (ht : 0 < (t : ℝ)) :
    H.time (H.activeStage t) < (t : ℝ) ↔ (t : ℝ) ∉ H.eventTimes := by
  constructor
  · rintro hlt ⟨j, hj⟩
    have h1 : j.succ ≤ H.activeStage t := H.le_activeStage t _ hj.le
    have h2 := H.time_strictMono.monotone h1
    have hj' : H.time j.succ = (t : ℝ) := hj
    rw [hj'] at h2
    exact absurd h2 (not_le.mpr hlt)
  · intro hne
    refine lt_of_le_of_ne (H.activeStage_time_le t) (fun heq => hne ?_)
    have hne0 : H.activeStage t ≠ 0 := fun h0 => by
      rw [h0, H.time_zero] at heq
      linarith
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
    exact ⟨j, by
      change H.time j.succ = (t : ℝ)
      rw [hj]; exact heq⟩

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem mem_eventTimes_slice_iff {s : RegularSlice F.observation}
    {t : Icc (0 : ℝ) (sliceTowerHistory s).horizon} (ht : 0 < (t : ℝ))
    (hts : (t : ℝ) ≤ s.time) :
    (t : ℝ) ∈ F.observation.eventTimes ↔ (t : ℝ) ∈ (sliceTowerHistory s).eventTimes := by
  have h1 := F.observation.eventTimes_inter s.time s.positive.le
  have h2 := (sliceTowerHistory s).restrict_eventTimes (sliceTowerTime s)
  have hmem : (t : ℝ) ∈ Ioc 0 s.time := ⟨ht, hts⟩
  constructor
  · intro h
    have h3 : (t : ℝ) ∈ F.observation.eventTimes ∩ Ioc 0 s.time := ⟨h, hmem⟩
    rw [h1] at h3
    have h4 : (t : ℝ) ∈ ((sliceTowerHistory s).restrict (sliceTowerTime s)).eventTimes := h3
    rw [h2] at h4
    exact h4.1
  · intro h
    have h4 : (t : ℝ) ∈ ((sliceTowerHistory s).restrict (sliceTowerTime s)).eventTimes := by
      rw [h2]
      exact ⟨h, hmem⟩
    have h3 : (t : ℝ) ∈ (F.observation.observe s.time s.positive.le).eventTimes := h4
    rw [← h1] at h3
    exact h3.1

theorem regular_iff_slice {s : RegularSlice F.observation}
    {t : Icc (0 : ℝ) (sliceTowerHistory s).horizon} (ht : 0 < (t : ℝ))
    (hts : (t : ℝ) ≤ s.time) :
    (sliceTowerHistory s).time ((sliceTowerHistory s).activeStage t) < (t : ℝ) ↔
      (t : ℝ) ∉ F.observation.eventTimes := by
  rw [regular_iff_not_mem_eventTimes ht]
  exact not_congr (mem_eventTimes_slice_iff ht hts).symm

end DifferentialGeometry.RicciFlow.LongTime
