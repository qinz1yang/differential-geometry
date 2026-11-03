module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstFailure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TrackedBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem actS_time_le (K : ObservedHistory.{u}) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) K.horizon) :
    K.time (actS K r) ≤ r := by
  have h := K.activeStage_time_le (clampT K r)
  rwa [clampT_val K hr] at h

theorem le_actS (K : ObservedHistory.{u}) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) K.horizon)
    {j : Fin (K.eventCount + 1)} (hj : K.time j ≤ r) : j ≤ actS K r :=
  K.le_activeStage (clampT K r) j (by rwa [clampT_val K hr])

theorem actS_mono (K : ObservedHistory.{u}) {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) K.horizon)
    (hr' : r' ∈ Icc (0 : ℝ) K.horizon) (h : r ≤ r') : actS K r ≤ actS K r' :=
  le_actS K hr' ((actS_time_le K hr).trans h)

theorem actS_eq_left_or_event (K : ObservedHistory.{u}) {s : ℝ}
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

theorem exists_actS_eq_right (K : ObservedHistory.{u}) {s : ℝ}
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

theorem exists_succ_of_time_actS (K : ObservedHistory.{u}) {s : ℝ} (hs0 : 0 < s) (h : K.time (actS K s) = s) :
    ∃ i : Fin K.eventCount, actS K s = i.succ := by
  have hne : actS K s ≠ 0 := by
    intro h0
    rw [h0, K.time_zero] at h
    exact hs0.ne h
  exact ⟨(actS K s).pred hne, (Fin.succ_pred _ _).symm⟩

end DifferentialGeometry.RicciFlow.LongTime
