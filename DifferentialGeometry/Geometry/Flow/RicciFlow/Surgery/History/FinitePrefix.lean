module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPrefixChain

public section

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.Surgery.History
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem event_index_lt_of_isPrefix
    {H K : EventData.ObservedHistory.{u}} (h : H.IsPrefixOf K)
    (j : Fin K.eventCount) (hj : K.time j.succ ≤ H.horizon) :
    j.val < H.eventCount := by
  let a : Icc (0 : ℝ) K.horizon :=
    ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩
  have hstage : j.succ ≤ K.activeStage a := K.le_activeStage a j.succ hj
  have hc := h.presentation.count_eq
  change (K.activeStage a).val = H.eventCount at hc
  have hval : j.val + 1 ≤ (K.activeStage a).val := by
    simpa only [Fin.val_succ] using Fin.le_def.mp hstage
  omega

theorem exists_prefix_containing_events_before
    {H : ℕ → EventData.ObservedHistory.{u}}
    (hmono : ∀ m n, m ≤ n → (H m).IsPrefixOf (H n))
    (hhorizon : ∀ n, (H n).horizon = (n : ℝ))
    (T : ℝ) :
    ∃ N : ℕ, T < (N : ℝ) ∧
      ∀ (n : ℕ) (hNn : N ≤ n) (j : Fin (H n).eventCount),
        (H n).time j.succ ≤ T →
        ∃! i : Fin (H N).eventCount,
          i.castLE (DifferentialGeometry.RicciFlow.Surgery.Topology.eventCount_le_of_isPrefixOf (hmono N n hNn)) = j := by
  obtain ⟨N, hTN⟩ := exists_nat_gt T
  refine ⟨N, hTN, ?_⟩
  intro n hNn j hj
  have hprefix : (H N).IsPrefixOf (H n) := hmono N n hNn
  have hTN' : T < (H N).horizon := by rwa [hhorizon N]
  have hbirth : (H n).time j.succ ≤ (H N).horizon := hj.trans hTN'.le
  have hjlt : j.val < (H N).eventCount :=
    event_index_lt_of_isPrefix hprefix j hbirth
  refine ⟨⟨j.val, hjlt⟩, ?_, ?_⟩
  · apply Fin.ext
    rfl
  · intro i hi
    apply Fin.ext
    simpa using congrArg Fin.val hi

end DifferentialGeometry.RicciFlow.Surgery.History
