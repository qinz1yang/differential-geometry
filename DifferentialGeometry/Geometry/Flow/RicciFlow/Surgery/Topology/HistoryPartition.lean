module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices

public section

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem stageDomain_subset (j : Fin (H.eventCount + 1)) :
    H.stageDomain j ⊆ Icc 0 H.horizon := by
  cases j using Fin.lastCases with
  | last =>
    intro t ht
    simp only [stageDomain, Fin.lastCases_last, mem_Icc] at ht
    exact ⟨(H.time_nonneg _).trans ht.1, ht.2⟩
  | cast i =>
    intro t ht
    simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico] at ht
    exact ⟨(H.time_nonneg _).trans ht.1, ht.2.le.trans (H.time_le_horizon_at _)⟩

theorem mem_stageDomain_iff (t : Icc (0 : ℝ) H.horizon)
    (j : Fin (H.eventCount + 1)) : t.1 ∈ H.stageDomain j ↔ H.activeStage t = j := by
  constructor
  · intro ht
    cases j using Fin.lastCases with
    | last =>
      simp only [stageDomain, Fin.lastCases_last, mem_Icc] at ht
      exact le_antisymm (Fin.le_last _) (H.le_activeStage t _ ht.1)
    | cast i =>
      simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico] at ht
      apply H.activeStage_eq_of_maximal t i.castSucc ht.1
      intro k hk
      by_contra hki
      have hnext : i.succ ≤ k := by
        change i.val + 1 ≤ k.val
        have hlt := lt_of_not_ge hki
        change i.val < k.val at hlt
        omega
      exact (not_le_of_gt ht.2) ((H.time_strictMono.monotone hnext).trans hk)
  · intro he
    rw [← he]
    exact H.activeStage_mem t

theorem pairwise_disjoint_stageDomain :
    Pairwise (fun i j => Disjoint (H.stageDomain i) (H.stageDomain j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  let a : Icc (0 : ℝ) H.horizon := ⟨t, H.stageDomain_subset i hti⟩
  exact hij (((H.mem_stageDomain_iff a i).mp hti).symm.trans
    ((H.mem_stageDomain_iff a j).mp htj))

theorem activeStage_eq_castSucc (e : Fin H.eventCount)
    (τ : Icc (0 : ℝ) H.horizon) (h1 : H.time e.castSucc ≤ τ) (h2 : (τ : ℝ) < H.time e.succ) :
    H.activeStage τ = e.castSucc := by
  refine H.activeStage_eq_of_maximal τ e.castSucc h1 fun k hk => ?_
  by_contra hlt
  have hs : e.succ ≤ k := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hlt)
  have := H.time_strictMono.monotone hs
  linarith

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
