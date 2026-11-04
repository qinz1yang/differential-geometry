module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic

@[expose] public section

open Set Filter
open scoped Topology

noncomputable section

namespace DifferentialGeometry.Topology.StageIndex

variable {n : ℕ} {time : Fin (n + 1) → ℝ}

def stageAt (time : Fin (n + 1) → ℝ) (t : ℝ) : Fin (n + 1) :=
  if h : t < time 0 then 0 else
    (Finset.univ.filter (fun j : Fin (n + 1) => time j ≤ t)).max' (by
      obtain ⟨j, hj⟩ : ∃ j, time j ≤ t := ⟨0, le_of_not_gt h⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

theorem stageAt_of_lt {t : ℝ} (h : t < time 0) : stageAt time t = 0 := by
  rw [stageAt]
  exact dite_eq_left h

theorem stageAt_of_le {t : ℝ} (h : time 0 ≤ t) :
    stageAt time t =
      (Finset.univ.filter (fun j : Fin (n + 1) => time j ≤ t)).max' (by
        obtain ⟨j, hj⟩ : ∃ j, time j ≤ t := ⟨0, h⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩) := by
  rw [stageAt]
  exact dite_eq_right (not_lt.mpr h)

theorem stageAt_time (ht : StrictMono time) (j : Fin (n + 1)) :
    stageAt time (time j) = j := by
  rw [stageAt_of_le (ht.monotone (Fin.zero_le j))]
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    exact ht.le_iff_le.mp (Finset.mem_filter.mp hk).2
  · apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩

theorem stageAt_of_mem_Ico (ht : StrictMono time) {i : Fin n} {t : ℝ}
    (h : t ∈ Ico (time i.castSucc) (time i.succ)) :
    stageAt time t = i.castSucc := by
  have h0 : time 0 ≤ t :=
    (ht.monotone (Fin.zero_le i.castSucc)).trans h.1
  rw [stageAt_of_le h0]
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    have hkt : time k < time i.succ := (Finset.mem_filter.mp hk).2.trans_lt h.2
    have hki : k < i.succ := ht.lt_iff_lt.mp hkt
    change k.val ≤ i.castSucc.val
    have hki' : k.val < i.succ.val := hki
    have hcast : i.castSucc.val = i.val := rfl
    have hsucc : i.succ.val = i.val + 1 := rfl
    omega
  · apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩

theorem stageAt_of_mem_Ici (ht : StrictMono time) {t : ℝ}
    (h : time (Fin.last n) ≤ t) : stageAt time t = Fin.last n := by
  have h0 : time 0 ≤ t := (ht.monotone (Fin.zero_le (Fin.last n))).trans h
  rw [stageAt_of_le h0]
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    exact Fin.le_last k
  · apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

def stageDomain (time : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  Fin.lastCases (Ici (time (Fin.last n)))
    (fun i => Ico (time i.castSucc) (time i.succ)) j

theorem stageAt_mem {t : ℝ} (h0 : time 0 ≤ t) :
    t ∈ stageDomain time (stageAt time t) := by
  have hmem : stageAt time t ∈ Finset.univ.filter (fun k : Fin (n + 1) => time k ≤ t) := by
    rw [stageAt_of_le h0]
    exact Finset.max'_mem _ _
  have hstart : time (stageAt time t) ≤ t := (Finset.mem_filter.mp hmem).2
  generalize hj : stageAt time t = j at *
  cases j using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last, mem_Ici]
    exact hstart
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico]
    refine ⟨hstart, ?_⟩
    by_contra h
    have hmem2 : i.succ ∈ Finset.univ.filter (fun k : Fin (n + 1) => time k ≤ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt h⟩
    have hle : i.succ ≤ stageAt time t := by
      rw [stageAt_of_le h0]
      exact Finset.le_max' _ _ hmem2
    rw [hj] at hle
    have hcast : i.castSucc.val = i.val := rfl
    have hsucc : i.succ.val = i.val + 1 := rfl
    omega

theorem stageAt_eventually_eq_of_not_event (ht : StrictMono time) {t : ℝ}
    (hne : ∀ i : Fin n, t ≠ time i.succ) :
    ∀ᶠ s in 𝓝 t, stageAt time s = stageAt time t := by
  by_cases hlt : t < time 0
  · filter_upwards [eventually_lt_nhds hlt] with s hs
    rw [stageAt_of_lt hs, stageAt_of_lt hlt]
  · have h0 : time 0 ≤ t := le_of_not_gt hlt
    by_cases ht0 : t = time 0
    · subst t
      have hconst : stageAt time (time 0) = 0 := stageAt_time ht 0
      rw [hconst]
      by_cases hn : n = 0
      · subst n
        filter_upwards with s
        exact Fin.ext (by omega)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        let one : Fin (m + 1 + 1) := ⟨1, by omega⟩
        have hlt1 : time (0 : Fin (m + 1 + 1)) < time one :=
          ht (by simp [one])
        filter_upwards [eventually_lt_nhds hlt1] with s hs
        by_cases hs0 : s < time (0 : Fin (m + 1 + 1))
        · rw [stageAt_of_lt hs0]
        · rw [stageAt_of_mem_Ico ht (i := (0 : Fin (m + 1))) ⟨le_of_not_gt hs0, hs⟩]
          rfl
    · have h0t : time 0 < t := lt_of_le_of_ne h0 (Ne.symm ht0)
      have hall : ∀ᶠ s in 𝓝 t, ∀ k : Fin (n + 1),
          (time k ≤ s ↔ time k ≤ t) := by
        apply eventually_all.mpr
        intro k
        by_cases hk0 : k = 0
        · subst k
          filter_upwards [eventually_gt_nhds h0t] with s hs
          exact iff_of_true hs.le h0t.le
        · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk0
          have hne' : time i.succ ≠ t := (hne i).symm
          rcases lt_or_gt_of_ne hne' with hlt' | hgt'
          · filter_upwards [eventually_gt_nhds hlt'] with s hs
            exact iff_of_true hs.le hlt'.le
          · filter_upwards [eventually_lt_nhds hgt'] with s hs
            exact iff_of_false (not_le.mpr hs) (not_le.mpr hgt')
      filter_upwards [hall, eventually_gt_nhds h0t] with s hs hgs
      rw [stageAt_of_le (le_of_lt hgs), stageAt_of_le h0]
      apply le_antisymm
      · apply Finset.max'_le
        intro k hk
        have hk' : time k ≤ t := (hs k).mp (Finset.mem_filter.mp hk).2
        exact Finset.le_max'
          (Finset.univ.filter (fun j : Fin (n + 1) => time j ≤ t)) k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)
      · apply Finset.max'_le
        intro k hk
        have hk' : time k ≤ s := (hs k).mpr (Finset.mem_filter.mp hk).2
        exact Finset.le_max'
          (Finset.univ.filter (fun j : Fin (n + 1) => time j ≤ s)) k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)

theorem stageAt_eventually_eq_right (ht : StrictMono time) (t : ℝ) :
    ∀ᶠ s in 𝓝[Ici t] t, stageAt time s = stageAt time t := by
  by_cases hn : n = 0
  · subst n
    filter_upwards with s
    exact Fin.ext (by omega)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    by_cases hlt : t < time (0 : Fin (m + 1 + 1))
    · let one : Fin (m + 1 + 1) := ⟨1, by omega⟩
      have hlt1 : time (0 : Fin (m + 1 + 1)) < time one := ht (by simp [one])
      let b : ℝ := (t + time one) / 2
      have htb : t < b := by dsimp [b]; linarith
      have hb1 : b < time one := by dsimp [b]; linarith
      filter_upwards [Icc_mem_nhdsGE htb] with s hs
      have hst : t ≤ s := hs.1
      have hs1 : s < time one := hs.2.trans_lt hb1
      rw [stageAt_of_lt hlt]
      by_cases hs0 : s < time (0 : Fin (m + 1 + 1))
      · rw [stageAt_of_lt hs0]
      · rw [stageAt_of_mem_Ico ht (i := (0 : Fin (m + 1))) ⟨le_of_not_gt hs0, hs1⟩]
        rfl
    · have h0 : time (0 : Fin (m + 1 + 1)) ≤ t := le_of_not_gt hlt
      by_cases hlast : t < time (Fin.last (m + 1))
      · let j := stageAt time t
        have hmem : t ∈ stageDomain time j := stageAt_mem h0
        have hjne : j ≠ Fin.last (m + 1) := by
          intro hj
          rw [hj] at hmem
          have hmem' : time (Fin.last (m + 1)) ≤ t := by
            simpa only [stageDomain, Fin.lastCases_last, mem_Ici] using hmem
          exact hlast.not_ge hmem'
        obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hjne
        rw [← hi] at hmem
        have hI : t ∈ Ico (time i.castSucc) (time i.succ) := by
          simpa only [stageDomain, Fin.lastCases_castSucc, mem_Ico] using hmem
        let b : ℝ := (t + time i.succ) / 2
        have htb : t < b := by dsimp [b]; linarith [hI.2]
        have hb1 : b < time i.succ := by dsimp [b]; linarith [hI.2]
        filter_upwards [Icc_mem_nhdsGE htb] with s hs
        have hst : t ≤ s := hs.1
        have hs1 : s < time i.succ := hs.2.trans_lt hb1
        rw [show stageAt time s = i.castSucc from
          stageAt_of_mem_Ico ht ⟨hI.1.trans hst, hs1⟩]
        simpa only [j] using hi
      · have hlast' : time (Fin.last (m + 1)) ≤ t := le_of_not_gt hlast
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [stageAt_of_mem_Ici ht (hlast'.trans hs), stageAt_of_mem_Ici ht hlast']

end DifferentialGeometry.Topology.StageIndex
