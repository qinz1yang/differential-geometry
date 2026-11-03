module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.ParameterSelection.Acyclic

@[expose] public section

open Set

namespace DifferentialGeometry

theorem exists_strictMono_levels_separating_finset (C : Finset ℝ) {ε : ℝ} (hε : 0 < ε)
    (hεC : ∀ c ∈ C, ε < c) (hgap : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * ε < |c - c'|) :
    ∃ (m : ℕ) (level : Fin (m + 1) → ℝ), StrictMono level ∧ 0 < level 0 ∧
      (∀ c ∈ C, c + ε ≤ level (Fin.last m)) ∧
      (∀ j c, c ∈ C → ε ≤ |level j - c|) ∧
      (∀ c ∈ C, ∃ i : Fin m, level i.castSucc = c - ε ∧ level i.succ = c + ε) ∧
      (∀ c ∈ C, ∀ i : Fin m, c ∈ Ioo (level i.castSucc) (level i.succ) →
        level i.castSucc = c - ε ∧ level i.succ = c + ε) := by
  classical
  obtain ⟨a, ha, haC⟩ := Finset.exists_pos_lt_bounds C (fun c => c - ε)
    (fun c hc => sub_pos.mpr (hεC c hc))
  set S : Finset ℝ := insert a (C.image (· - ε) ∪ C.image (· + ε))
  have haS : a ∈ S := Finset.mem_insert_self _ _
  have hcard : S.card = (S.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, haS⟩)).symm
  set m := S.card - 1
  let L := S.orderEmbOfFin hcard
  have hLS (j : Fin (m + 1)) : L j ∈ S := Finset.orderEmbOfFin_mem S hcard j
  have hSL (s : ℝ) (hs : s ∈ S) : ∃ j, L j = s := by
    have : s ∈ Set.range L := by rw [Finset.range_orderEmbOfFin]; exact hs
    exact this
  have hmono : StrictMono L := L.strictMono
  have hQ (s : ℝ) (hs : s ∈ S) (c : ℝ) (hc : c ∈ C) : s ≤ c - ε ∨ c + ε ≤ s := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Or.inl (haC c hc).le
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hs
      rcases eq_or_ne c c' with rfl | hne
      · exact Or.inl le_rfl
      · have h := hgap c hc c' hc' hne
        rcases le_or_gt c c' with hle | hlt
        · rw [abs_of_nonpos (by linarith)] at h
          exact Or.inr (by linarith)
        · rw [abs_of_pos (by linarith)] at h
          exact Or.inl (by linarith)
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hs
      rcases eq_or_ne c c' with rfl | hne
      · exact Or.inr le_rfl
      · have h := hgap c hc c' hc' hne
        rcases le_or_gt c c' with hle | hlt
        · rw [abs_of_nonpos (by linarith)] at h
          exact Or.inr (by linarith)
        · rw [abs_of_pos (by linarith)] at h
          exact Or.inl (by linarith)
  have hpos (s : ℝ) (hs : s ∈ S) : 0 < s := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ha
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hs
      exact sub_pos.mpr (hεC c' hc')
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hs
      linarith [hεC c' hc']
  have hminus (c : ℝ) (hc : c ∈ C) : c - ε ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
  have hplus (c : ℝ) (hc : c ∈ C) : c + ε ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
  refine ⟨m, L, hmono, hpos _ (hLS 0), fun c hc => ?_, fun j c hc => ?_, fun c hc => ?_,
    fun c hc i hi => ?_⟩
  · obtain ⟨j, hj⟩ := hSL _ (hplus c hc)
    rw [← hj]
    exact hmono.monotone (Fin.le_last j)
  · rcases hQ _ (hLS j) c hc with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  · obtain ⟨j, hj⟩ := hSL _ (hminus c hc)
    obtain ⟨j', hj'⟩ := hSL _ (hplus c hc)
    have hjj : j < j' := hmono.lt_iff_lt.mp (by rw [hj, hj']; linarith)
    have hjm : (j : ℕ) < m := lt_of_lt_of_le hjj (Fin.le_last j')
    let i : Fin m := ⟨j, hjm⟩
    have hi1 : i.castSucc = j := Fin.ext rfl
    refine ⟨i, by rw [hi1, hj], ?_⟩
    have hle : i.succ ≤ j' := by
      rw [Fin.le_def]
      simp only [Fin.val_succ]
      exact hjj
    have hgt : j < i.succ := by
      rw [Fin.lt_def]
      simp [i]
    have hge : c + ε ≤ L i.succ := by
      rcases hQ _ (hLS i.succ) c hc with h | h
      · have := hmono hgt
        rw [hj] at this
        linarith
      · exact h
    rw [← hj'] at hge ⊢
    exact le_antisymm (hmono.monotone hle) hge
  · obtain ⟨j, hj⟩ := hSL _ (hminus c hc)
    obtain ⟨j', hj'⟩ := hSL _ (hplus c hc)
    have h1 : L i.castSucc ≤ c - ε := by
      rcases hQ _ (hLS i.castSucc) c hc with h | h
      · exact h
      · linarith [hi.1]
    have h2 : c + ε ≤ L i.succ := by
      rcases hQ _ (hLS i.succ) c hc with h | h
      · linarith [hi.2]
      · exact h
    constructor
    · rw [← hj] at h1 ⊢
      rcases (hmono.le_iff_le.mp h1).lt_or_eq with hlt | heq
      · have hsucc : i.succ ≤ j := by
          rw [Fin.le_def]
          rw [Fin.lt_def] at hlt
          simp only [Fin.val_succ, Fin.val_castSucc] at hlt ⊢
          omega
        have := hmono.monotone hsucc
        rw [hj] at this
        linarith [hi.2]
      · rw [heq]
    · rw [← hj'] at h2 ⊢
      rcases (hmono.le_iff_le.mp h2).lt_or_eq with hlt | heq
      · have hcast : j' ≤ i.castSucc := by
          rw [Fin.le_def]
          rw [Fin.lt_def] at hlt
          simp only [Fin.val_succ, Fin.val_castSucc] at hlt ⊢
          omega
        have := hmono.monotone hcast
        rw [hj'] at this
        linarith [hi.1]
      · rw [heq]

end DifferentialGeometry
