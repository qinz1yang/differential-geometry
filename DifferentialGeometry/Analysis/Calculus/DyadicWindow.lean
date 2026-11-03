module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry

theorem exists_interval_meeting_at_most_two_consecutive_intervals {u : ℕ → ℝ}
    (hu : StrictMono u) (htop : Tendsto u atTop atTop) {T t₀ a₀ b₀ : ℝ}
    (hT : T < t₀) (h₀ : u 0 < t₀) (ha₀ : a₀ < t₀) (hb₀ : t₀ < b₀) :
    ∃ j a b, T < a ∧ a₀ ≤ a ∧ a < t₀ ∧ t₀ < b ∧ b ≤ b₀ ∧
      u j < t₀ ∧ t₀ ≤ u (j + 1) ∧
      ∀ k, (Ioo a b ∩ Ioo (u k) (u (k + 1))).Nonempty →
        k = j ∨ (t₀ = u (j + 1) ∧ k = j + 1) := by
  classical
  have hex : ∃ m : ℕ, t₀ ≤ u m := (htop.eventually (eventually_ge_atTop t₀)).exists
  have hm0 : Nat.find hex ≠ 0 := by
    intro h
    have hmin := Nat.find_spec hex
    rw [h] at hmin
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hup : t₀ ≤ u (j + 1) := by
    simpa [hj] using Nat.find_spec hex
  have hlow : u j < t₀ := by
    have h := Nat.find_min hex (show j < Nat.find hex by omega)
    exact not_le.1 h
  have hstep : u j < u (j + 1) := hu (Nat.lt_succ_self j)
  have hnext : u (j + 1) < u (j + 2) := hu (by omega)
  have hbase : T < (T + t₀) / 2 := by linarith
  have hbase' : (T + t₀) / 2 < t₀ := by linarith
  have hmid : (u j + t₀) / 2 < t₀ := by linarith
  have hmid' : u j < (u j + t₀) / 2 := by linarith
  rcases lt_or_eq_of_le hup with hlt | heq
  · have hmidb : (t₀ + u (j + 1)) / 2 < u (j + 1) := by linarith
    have hmidb' : t₀ < (t₀ + u (j + 1)) / 2 := by linarith
    refine ⟨j, max (max a₀ ((T + t₀) / 2)) ((u j + t₀) / 2),
      min b₀ ((t₀ + u (j + 1)) / 2), ?_, ?_, ?_, ?_, ?_, hlow, hup, ?_⟩
    · exact hbase.trans_le (le_max_right _ _ |>.trans (le_max_left _ _))
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact max_lt (max_lt ha₀ hbase') hmid
    · exact lt_min hb₀ hmidb'
    · exact min_le_left _ _
    · rintro k ⟨z, ⟨hak, hbk⟩, huk, hku⟩
      have hkj : k = j := by
        have hz1 : z < u (j + 1) :=
          (hbk.trans_le (min_le_right _ _)).trans hmidb
        have h1 : u k < u (j + 1) := huk.trans hz1
        have hz2 : u j < z :=
          hmid'.trans_le (le_trans (le_max_right
            (max a₀ ((T + t₀) / 2)) ((u j + t₀) / 2)) hak.le)
        have h2 : u j < u (k + 1) := hz2.trans hku
        have hklt : k < j + 1 := hu.lt_iff_lt.mp h1
        have hjlt : j < k + 1 := hu.lt_iff_lt.mp h2
        omega
      exact Or.inl hkj
  · have hmidb : (t₀ + u (j + 2)) / 2 < u (j + 2) := by linarith
    have hmidb' : t₀ < (t₀ + u (j + 2)) / 2 := by linarith
    refine ⟨j, max (max a₀ ((T + t₀) / 2)) ((u j + t₀) / 2),
      min b₀ ((t₀ + u (j + 2)) / 2), ?_, ?_, ?_, ?_, ?_, hlow, hup, ?_⟩
    · exact hbase.trans_le (le_max_right _ _ |>.trans (le_max_left _ _))
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact max_lt (max_lt ha₀ hbase') hmid
    · exact lt_min hb₀ hmidb'
    · exact min_le_left _ _
    · rintro k ⟨z, ⟨hak, hbk⟩, huk, hku⟩
      have hk : k = j ∨ k = j + 1 := by
        have hz1 : z < u (j + 2) :=
          (hbk.trans_le (min_le_right _ _)).trans hmidb
        have h1 : u k < u (j + 2) := huk.trans hz1
        have hz2 : u j < z :=
          hmid'.trans_le (le_trans (le_max_right
            (max a₀ ((T + t₀) / 2)) ((u j + t₀) / 2)) hak.le)
        have h2 : u j < u (k + 1) := hz2.trans hku
        have hklt : k < j + 2 := hu.lt_iff_lt.mp h1
        have hjlt : j < k + 1 := hu.lt_iff_lt.mp h2
        omega
      rcases hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr ⟨heq, hk⟩

end DifferentialGeometry
