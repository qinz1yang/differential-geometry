module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis.Order

theorem exists_lt_le_succ_of_strictMono_tendsto_atTop {a : ℕ → ℝ}
    (ha : StrictMono a) (htop : Tendsto a atTop atTop) {N : ℕ} {t : ℝ}
    (ht : a N < t) :
    ∃ k, N ≤ k ∧ a k < t ∧ t ≤ a (k + 1) := by
  classical
  have hex : ∃ m : ℕ, t ≤ a m :=
    (htop.eventually (eventually_ge_atTop t)).exists
  have hm : t ≤ a (Nat.find hex) := Nat.find_spec hex
  have hmpos : 0 < Nat.find hex := by
    by_contra h
    have hm0 : Nat.find hex = 0 := Nat.eq_zero_of_not_pos h
    have hle : a 0 ≤ a N := ha.monotone (Nat.zero_le N)
    have hupper : t ≤ a 0 := by simpa only [hm0] using hm
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
  refine ⟨k, ?_, ?_, ?_⟩
  · by_contra hNk
    have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_not_ge hNk)
    have hle : a (k + 1) ≤ a N := ha.monotone hkN
    have hupper : t ≤ a (k + 1) := by simpa only [hk] using hm
    linarith
  · have hnot : ¬ t ≤ a k := by
      apply Nat.find_min hex
      rw [hk]
      exact Nat.lt_succ_self k
    exact lt_of_not_ge hnot
  · simpa only [hk] using hm

theorem exists_geometric_band_ge {r c : ℝ} (hr : 1 < r) (hc : 0 < c)
    (N : ℕ) {t : ℝ} (ht : c * r ^ (N + 1) ≤ t) :
    ∃ k : ℕ, N ≤ k ∧ c * r ^ k < t ∧ t ≤ c * r ^ (k + 1) := by
  have ha : StrictMono (fun k : ℕ => c * r ^ k) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hr (Nat.lt_succ_self n)) hc
  have htop : Tendsto (fun k : ℕ => c * r ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hc
  exact exists_lt_le_succ_of_strictMono_tendsto_atTop ha htop
    ((ha (Nat.lt_succ_self N)).trans_le ht)

end DifferentialGeometry.Analysis.Order
