import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.LongTime

def fullHorizon : ℕ → ℝ
  | 0 => 0
  | n + 1 => (3 : ℝ) ^ n

def activation (n : ℕ) : ℝ := (5 / 6 : ℝ) * 3 ^ n

theorem activation_pos (n : ℕ) : 0 < activation n :=
  mul_pos (by norm_num) (pow_pos (by norm_num) n)

theorem activation_succ (n : ℕ) :
    activation (n + 1) = 3 * activation n := by
  simp only [activation, pow_succ]
  ring

theorem activation_strictMono : StrictMono activation := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [activation_succ]
  linarith [activation_pos n]

theorem nat_le_activation (n : ℕ) : (n : ℝ) ≤ activation n := by
  induction n with
  | zero => norm_num [activation]
  | succ n ih =>
    have hsmall : (5 / 6 : ℝ) ≤ activation n := by
      have hpow : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      dsimp only [activation]
      nlinarith
    rw [activation_succ, Nat.cast_add, Nat.cast_one]
    linarith

theorem fullHorizon_lt_half_activation (n : ℕ) :
    fullHorizon n < activation n / 2 := by
  cases n with
  | zero => norm_num [fullHorizon, activation]
  | succ n =>
    have hp : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
    simp only [fullHorizon, activation, pow_succ]
    nlinarith

theorem nat_le_fullHorizon_add_one (k : ℕ) : (k : ℝ) ≤ fullHorizon k + 1 := by
  cases k with
  | zero => norm_num [fullHorizon]
  | succ n =>
    have h := DifferentialGeometry.RicciFlow.Surgery.nat_lt_three_pow n
    simp only [fullHorizon, Nat.cast_add, Nat.cast_one]
    linarith

theorem fullHorizon_nonneg (k : ℕ) : 0 ≤ fullHorizon k := by
  cases k with
  | zero => norm_num [fullHorizon]
  | succ n => exact (pow_pos (by norm_num) n).le

theorem exists_activation_band (N : ℕ) (t : ℝ)
    (ht : activation (N + 1) ≤ t) :
    ∃ k : ℕ, N ≤ k ∧ activation k < t ∧ t ≤ activation (k + 1) := by
  classical
  have hex : ∃ j : ℕ, t ≤ activation j :=
    ⟨Nat.ceil t, (Nat.le_ceil t).trans (nat_le_activation _)⟩
  cases hfind : Nat.find hex with
  | zero =>
    have hupper : t ≤ activation 0 := by simpa only [hfind] using Nat.find_spec hex
    exact False.elim ((not_le_of_gt (activation_strictMono (Nat.zero_lt_succ N)))
      (ht.trans hupper))
  | succ k =>
    have hupper : t ≤ activation (k + 1) := by
      simpa only [hfind] using Nat.find_spec hex
    refine ⟨k, ?_, ?_, hupper⟩
    · by_contra hNk
      have hlt : activation (k + 1) < activation (N + 1) :=
        activation_strictMono (Nat.succ_lt_succ (lt_of_not_ge hNk))
      exact (not_le_of_gt hlt) (ht.trans hupper)
    · exact lt_of_not_ge (Nat.find_min hex (by rw [hfind]; omega))

theorem cutoffFactor_antitone :
    Antitone (fun n : ℕ => 1 / ((n : ℝ) + 2)) := by
  intro m n hmn
  have h : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem cutoffFactor_le_of_ceil_le {η : ℝ} (hη : 0 < η) {k : ℕ}
    (hk : Nat.ceil η⁻¹ ≤ k) : 1 / ((k : ℝ) + 2) ≤ η := by
  have hfactor : 1 / (((Nat.ceil η⁻¹ : ℕ) : ℝ) + 2) ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < ((Nat.ceil η⁻¹ : ℕ) : ℝ) + 2)).mpr
    have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil η⁻¹) hη.le
    rw [mul_inv_cancel₀ (ne_of_gt hη)] at hm
    nlinarith
  exact (cutoffFactor_antitone hk).trans hfactor

end DifferentialGeometry.RicciFlow.LongTime
