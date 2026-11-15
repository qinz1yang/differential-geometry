module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
public import DifferentialGeometry.Analysis.Order.GeometricBands

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.LongTime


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
    DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n < activation n / 2 := by
  cases n with
  | zero => norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon, activation]
  | succ n =>
    have hp : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
    simp only [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon, activation, pow_succ]
    nlinarith

theorem nat_le_fullHorizon_add_one (k : ℕ) : (k : ℝ) ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon k + 1 := by
  cases k with
  | zero => norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon]
  | succ n =>
    have h := DifferentialGeometry.RicciFlow.Surgery.nat_lt_three_pow n
    simp only [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon, Nat.cast_add, Nat.cast_one]
    linarith

theorem fullHorizon_nonneg (k : ℕ) : 0 ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon k := by
  cases k with
  | zero => norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon]
  | succ n => exact (pow_pos (by norm_num) n).le

theorem exists_activation_band (N : ℕ) (t : ℝ)
    (ht : activation (N + 1) ≤ t) :
    ∃ k : ℕ, N ≤ k ∧ activation k < t ∧ t ≤ activation (k + 1) := by
  have htop : Filter.Tendsto activation Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (3 : ℝ)) (by norm_num)).const_mul_atTop
      (r := (5 / 6 : ℝ)) (by norm_num)
  have haN : activation N < t :=
    (activation_strictMono (Nat.lt_succ_self N)).trans_le ht
  simpa only [activation] using
    DifferentialGeometry.Analysis.Order.exists_lt_le_succ_of_strictMono_tendsto_atTop
      activation_strictMono htop haN

theorem exists_activation_band._proof_1_1 : ∀ (t : ℝ),
    (∃ j, t ≤ activation j) → ∀ (k : ℕ), ¬ k < k + 1 → False := by
  intro t _ k h
  exact h (Nat.lt_succ_self k)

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
