module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Iteration

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.Moser

def moserStepEnvelopeReverseCost (n : ℕ) [NeZero n] (r : ℕ) (S : ℝ)
    (step : ℕ → ℝ) (k : ℕ) : ℝ :=
  let theta := parabolicMoserDecay n
  let u := (1 - theta)⁻¹
  Real.exp (((theta * Real.log S + Real.log (step k)) / (1 - theta) +
    Real.log 16 * (theta / (1 - theta) ^ 2)) * u ^ r)

theorem exists_polynomial_bound_reverse_cost_of_step_envelope_le
    (n : ℕ) [NeZero n] {A S : ℝ} {e : ℕ}
    (hA : 1 ≤ A) (hS : 1 ≤ S)
    (r : ℕ)
    (hExp : 4 * ((1 - parabolicMoserDecay n)⁻¹) ^ (r + 1) ≤ (e : ℝ))
    (step : ℕ → ℝ)
    (hstep : ∀ k, 1 ≤ step k ∧ step k ≤ A * (k + 1 : ℝ) ^ 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ,
      moserStepEnvelopeReverseCost n r S step k ≤ C * (k + 1 : ℝ) ^ e := by
  let theta := parabolicMoserDecay n
  let u := (1 - theta)⁻¹
  let L0 := (theta * Real.log S + Real.log A) / (1 - theta) +
    Real.log 16 * (theta / (1 - theta) ^ 2)
  let B := L0 * u ^ r
  have htheta : 0 ≤ theta := (parabolicMoserDecay_pos n).le
  have hden : 0 < 1 - theta := sub_pos.mpr (parabolicMoserDecay_lt_one n)
  have hu : 0 ≤ u := inv_nonneg.mpr hden.le
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hL0 : 0 ≤ L0 := by
    dsimp only [L0]
    exact add_nonneg
      (div_nonneg (add_nonneg (mul_nonneg htheta hlogS) hlogA) hden.le)
      (mul_nonneg hlog16 (div_nonneg htheta (sq_nonneg _)))
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg hL0 (pow_nonneg hu r)
  refine ⟨Real.exp B, (Real.one_le_exp_iff).2 hB, ?_⟩
  intro k
  let m : ℝ := (k + 1 : ℝ)
  let L := (theta * Real.log S + Real.log (step k)) / (1 - theta) +
    Real.log 16 * (theta / (1 - theta) ^ 2)
  have hm : 0 < m := by positivity
  have hm_one : 1 ≤ m := by
    dsimp only [m]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hstep_pos : 0 < step k := zero_lt_one.trans_le (hstep k).1
  have hstep_le : step k ≤ A * m ^ 4 := by
    simpa only [m] using (hstep k).2
  have hlog : Real.log (step k) ≤ Real.log A + 4 * Real.log m := by
    have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
    have h := Real.log_le_log hstep_pos hstep_le
    rw [Real.log_mul hApos.ne' (pow_pos hm 4).ne', Real.log_pow] at h
    norm_num at h ⊢
    linarith
  have hLdiff : L - L0 = (Real.log (step k) - Real.log A) / (1 - theta) := by
    dsimp only [L, L0]
    ring
  have hstepEq : (L - L0) * u ^ r =
      (Real.log (step k) - Real.log A) * u ^ (r + 1) := by
    rw [hLdiff, div_eq_mul_inv, mul_assoc, ← pow_succ']
  have hmain : L * u ^ r ≤ B + (4 * u ^ (r + 1)) * Real.log m := by
    have hprod : (Real.log (step k) - Real.log A) * u ^ (r + 1) ≤
        (4 * Real.log m) * u ^ (r + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu (r + 1))
    calc
      L * u ^ r = L0 * u ^ r + (L - L0) * u ^ r := by ring
      _ = B + (Real.log (step k) - Real.log A) * u ^ (r + 1) := by
        rw [hstepEq]
      _ ≤ B + (4 * Real.log m) * u ^ (r + 1) := by linarith
      _ = B + (4 * u ^ (r + 1)) * Real.log m := by ring
  calc
    moserStepEnvelopeReverseCost n r S step k = Real.exp (L * u ^ r) := rfl
    _ ≤ Real.exp (B + (4 * u ^ (r + 1)) * Real.log m) :=
      Real.exp_le_exp.mpr hmain
    _ = Real.exp B * m ^ (4 * u ^ (r + 1)) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hm]
      congr 1
      ring_nf
    _ ≤ Real.exp B * m ^ e := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos B).le
      rw [← Real.rpow_natCast m e]
      simpa only [u, theta] using
        Real.rpow_le_rpow_of_exponent_le hm_one hExp
    _ = Real.exp B * (k + 1 : ℝ) ^ e := by rfl

end DifferentialGeometry.Analysis.Parabolic.Moser
