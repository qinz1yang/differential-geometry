module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Estimates

theorem quadratic_average_le
    {W : Type*} [AddCommGroup W] [Module Real W]
    (N : W → Real)
    (hadd : ∀ Q R, N (Q + R) ≤ 2 * N Q + 2 * N R)
    (hsmul : ∀ (a : Real) Q, N (a • Q) = a ^ 2 * N Q)
    {B : Real} (hB : 0 ≤ B) {Q R : W} (hQ : N Q ≤ B) (hR : N R ≤ B)
    {a : Real} (ha : a ^ 2 ≤ 1) :
    N (a • ((1 / 2 : Real) • (Q + R))) ≤ B := by
  have hsum : N (Q + R) ≤ 4 * B := by
    have h := hadd Q R
    linarith only [h, hQ, hR]
  rw [hsmul, hsmul]
  calc
    _ ≤ a ^ 2 * ((1 / 2 : Real) ^ 2 * (4 * B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) (sq_nonneg _)
    _ = a ^ 2 * B := by ring
    _ ≤ B := mul_le_of_le_one_left hB ha

theorem quadratic_four_le
    {W : Type*} [AddCommGroup W] [Module Real W]
    (N : W → Real)
    (hadd : ∀ Q R, N (Q + R) ≤ 2 * N Q + 2 * N R)
    (hsub : ∀ Q R, N (Q - R) ≤ 2 * N Q + 2 * N R)
    (hsmul : ∀ (a : Real) Q, N (a • Q) = a ^ 2 * N Q)
    {B : Real} (Q0 Q1 Q2 Q3 : W)
    (hQ0 : N Q0 ≤ B) (hQ1 : N Q1 ≤ B)
    (hQ2 : N Q2 ≤ B) (hQ3 : N Q3 ≤ B) :
    N ((1 / 2 : Real) • (Q0 + Q1 - Q2 - Q3)) ≤ 4 * B := by
  have h01 : N (Q0 + Q1) ≤ 4 * B := by
    have h := hadd Q0 Q1
    linarith only [h, hQ0, hQ1]
  have h23 : N (Q2 + Q3) ≤ 4 * B := by
    have h := hadd Q2 Q3
    linarith only [h, hQ2, hQ3]
  have hdiff : N ((Q0 + Q1) - (Q2 + Q3)) ≤ 16 * B := by
    have h := hsub (Q0 + Q1) (Q2 + Q3)
    linarith only [h, h01, h23]
  rw [sub_sub, hsmul]
  norm_num only
  linarith only [hdiff]

theorem quadratic_assemble_le
    {W : Type*} [AddCommGroup W] [Module Real W]
    (N : W → Real)
    (hadd : ∀ Q R, N (Q + R) ≤ 2 * N Q + 2 * N R)
    (hsmul : ∀ (a : Real) Q, N (a • Q) = a ^ 2 * N Q)
    {B : Real} (hB : 0 ≤ B) {a : Real} (ha : a ^ 2 ≤ 1)
    {Q R L0 L1 L2 : W} (hQ : N Q ≤ 4 * B) (hR : N R ≤ 4 * B)
    (hL0 : N L0 ≤ B) (hL1 : N L1 ≤ B) (hL2 : N L2 ≤ B) :
    N ((2 : Real) • (a • ((1 / 2 : Real) • (Q + R))) +
      a • (L0 + L1 + L2)) ≤ 52 * B := by
  have hB4 : 0 ≤ 4 * B := mul_nonneg (by norm_num) hB
  have hpair : N (a • ((1 / 2 : Real) • (Q + R))) ≤ 4 * B :=
    quadratic_average_le N hadd hsmul hB4 hQ hR ha
  have h01 : N (L0 + L1) ≤ 4 * B := by
    have h := hadd L0 L1
    linarith only [h, hL0, hL1]
  have h012 : N (L0 + L1 + L2) ≤ 10 * B := by
    have h := hadd (L0 + L1) L2
    linarith only [h, h01, hL2]
  have hlie : N (a • (L0 + L1 + L2)) ≤ 10 * B := by
    rw [hsmul]
    exact (mul_le_mul_of_nonneg_left h012 (sq_nonneg a)).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) hB) ha)
  have h := hadd ((2 : Real) • (a • ((1 / 2 : Real) • (Q + R))))
    (a • (L0 + L1 + L2))
  rw [hsmul] at h
  norm_num only at h
  linarith only [h, hpair, hlie]

end DifferentialGeometry.Analysis.Estimates
