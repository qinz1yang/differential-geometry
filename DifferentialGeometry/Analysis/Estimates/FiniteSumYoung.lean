module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open scoped BigOperators

theorem two_mul_mul_le
    {N B psi u w : Real}
    (hN : 0 < N) (hpsi : 0 < psi) :
    2 * B * u * w <=
      psi / (2 * N) * u ^ 2 + 2 * N * B ^ 2 / psi * w ^ 2 := by
  have hden : 0 < 2 * N * psi := by positivity
  have hscaled :
      (2 * N * psi) * (2 * B * u * w) <=
        (2 * N * psi) *
          (psi / (2 * N) * u ^ 2 + 2 * N * B ^ 2 / psi * w ^ 2) := by
    field_simp
    nlinarith [sq_nonneg (psi * u - 2 * N * B * w)]
  exact le_of_mul_le_mul_left hscaled hden

theorem abs_two_mul_sum_mul_le
    {A : Type*} [Fintype A] [Nonempty A]
    (P : A -> A -> A -> Real)
    (U : A -> A -> Real) (W : A -> Real)
    {B psi : Real} (hpsi : 0 < psi)
    (hP : forall a b c, |P a b c| <= B) :
    |2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)| <=
      psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
  classical
  let N : Real := Fintype.card A
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hterm : forall a b c,
      2 * |P a b c * U a b * W c| <=
        psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2 := by
    intro a b c
    rw [abs_mul, abs_mul]
    calc
      2 * (|P a b c| * |U a b| * |W c|) =
          2 * |P a b c| * |U a b| * |W c| := by ring
      _ <= 2 * B * |U a b| * |W c| := by
        have hpu := mul_le_mul_of_nonneg_right (hP a b c) (abs_nonneg (U a b))
        have hpuw := mul_le_mul_of_nonneg_right hpu (abs_nonneg (W c))
        nlinarith
      _ <= psi / (2 * N) * |U a b| ^ 2 +
          2 * N * B ^ 2 / psi * |W c| ^ 2 :=
        two_mul_mul_le hN hpsi
      _ = psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2 := by
        simp only [sq_abs]
  have hfirst :
      (∑ a, ∑ b, ∑ _c : A, psi / (2 * N) * (U a b) ^ 2) =
        psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) := by
    have hcancel (u : Real) :
        N * (psi / (2 * N) * u ^ 2) = psi / 2 * u ^ 2 := by
      field_simp [ne_of_gt hN]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [show (Fintype.card A : Real) = N by rfl, hcancel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  have hsecond :
      (∑ _a : A, ∑ _b : A, ∑ c,
          2 * N * B ^ 2 / psi * (W c) ^ 2) =
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card A : Real) = N by rfl]
    rw [show (∑ c, 2 * N * B ^ 2 / psi * (W c) ^ 2) =
        (2 * N * B ^ 2 / psi) * (∑ c, (W c) ^ 2) by
      rw [Finset.mul_sum]]
    ring
  calc
    |2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)| =
        2 * |∑ a, ∑ b, ∑ c, P a b c * U a b * W c| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
    _ <= 2 * (∑ a, ∑ b, ∑ c, |P a b c * U a b * W c|) := by
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _))
    _ = ∑ a, ∑ b, ∑ c, 2 * |P a b c * U a b * W c| := by
      simp_rw [Finset.mul_sum]
    _ <= ∑ a, ∑ b, ∑ c,
        (psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2) := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => hterm a b c
    _ = psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
      simp only [Finset.sum_add_distrib]
      rw [hfirst, hsecond]

end DifferentialGeometry.Analysis
