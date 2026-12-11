module

public import DifferentialGeometry.Analysis.Spectral.HamiltonGram
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

section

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

end
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators

variable {A : Type*} [Fintype A]

def metricCurvatureBlockPerturbation
    (psi : Real) (a b c d : A) : Real :=
  by
    classical
    exact (psi / 2) *
      ((if a = c then 1 else 0) * (if b = d then 1 else 0) -
        (if a = d then 1 else 0) * (if b = c then 1 else 0))

def perturbedCurvatureBlock
    (K : A -> A -> A -> A -> Real) (psi : Real) :
    A -> A -> A -> A -> Real :=
  fun a b c d => K a b c d + metricCurvatureBlockPerturbation psi a b c d

def perturbedMBlock
    (tau : Real) (M : A -> A -> Real) (phi : Real) :
    A -> A -> Real :=
  by
    classical
    exact fun a b => M a b + (phi / tau) * (if a = b then 1 else 0)

private theorem perturbation_quadratic
    (psi : Real) (U : A -> A -> Real)
    (hU : forall a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      metricCurvatureBlockPerturbation (A := A) psi a b c d *
        U a b * U c d) =
      psi * (∑ a, ∑ b, (U a b) ^ 2) := by
  classical
  simp only [metricCurvatureBlockPerturbation, mul_sub, sub_mul,
    mul_ite, ite_mul, mul_one, mul_zero, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_irrel]
  simp only [zero_mul, Fintype.sum_ite_eq]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_const_zero, Fintype.sum_ite_eq]
  rw [hU b a]
  ring

private theorem diagonal_perturbation_quadratic
    [DecidableEq A]
    (tau phi : Real) (W : A -> Real) :
    (∑ a, ∑ b,
      (phi / tau) * (if a = b then 1 else 0) * W a * W b) =
      (phi / tau) * (∑ a, (W a) ^ 2) := by
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp only [Fintype.sum_ite_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem hamiltonQuadraticForm_perturbed_expand
    (tau : Real)
    (K : A -> A -> A -> A -> Real)
    (P : A -> A -> A -> Real)
    (M : A -> A -> Real)
    (phi psi : Real)
    (U : A -> A -> Real) (W : A -> Real)
    (hU : forall a b, U a b = -U b a) :
    hamiltonQuadraticForm
        (perturbedCurvatureBlock K psi) P (perturbedMBlock tau M phi) U W =
      hamiltonQuadraticForm K P M U W +
        (phi / tau) * (∑ a, (W a) ^ 2) +
        psi * (∑ a, ∑ b, (U a b) ^ 2) := by
  classical
  unfold hamiltonQuadraticForm perturbedCurvatureBlock perturbedMBlock
  simp only [add_mul, Finset.sum_add_distrib]
  rw [perturbation_quadratic (A := A) psi U hU]
  simp_rw [diagonal_perturbation_quadratic (A := A) tau phi W]
  ring

theorem hamiltonPerturbedBlockQuadratic_ge_of_unshifted_bounds
    [Nonempty A]
    {tau : Real} (htau : 0 < tau)
    (K : A -> A -> A -> A -> Real)
    (P : A -> A -> A -> Real)
    (Mbar Ric : A -> A -> Real)
    (phi psi B : Real)
    (U : A -> A -> Real) (W : A -> Real)
    (hU : forall a b, U a b = -U b a)
    (hK : 0 <= ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * U a b * U c d)
    (hRic : 0 <= ∑ a, ∑ b, Ric a b * W a * W b)
    (hB : 0 <= B) (hpsi : 0 < psi)
    (hP : forall a b c, |P a b c| <= B)
    (hMbar : forall a b, |Mbar a b| <= B) :
    hamiltonQuadraticForm
        (perturbedCurvatureBlock K psi) P
        (perturbedMBlock tau
          (fun a b => Mbar a b + (1 / (2 * tau)) * Ric a b) phi) U W >=
      psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        (phi / tau -
            B * (Fintype.card A : Real) -
            2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi) *
          (∑ a, (W a) ^ 2) := by
  classical
  let U2 := ∑ a, ∑ b, (U a b) ^ 2
  let W2 := ∑ a, (W a) ^ 2
  let mixed := 2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)
  let mbarquad := ∑ a, ∑ b, Mbar a b * W a * W b
  let ricquad := ∑ a, ∑ b, Ric a b * W a * W b
  have hmixedAbs :
      |mixed| <= psi / 2 * U2 +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi * W2 := by
    exact DifferentialGeometry.Analysis.abs_two_mul_sum_mul_le P U W hpsi hP
  have hmixed :
      -(psi / 2 * U2 +
          2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi * W2) <= mixed :=
    neg_le_of_abs_le hmixedAbs
  have hmbarquadAbs :
      |mbarquad| <= B * (Fintype.card A : Real) * W2 := by
    exact DifferentialGeometry.Geometry.TensorField.Coordinates.abs_quadratic_sum_le
      Mbar W B hB hMbar
  have hmbarquad :
      -(B * (Fintype.card A : Real) * W2) <= mbarquad :=
    neg_le_of_abs_le hmbarquadAbs
  have hshift : 0 <= (1 / (2 * tau)) * ricquad :=
    mul_nonneg (one_div_pos.mpr (mul_pos (by norm_num) htau)).le hRic
  have hexp := hamiltonQuadraticForm_perturbed_expand (A := A) tau K P
    (fun a b => Mbar a b + (1 / (2 * tau)) * Ric a b) phi psi U W hU
  rw [hexp]
  unfold hamiltonQuadraticForm
  have hMsplit :
      (∑ a, ∑ b,
          (Mbar a b + (1 / (2 * tau)) * Ric a b) * W a * W b) =
        mbarquad + (1 / (2 * tau)) * ricquad := by
    dsimp only [mbarquad, ricquad]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  rw [hMsplit]
  change
    (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * U a b * U c d) +
        mixed + (mbarquad + (1 / (2 * tau)) * ricquad) +
          phi / tau * W2 + psi * U2 >= _
  dsimp only [U2, W2, ricquad] at hK hmixed hmbarquad hshift ⊢
  ring_nf at hmixed hmbarquad hshift ⊢
  linarith

end DifferentialGeometry.Analysis.Spectral
