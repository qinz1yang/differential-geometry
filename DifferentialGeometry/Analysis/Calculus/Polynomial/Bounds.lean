module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

open scoped BigOperators

def polynomialCoefficientBound {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (C : σ → ℝ) : ℝ :=
  ∑ d ∈ P.support, |P.coeff d| * ∏ i : σ, C i ^ d i

theorem polynomialCoefficientBound_nonneg {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) {C : σ → ℝ} (hC : ∀ i, 0 ≤ C i) :
    0 ≤ polynomialCoefficientBound P C := by
  exact Finset.sum_nonneg fun d _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hC i) _)

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis

open scoped BigOperators

theorem abs_mvPolynomial_eval_le_coefficientBound {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) {v C : σ → ℝ}
    (hv : ∀ i, |v i| ≤ C i) :
    |MvPolynomial.eval v P| ≤
      ∑ d ∈ P.support, |P.coeff d| * ∏ i : σ, C i ^ d i := by
  classical
  rw [MvPolynomial.eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun d _ => ?_
  rw [abs_mul, Finset.abs_prod]
  simp only [abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
    (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hv i) _)

end DifferentialGeometry.Analysis
