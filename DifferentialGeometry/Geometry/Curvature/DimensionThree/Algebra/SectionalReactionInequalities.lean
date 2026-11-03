module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import DifferentialGeometry.Analysis.InnerProductSpace.MatrixEuclidean

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Analysis.InnerProductSpace
open scoped Matrix.Norms.Frobenius

def hamiltonIveyMatrixReaction (A : Matrix (Fin 3) (Fin 3) Real) :
    Matrix (Fin 3) (Fin 3) Real :=
  2 • (A * A + A.adjugate)

private lemma euclid_norm_le_of_entry_le {D : Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ i j, |D i j| ≤ C) : ‖matrixToEuclidean D‖ ≤ 3 * C := by
  rw [matrixToEuclidean_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * C)]
  apply Real.sqrt_le_sqrt
  calc
      (∑ i, ∑ j, ‖D i j‖ ^ (2 : ℝ)) = ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
        simp_rw [Real.rpow_two]
    _ = ∑ ij : Fin 3 × Fin 3, ‖D ij.1 ij.2‖ ^ 2 := by
        rw [← Finset.sum_product', Finset.univ_product_univ]
    _ ≤ ∑ ij : Fin 3 × Fin 3, C ^ 2 := by
        apply Finset.sum_le_sum
        intro ij hij
        exact pow_le_pow_left₀ (by positivity) (by simpa [abs_of_nonneg] using hD ij.1 ij.2) 2
    _ = (3 * C) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

private lemma matrix_product_entry_sub_abs_le
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hA : ‖matrixToEuclidean A‖ ≤ R) (hB : ‖matrixToEuclidean B‖ ≤ R)
    (p q r s : Fin 3) :
    |A p q * A r s - B p q * B r s| ≤ 2 * R * ‖matrixToEuclidean (A - B)‖ := by
  have h1 : |A p q - B p q| ≤ ‖matrixToEuclidean (A - B)‖ := by
    have h := euclid_entry_le_norm (matrixToEuclidean (A - B)) (p, q)
    simpa [matrixToEuclidean_sub] using h
  have h2 : |A r s| ≤ R := by
    have h := euclid_entry_le_norm (matrixToEuclidean A) (r, s)
    simpa using le_trans h hA
  have h3 : |B p q| ≤ R := by
    have h := euclid_entry_le_norm (matrixToEuclidean B) (p, q)
    simpa using le_trans h hB
  have h4 : |A r s - B r s| ≤ ‖matrixToEuclidean (A - B)‖ := by
    have h := euclid_entry_le_norm (matrixToEuclidean (A - B)) (r, s)
    simpa [matrixToEuclidean_sub] using h
  calc
    |A p q * A r s - B p q * B r s| ≤
        |A p q * A r s - B p q * A r s| + |B p q * A r s - B p q * B r s| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_sub_le (A p q * A r s) (B p q * A r s) (B p q * B r s)
    _ = |A p q - B p q| * |A r s| + |B p q| * |A r s - B r s| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    _ ≤ ‖matrixToEuclidean (A - B)‖ * R + R * ‖matrixToEuclidean (A - B)‖ := by
      exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul h3 h4 (abs_nonneg _) hR)
    _ = 2 * R * ‖matrixToEuclidean (A - B)‖ := by ring

private lemma two_monomial_sub_abs_le (x1 x2 y1 y2 z1 z2 w1 w2 : ℝ) :
    |(x1 * x2 - y1 * y2) - (z1 * z2 - w1 * w2)| ≤
      |x1 * x2 - z1 * z2| + |y1 * y2 - w1 * w2| := by
  have h : (x1 * x2 - y1 * y2) - (z1 * z2 - w1 * w2) =
      (x1 * x2 - z1 * z2) - (y1 * y2 - w1 * w2) := by ring
  rw [h]
  simpa [sub_zero, abs_neg, abs_sub_comm] using
    (abs_sub_le (x1 * x2 - z1 * z2) (0 : ℝ) (y1 * y2 - w1 * w2))

private lemma two_monomial_sub_abs_le' (x1 x2 y1 y2 z1 z2 w1 w2 : ℝ) :
    |-(x1 * x2) + y1 * y2 - (-(z1 * z2) + w1 * w2)| ≤
      |x1 * x2 - z1 * z2| + |y1 * y2 - w1 * w2| := by
  have h : -(x1 * x2) + y1 * y2 - (-(z1 * z2) + w1 * w2) =
      (y1 * y2 - x1 * x2) - (w1 * w2 - z1 * z2) := by ring
  rw [h]
  simpa [add_comm] using two_monomial_sub_abs_le y1 y2 x1 x2 w1 w2 z1 z2

private lemma matrix_adjugate_sub_norm_le
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hA : ‖matrixToEuclidean A‖ ≤ R) (hB : ‖matrixToEuclidean B‖ ≤ R) :
    ‖matrixToEuclidean (A.adjugate - B.adjugate)‖ ≤
      12 * R * ‖matrixToEuclidean (A - B)‖ := by
  have hnorm : ‖matrixToEuclidean (A.adjugate - B.adjugate)‖ ≤
      3 * (4 * R * ‖matrixToEuclidean (A - B)‖) := by
    apply euclid_norm_le_of_entry_le
    · positivity
    · intro i j
      simp_rw [Matrix.adjugate_fin_three]
      fin_cases i <;> fin_cases j <;> simp
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 1 1 2 2
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 1 2 2 1
        have h := two_monomial_sub_abs_le (A 1 1) (A 2 2) (A 1 2) (A 2 1)
          (B 1 1) (B 2 2) (B 1 2) (B 2 1)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 2 2 1
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 1 2 2
        have h := two_monomial_sub_abs_le' (A 0 1) (A 2 2) (A 0 2) (A 2 1)
          (B 0 1) (B 2 2) (B 0 2) (B 2 1)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 1 1 2
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 2 1 1
        have h := two_monomial_sub_abs_le (A 0 1) (A 1 2) (A 0 2) (A 1 1)
          (B 0 1) (B 1 2) (B 0 2) (B 1 1)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 1 2 2 0
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 1 0 2 2
        have h := two_monomial_sub_abs_le' (A 1 0) (A 2 2) (A 1 2) (A 2 0)
          (B 1 0) (B 2 2) (B 1 2) (B 2 0)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 0 2 2
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 2 2 0
        have h := two_monomial_sub_abs_le (A 0 0) (A 2 2) (A 0 2) (A 2 0)
          (B 0 0) (B 2 2) (B 0 2) (B 2 0)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 2 1 0
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 0 1 2
        have h := two_monomial_sub_abs_le' (A 0 0) (A 1 2) (A 0 2) (A 1 0)
          (B 0 0) (B 1 2) (B 0 2) (B 1 0)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 1 0 2 1
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 1 1 2 0
        have h := two_monomial_sub_abs_le (A 1 0) (A 2 1) (A 1 1) (A 2 0)
          (B 1 0) (B 2 1) (B 1 1) (B 2 0)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 1 2 0
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 0 2 1
        have h := two_monomial_sub_abs_le' (A 0 0) (A 2 1) (A 0 1) (A 2 0)
          (B 0 0) (B 2 1) (B 0 1) (B 2 0)
        nlinarith
      · have h1 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 0 1 1
        have h2 := matrix_product_entry_sub_abs_le A B R hR hA hB 0 1 1 0
        have h := two_monomial_sub_abs_le (A 0 0) (A 1 1) (A 0 1) (A 1 0)
          (B 0 0) (B 1 1) (B 0 1) (B 1 0)
        nlinarith
  nlinarith [hnorm]

private lemma matrix_square_sub_norm_le
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ)
    (hA : ‖matrixToEuclidean A‖ ≤ R) (hB : ‖matrixToEuclidean B‖ ≤ R) :
    ‖matrixToEuclidean (A * A - B * B)‖ ≤ 2 * R * ‖matrixToEuclidean (A - B)‖ := by
  have hident : A * A - B * B = A * (A - B) + (A - B) * B := by
    ext i j
    simp [Matrix.mul_apply, sub_mul, mul_sub]
  calc
    ‖matrixToEuclidean (A * A - B * B)‖ = ‖matrixToEuclidean (A * (A - B) + (A - B) * B)‖ := by
      rw [hident]
    _ ≤ ‖matrixToEuclidean (A * (A - B))‖ + ‖matrixToEuclidean ((A - B) * B)‖ := by
      rw [matrixToEuclidean_add]
      exact norm_add_le _ _
    _ ≤ ‖matrixToEuclidean A‖ * ‖matrixToEuclidean (A - B)‖ +
        ‖matrixToEuclidean (A - B)‖ * ‖matrixToEuclidean B‖ := by
      exact add_le_add (matrixToEuclidean_mul_norm_le A (A - B))
        (matrixToEuclidean_mul_norm_le (A - B) B)
    _ ≤ R * ‖matrixToEuclidean (A - B)‖ + ‖matrixToEuclidean (A - B)‖ * R := by
      have h1 : ‖matrixToEuclidean A‖ * ‖matrixToEuclidean (A - B)‖ ≤
          R * ‖matrixToEuclidean (A - B)‖ :=
        mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      have h2 : ‖matrixToEuclidean (A - B)‖ * ‖matrixToEuclidean B‖ ≤
          ‖matrixToEuclidean (A - B)‖ * R :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg _)
      exact add_le_add h1 h2
    _ = 2 * R * ‖matrixToEuclidean (A - B)‖ := by ring

theorem norm_hamiltonIveyMatrixReaction_sub_le
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hA : ‖matrixToEuclidean A‖ ≤ R) (hB : ‖matrixToEuclidean B‖ ≤ R) :
    ‖matrixToEuclidean (hamiltonIveyMatrixReaction A - hamiltonIveyMatrixReaction B)‖ ≤
      28 * R * ‖matrixToEuclidean (A - B)‖ := by
  have hsq := matrix_square_sub_norm_le A B R hA hB
  have hadj := matrix_adjugate_sub_norm_le A B R hR hA hB
  have hsum : matrixToEuclidean (A * A - B * B + (A.adjugate - B.adjugate)) =
      matrixToEuclidean (A * A - B * B) + matrixToEuclidean (A.adjugate - B.adjugate) := by
    exact matrixToEuclidean_add (A * A - B * B) (A.adjugate - B.adjugate)
  have hnorm : ‖matrixToEuclidean (A * A - B * B + (A.adjugate - B.adjugate))‖ ≤
      2 * R * ‖matrixToEuclidean (A - B)‖ + 12 * R * ‖matrixToEuclidean (A - B)‖ := by
    rw [hsum]
    exact (norm_add_le (matrixToEuclidean (A * A - B * B))
      (matrixToEuclidean (A.adjugate - B.adjugate))).trans (add_le_add hsq hadj)
  calc
    ‖matrixToEuclidean (hamiltonIveyMatrixReaction A - hamiltonIveyMatrixReaction B)‖ = ‖
        matrixToEuclidean ((2 : ℝ) • (A * A - B * B + (A.adjugate - B.adjugate)))‖ := by
      congr 1
      ext ij
      unfold hamiltonIveyMatrixReaction
      simp only [matrixToEuclidean, WithLp.ofLp_toLp, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul]
      ring
    _ = 2 * ‖matrixToEuclidean (A * A - B * B + (A.adjugate - B.adjugate))‖ := by
      rw [matrixToEuclidean_smul (2 : ℝ)]
      rw [norm_smul]
      norm_num
    _ ≤ 2 * (2 * R * ‖matrixToEuclidean (A - B)‖ + 12 * R * ‖matrixToEuclidean (A - B)‖) := by
      exact mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = 28 * R * ‖matrixToEuclidean (A - B)‖ := by ring


end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
