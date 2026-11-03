module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace DifferentialGeometry.Geometry.Curvature

private theorem abs_le_sqrt_sum_sq {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (a : ι) :
    |f a| ≤ Real.sqrt (∑ i, f i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun i _ => sq_nonneg (f i)) (Finset.mem_univ a)

theorem norm_rm_le_ricci_of_finrank_three
    {R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (h : AlgebraicCurvatureSymmetries3 R) :
    Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (R i j k l) ^ 2) ≤
      63 * Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (standardRicci3 R i j) ^ 2) := by
  let K := Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (standardRicci3 R i j) ^ 2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hRic (i j : Fin 3) : |standardRicci3 R i j| ≤ K := by
    have h := abs_le_sqrt_sum_sq
      (fun p : Fin 3 × Fin 3 => standardRicci3 R p.1 p.2) (i, j)
    simpa [K, Fintype.sum_prod_type] using h
  have hscalar : |standardScalar3 R| ≤ 3 * K := by
    unfold standardScalar3
    have hh := (abs_add_le (standardRicci3 R 0 0 + standardRicci3 R 1 1)
      (standardRicci3 R 2 2)).trans
      (add_le_add (abs_add_le (standardRicci3 R 0 0) (standardRicci3 R 1 1)) le_rfl)
    linarith [hRic 0 0, hRic 1 1, hRic 2 2]
  have hd (i j : Fin 3) : |delta3 i j| ≤ 1 := by
    unfold delta3
    split <;> norm_num
  have hdp (i j k l : Fin 3) : |delta3 i j * delta3 k l| ≤ 1 := by
    rw [abs_mul]
    have hh := mul_le_mul (hd i j) (hd k l) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using hh
  have hRd (i j k l : Fin 3) : |standardRicci3 R i j * delta3 k l| ≤ K := by
    rw [abs_mul]
    have hh := mul_le_mul (hRic i j) (hd k l) (abs_nonneg _) hK
    simpa only [mul_one] using hh
  have hswap (i j k l : Fin 3) : |R i j l k| ≤ 7 * K := by
    rw [displayedRiemannFromRicci3D_of_algebraic_curvature_symmetries h]
    unfold displayedRiemannFromRicciRhs3
    have hdet : |delta3 i l * delta3 j k - delta3 j l * delta3 i k| ≤ 2 := by
      have hh := abs_sub (delta3 i l * delta3 j k) (delta3 j l * delta3 i k)
      linarith [hdp i l j k, hdp j l i k]
    have hlast : |(1 / 2 : ℝ) * standardScalar3 R *
        (delta3 i l * delta3 j k - delta3 j l * delta3 i k)| ≤ 3 * K := by
      rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hscalar (by norm_num)) hdet
        (abs_nonneg _) (by positivity : 0 ≤ (1 / 2 : ℝ) * (3 * K))
      nlinarith
    have h1 := abs_sub
      (standardRicci3 R i l * delta3 j k) (standardRicci3 R j l * delta3 i k)
    have h2 := abs_sub
      (standardRicci3 R i l * delta3 j k - standardRicci3 R j l * delta3 i k)
      (standardRicci3 R i k * delta3 j l)
    have h3 := abs_add_le
      (standardRicci3 R i l * delta3 j k - standardRicci3 R j l * delta3 i k -
        standardRicci3 R i k * delta3 j l) (standardRicci3 R j k * delta3 i l)
    have h4 := abs_sub
      (standardRicci3 R i l * delta3 j k - standardRicci3 R j l * delta3 i k -
        standardRicci3 R i k * delta3 j l + standardRicci3 R j k * delta3 i l)
      ((1 / 2 : ℝ) * standardScalar3 R * (delta3 i l * delta3 j k - delta3 j l * delta3 i k))
    linarith [hRd i l j k, hRd j l i k, hRd i k j l, hRd j k i l]
  have hcomp (i j k l : Fin 3) : |R i j k l| ≤ 7 * K :=
    hswap i j l k
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (R i j k l) ^ 2) ≤
      ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _k : Fin 3, ∑ _l : Fin 3, (7 * K) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcomp i j k l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith

end DifferentialGeometry.Geometry.Curvature
