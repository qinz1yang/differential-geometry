module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Pinching

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem smul_second {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R)
    (c : ℝ) (x y z w : V) : R x (c • y) z w = c * R x y z w := by
  rw [hR.anti_first x (c • y), hR.smul_left c y x, hR.anti_first y x]
  ring

omit [FiniteDimensional ℝ V] in
private theorem smul_fourth {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R)
    (c : ℝ) (x y z w : V) : R x y z (c • w) = c * R x y z w := by
  rw [hR.anti_last x y z (c • w), hR.pair_swap x y (c • w) z,
    hR.smul_left c w z x y, hR.pair_swap w z x y, hR.anti_last x y z w]
  ring

omit [FiniteDimensional ℝ V] in
private theorem ricci_add_left
    {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R)
    {Ric : V → V → ℝ} {b : OrthonormalBasis (Fin 3) ℝ V}
    (hRic : ∀ x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (x y z : V) : Ric (x + y) z = Ric x z + Ric y z := by
  rw [hRic (x + y) z, hRic x z, hRic y z, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact hR.add_two (b i) x y (b i) z

omit [FiniteDimensional ℝ V] in
private theorem ricci_add_right
    {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R)
    {Ric : V → V → ℝ} {b : OrthonormalBasis (Fin 3) ℝ V}
    (hRic : ∀ x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (x y z : V) : Ric x (y + z) = Ric x y + Ric x z := by
  rw [hRic x (y + z), hRic x y, hRic x z, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact hR.add_four (b i) x (b i) y z

omit [FiniteDimensional ℝ V] in
private theorem ricci_smul_left
    {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R)
    {Ric : V → V → ℝ} {b : OrthonormalBasis (Fin 3) ℝ V}
    (hRic : ∀ x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (c : ℝ) (x z : V) : Ric (c • x) z = c * Ric x z := by
  rw [hRic (c • x) z, hRic x z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_second hR c (b i) x (b i) z

omit [FiniteDimensional ℝ V] in
private theorem ricci_smul_right
    {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R)
    {Ric : V → V → ℝ} {b : OrthonormalBasis (Fin 3) ℝ V}
    (hRic : ∀ x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (c : ℝ) (x z : V) : Ric x (c • z) = c * Ric x z := by
  rw [hRic x (c • z), hRic x z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_fourth hR c (b i) x (b i) z

omit [FiniteDimensional ℝ V] in
private theorem ricci_quadratic_basis
    {R : V → V → V → V → ℝ} (hR : IsAlgCurvForm R)
    {Ric : V → V → ℝ} {b : OrthonormalBasis (Fin 3) ℝ V}
    (hRic : ∀ x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (i j : Fin 3) (hsymm : Ric (b j) (b i) = Ric (b i) (b j)) (t : ℝ) :
    Ric (b i + t • b j) (b i + t • b j) =
      Ric (b i) (b i) + 2 * t * Ric (b i) (b j) + t ^ 2 * Ric (b j) (b j) := by
  rw [ricci_add_left hR hRic (b i) (t • b j) (b i + t • b j)]
  rw [ricci_add_right hR hRic (b i) (b i) (t • b j)]
  rw [ricci_add_right hR hRic (t • b j) (b i) (t • b j)]
  rw [ricci_smul_right hR hRic t (b i) (b j)]
  rw [ricci_smul_left hR hRic t (b j) (b i)]
  rw [ricci_smul_left hR hRic t (b j) (t • b j)]
  rw [ricci_smul_right hR hRic t (b j) (b j)]
  rw [hsymm]
  ring

omit [FiniteDimensional ℝ V] in
private theorem ricci_norm_identity
    (h : Module.finrank ℝ V = 3) (R : V → V → V → V → ℝ)
    (hR : IsAlgCurvForm R) (Ric : V → V → ℝ) (S : ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (hRic : ∀ x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (hS : S = ∑ i, Ric (b i) (b i)) :
    (∑ i, ∑ j, ∑ k, ∑ l, (R (b i) (b j) (b k) (b l)) ^ 2) =
      4 * (∑ i, ∑ j, (Ric (b i) (b j)) ^ 2) - S ^ 2 := by
  classical
  have hformula := eq_ricci_formula_of_finrank_eq_three h R hR Ric S b hRic hS
  have hcomp (i j k l : Fin 3) :
      R (b i) (b j) (b k) (b l) =
        Ric (b i) (b k) * delta3 j l - Ric (b j) (b k) * delta3 i l -
          Ric (b i) (b l) * delta3 j k + Ric (b j) (b l) * delta3 i k -
          (S / 2) * (delta3 i k * delta3 j l - delta3 j k * delta3 i l) := by
    have hh := hformula (b i) (b j) (b k) (b l)
    simpa [b.inner_eq_ite, delta3] using hh
  have hsymm : ∀ i j : Fin 3, Ric (b i) (b j) = Ric (b j) (b i) := by
    intro i j
    calc
      Ric (b i) (b j) = ∑ m : Fin 3, R (b m) (b i) (b m) (b j) := hRic (b i) (b j)
      _ = ∑ m : Fin 3, R (b m) (b j) (b m) (b i) := by
        apply Finset.sum_congr rfl
        intro m _
        exact hR.pair_swap (b m) (b i) (b m) (b j)
      _ = Ric (b j) (b i) := (hRic (b j) (b i)).symm
  have hSdiag : S = Ric (b 0) (b 0) + Ric (b 1) (b 1) + Ric (b 2) (b 2) := by
    rw [hS, Fin.sum_univ_three]
  rw [hSdiag]
  rw [hSdiag] at hcomp
  simp only [Fin.sum_univ_three]
  simp_rw [hcomp]
  simp only [delta3, Fin.reduceEq, Fin.isValue, ↓reduceIte, mul_zero, sub_zero, zero_sub]
  rw [hsymm 1 0, hsymm 2 0, hsymm 2 1]
  ring

omit [FiniteDimensional ℝ V] in
theorem riemannNormSq_le_three_mul_scalar_sq_of_ricci_nonneg
    (h : Module.finrank ℝ V = 3) (R : V → V → V → V → ℝ)
    (hR : IsAlgCurvForm R) (Ric : V → V → ℝ) (S : ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (hRic : ∀ x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (hS : S = ∑ i, Ric (b i) (b i))
    (hpos : ∀ x, 0 ≤ Ric x x) :
    ∑ i, ∑ j, ∑ k, ∑ l, (R (b i) (b j) (b k) (b l)) ^ 2 ≤ 3 * S ^ 2 := by
  classical
  let a : Fin 3 → Fin 3 → ℝ := fun i j => Ric (b i) (b j)
  have hsymm : ∀ i j : Fin 3, a i j = a j i := by
    intro i j
    change Ric (b i) (b j) = Ric (b j) (b i)
    calc
      Ric (b i) (b j) = ∑ m : Fin 3, R (b m) (b i) (b m) (b j) := hRic (b i) (b j)
      _ = ∑ m : Fin 3, R (b m) (b j) (b m) (b i) := by
        apply Finset.sum_congr rfl
        intro m _
        exact hR.pair_swap (b m) (b i) (b m) (b j)
      _ = Ric (b j) (b i) := (hRic (b j) (b i)).symm
  have hminor : ∀ i j : Fin 3, (a i j) ^ 2 ≤ a i i * a j j := by
    intro i j
    have hq : ∀ t : ℝ, 0 ≤ a j j * (t * t) + (2 * a i j) * t + a i i := by
      intro t
      have hp := hpos (b i + t • b j)
      have hqeq := ricci_quadratic_basis hR hRic i j (hsymm j i) t
      change Ric (b i + t • b j) (b i + t • b j) =
        a i i + 2 * t * a i j + t ^ 2 * a j j at hqeq
      rw [hqeq] at hp
      nlinarith
    have hdisc := discrim_le_zero (a := a j j) (b := 2 * a i j) (c := a i i) hq
    unfold discrim at hdisc
    nlinarith
  have hSdiag : S = a 0 0 + a 1 1 + a 2 2 := by
    rw [hS, Fin.sum_univ_three]
  have hsum_expand : (∑ i, ∑ j, (a i j) ^ 2) =
      (a 0 0) ^ 2 + (a 1 1) ^ 2 + (a 2 2) ^ 2 +
        2 * (a 0 1) ^ 2 + 2 * (a 0 2) ^ 2 + 2 * (a 1 2) ^ 2 := by
    simp only [Fin.sum_univ_three]
    rw [hsymm 1 0, hsymm 2 0, hsymm 2 1]
    ring
  have hmain : S ^ 2 - (∑ i, ∑ j, (a i j) ^ 2) =
      2 * (a 0 0 * a 1 1 - (a 0 1) ^ 2) +
        2 * (a 0 0 * a 2 2 - (a 0 2) ^ 2) +
        2 * (a 1 1 * a 2 2 - (a 1 2) ^ 2) := by
    rw [hSdiag, hsum_expand]
    ring
  have hsqle : (∑ i, ∑ j, (a i j) ^ 2) ≤ S ^ 2 := by
    nlinarith [hminor 0 1, hminor 0 2, hminor 1 2]
  have hnorm := ricci_norm_identity h R hR Ric S b hRic hS
  change (∑ i, ∑ j, ∑ k, ∑ l, (R (b i) (b j) (b k) (b l)) ^ 2) =
    4 * (∑ i, ∑ j, (a i j) ^ 2) - S ^ 2 at hnorm
  nlinarith


theorem sum_sq_le_three_mul_scalar_sq_of_algebraic_curvature
    {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hC : AlgebraicCurvatureSymmetries3 C)
    (Ric : Fin 3 → Fin 3 → ℝ) (S : ℝ)
    (hRic : ∀ i j, Ric i j = standardRicci3 C i j)
    (hS : S = standardScalar3 C)
    (hpos : ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, Ric i j * x i * x j) :
    ∑ i, ∑ j, ∑ k, ∑ l, (C i j k l) ^ 2 ≤ 3 * S ^ 2 := by
  classical
  have hstd := standardRiemannFromRicci3D_of_algebraic_curvature_symmetries hC
  have hRic_symm : ∀ i j, Ric i j = Ric j i := by
    intro i j
    rw [hRic i j, hRic j i]
    unfold standardRicci3
    rw [← hC.block_symm 0 i 0 j, ← hC.block_symm 1 i 1 j,
      ← hC.block_symm 2 i 2 j]
  have hcomp (i j k l : Fin 3) :
      C i j k l =
        Ric i k * delta3 j l - Ric j k * delta3 i l -
          Ric i l * delta3 j k + Ric j l * delta3 i k -
          (S / 2) * (delta3 i k * delta3 j l - delta3 i l * delta3 j k) := by
    rw [hstd i j k l]
    unfold standardRiemannFromRicciRhs3
    rw [← hRic, ← hRic, ← hRic, ← hRic, ← hS]
    ring_nf
  have hSdiag : S = Ric 0 0 + Ric 1 1 + Ric 2 2 := by
    rw [hS]
    unfold standardScalar3
    rw [← hRic 0 0, ← hRic 1 1, ← hRic 2 2]
  have hnorm : (∑ i, ∑ j, ∑ k, ∑ l, (C i j k l) ^ 2) =
      4 * (∑ i, ∑ j, (Ric i j) ^ 2) - S ^ 2 := by
    rw [hSdiag]
    rw [hSdiag] at hcomp
    simp only [Fin.sum_univ_three]
    simp_rw [hcomp]
    simp only [delta3, Fin.reduceEq, Fin.isValue, ↓reduceIte, mul_zero, sub_zero, zero_sub]
    rw [hRic_symm 1 0, hRic_symm 2 0, hRic_symm 2 1]
    ring
  have hminor01 : (Ric 0 1) ^ 2 ≤ Ric 0 0 * Ric 1 1 := by
    have hq : ∀ t : ℝ, 0 ≤ Ric 1 1 * (t * t) + (2 * Ric 0 1) * t + Ric 0 0 := by
      intro t
      have hp := hpos (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then t else 0)
      simp [Fin.sum_univ_three, hRic_symm] at hp
      nlinarith
    have hdisc := discrim_le_zero (a := Ric 1 1) (b := 2 * Ric 0 1) (c := Ric 0 0) hq
    unfold discrim at hdisc
    nlinarith
  have hminor02 : (Ric 0 2) ^ 2 ≤ Ric 0 0 * Ric 2 2 := by
    have hq : ∀ t : ℝ, 0 ≤ Ric 2 2 * (t * t) + (2 * Ric 0 2) * t + Ric 0 0 := by
      intro t
      have hp := hpos (fun k : Fin 3 => if k = 0 then 1 else if k = 2 then t else 0)
      simp [Fin.sum_univ_three, hRic_symm] at hp
      nlinarith
    have hdisc := discrim_le_zero (a := Ric 2 2) (b := 2 * Ric 0 2) (c := Ric 0 0) hq
    unfold discrim at hdisc
    nlinarith
  have hminor12 : (Ric 1 2) ^ 2 ≤ Ric 1 1 * Ric 2 2 := by
    have hq : ∀ t : ℝ, 0 ≤ Ric 2 2 * (t * t) + (2 * Ric 1 2) * t + Ric 1 1 := by
      intro t
      have hp := hpos (fun k : Fin 3 => if k = 1 then 1 else if k = 2 then t else 0)
      simp [Fin.sum_univ_three, hRic_symm] at hp
      nlinarith
    have hdisc := discrim_le_zero (a := Ric 2 2) (b := 2 * Ric 1 2) (c := Ric 1 1) hq
    unfold discrim at hdisc
    nlinarith
  have hsum_expand : (∑ i, ∑ j, (Ric i j) ^ 2) =
      (Ric 0 0) ^ 2 + (Ric 1 1) ^ 2 + (Ric 2 2) ^ 2 +
        2 * (Ric 0 1) ^ 2 + 2 * (Ric 0 2) ^ 2 + 2 * (Ric 1 2) ^ 2 := by
    simp only [Fin.sum_univ_three]
    rw [hRic_symm 1 0, hRic_symm 2 0, hRic_symm 2 1]
    ring
  have hmain : S ^ 2 - (∑ i, ∑ j, (Ric i j) ^ 2) =
      2 * (Ric 0 0 * Ric 1 1 - (Ric 0 1) ^ 2) +
        2 * (Ric 0 0 * Ric 2 2 - (Ric 0 2) ^ 2) +
        2 * (Ric 1 1 * Ric 2 2 - (Ric 1 2) ^ 2) := by
    rw [hSdiag, hsum_expand]
    ring
  have hsqle : (∑ i, ∑ j, (Ric i j) ^ 2) ≤ S ^ 2 := by
    nlinarith [hminor01, hminor02, hminor12]
  nlinarith

theorem sectional_norm_sq_le_three_mul_scalar_sq
    (l1 l2 l3 : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3) :
    (l1 + l2 - l3) ^ 2 + (l1 + l3 - l2) ^ 2 + (l2 + l3 - l1) ^ 2 ≤
      3 * (l1 + l2 + l3) ^ 2 := by
  have h := ricciEigenNormSq3_le_scalar_sq_of_nonnegative l1 l2 l3 h1 h2 h3
  unfold ricciEigenNormSq3 ricciEigenScalar3 at h
  nlinarith

end DifferentialGeometry.Geometry.Curvature
