import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import DifferentialGeometry.Analysis.InnerProductSpace.MatrixEuclidean

set_option autoImplicit false

noncomputable section

namespace Matrix

open scoped BigOperators

private lemma reaction_prod_erase_diagonal (l1 l2 l3 : Real) (i : Fin 3) :
    (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase i, ![l1, l2, l3] j) =
      (if i = 0 then l2 * l3 else if i = 1 then l1 * l3 else l1 * l2) := by
  fin_cases i
  · change (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase (0 : Fin 3),
      ![l1, l2, l3] j) = l2 * l3
    have hset : (Finset.univ : Finset (Fin 3)).erase (0 : Fin 3) =
        ({1, 2} : Finset (Fin 3)) := by
      ext j
      fin_cases j <;> simp
    rw [hset]
    simp
  · change (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase (1 : Fin 3),
      ![l1, l2, l3] j) = l1 * l3
    have hset : (Finset.univ : Finset (Fin 3)).erase (1 : Fin 3) =
        ({0, 2} : Finset (Fin 3)) := by
      ext j
      fin_cases j <;> simp
    rw [hset]
    simp
  · change (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase (2 : Fin 3),
      ![l1, l2, l3] j) = l1 * l2
    have hset : (Finset.univ : Finset (Fin 3)).erase (2 : Fin 3) =
        ({0, 1} : Finset (Fin 3)) := by
      ext j
      fin_cases j <;> simp
    rw [hset]
    simp

private lemma reaction_diagonal (l1 l2 l3 : Real) :
    Matrix.diagonal ![l1, l2, l3] * Matrix.diagonal ![l1, l2, l3] +
      (Matrix.diagonal ![l1, l2, l3]).adjugate =
      Matrix.diagonal
        ![l1 ^ 2 + l2 * l3, l2 ^ 2 + l1 * l3, l3 ^ 2 + l1 * l2] := by
  rw [Matrix.adjugate_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.mul_apply, reaction_prod_erase_diagonal] <;> ring

private lemma reaction_orthogonal_conj
    (O A : Matrix (Fin 3) (Fin 3) Real) (hO : O * O.transpose = 1) :
    (O * A * O.transpose) * (O * A * O.transpose) +
        (O * A * O.transpose).adjugate =
      O * (A * A + A.adjugate) * O.transpose := by
  have hOinv : O.transpose * O = 1 :=
    DifferentialGeometry.Analysis.InnerProductSpace.matrixTransposeMul_orthogonal O hO
  have hsq : (O * A * O.transpose) * (O * A * O.transpose) =
      O * (A * A) * O.transpose := by
    calc
      (O * A * O.transpose) * (O * A * O.transpose) =
          O * A * (O.transpose * O) * A * O.transpose := by
            simp only [Matrix.mul_assoc]
      _ = O * A * A * O.transpose := by
            rw [hOinv]
            simp
      _ = O * (A * A) * O.transpose := by
            simp only [Matrix.mul_assoc]
  have hadj :=
    DifferentialGeometry.Analysis.InnerProductSpace.adjugate_orthogonal_conj O A hO
  rw [hsq, hadj]
  simp only [mul_add, add_mul, Matrix.mul_assoc]

theorem curvatureOperatorReaction_posSemidef
    {A : Matrix (Fin 3) (Fin 3) Real} (hA : A.PosSemidef) :
    (A * A + A.adjugate).PosSemidef := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hev : ∀ i : Fin 3, 0 ≤ hAh.eigenvalues i := by
    intro i
    exact hA.eigenvalues_nonneg i
  let U : Matrix.unitaryGroup (Fin 3) Real := hAh.eigenvectorUnitary
  let D : Matrix (Fin 3) (Fin 3) Real := Matrix.diagonal hAh.eigenvalues
  have hU : (U : Matrix (Fin 3) (Fin 3) Real) *
      (U : Matrix (Fin 3) (Fin 3) Real).transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp U.prop)
  have hA_repr : A = (U : Matrix (Fin 3) (Fin 3) Real) * D *
      (U : Matrix (Fin 3) (Fin 3) Real).transpose := by
    have hspec := hAh.spectral_theorem
    simpa [U, D, Matrix.star_eq_conjTranspose] using hspec
  rw [hA_repr]
  rw [reaction_orthogonal_conj _ _ hU]
  have hR : (D * D + D.adjugate).PosSemidef := by
    let d : Fin 3 → Real := hAh.eigenvalues
    have hd : d = ![d 0, d 1, d 2] := by
      funext i
      fin_cases i <;> rfl
    have hD : D = Matrix.diagonal ![d 0, d 1, d 2] := by
      simpa [D, d] using congrArg Matrix.diagonal hd
    rw [hD, reaction_diagonal]
    apply Matrix.PosSemidef.diagonal
    intro i
    have hdn : ∀ j : Fin 3, 0 ≤ d j := by
      intro j
      simpa [d] using hev j
    fin_cases i
    · exact add_nonneg (sq_nonneg _) (mul_nonneg (hdn 1) (hdn 2))
    · exact add_nonneg (sq_nonneg _) (mul_nonneg (hdn 0) (hdn 2))
    · exact add_nonneg (sq_nonneg _) (mul_nonneg (hdn 0) (hdn 1))
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.PosSemidef.mul_mul_conjTranspose_same hR
      (U : Matrix (Fin 3) (Fin 3) Real))

theorem curvatureOperatorReaction_posDef_of_rank_two
    {A : Matrix (Fin 3) (Fin 3) Real} (hA : A.PosSemidef) (hrank : A.rank = 2) :
    (A * A + A.adjugate).PosDef := by
  let hH : A.IsHermitian := hA.isHermitian
  let d : Fin 3 → Real := hH.eigenvalues
  have hcard : Fintype.card {i // d i ≠ 0} = 2 := by
    rw [← hH.rank_eq_card_non_zero_eigs]
    exact hrank
  have hzero_card : Fintype.card {i // d i = 0} = 1 := by
    have hc := Fintype.card_subtype_compl (fun i : Fin 3 => d i ≠ 0)
    have hc' : Fintype.card {i // ¬ d i ≠ 0} =
        Fintype.card (Fin 3) - Fintype.card {i // d i ≠ 0} := hc
    rw [hcard] at hc'
    norm_num [Fintype.card_fin] at hc'
    simpa [not_ne_iff] using hc'
  obtain ⟨i₀, hi₀zero⟩ := Fintype.card_eq_one_iff.mp hzero_card
  have hi₀ : ∀ j : Fin 3, d j = 0 → j = i₀ := by
    intro j hj
    have heq := congrArg Subtype.val
      (hi₀zero (⟨j, hj⟩ : {i // d i = 0}))
    exact heq
  have hne_of_ne (i : Fin 3) (hi : i ≠ i₀) : d i ≠ 0 := by
    intro hz
    exact hi (hi₀ i hz)
  have hd_nonneg (i : Fin 3) : 0 ≤ d i := by
    exact hA.eigenvalues_nonneg i
  have hdiag_pos :
      0 < d 0 ^ 2 + d 1 * d 2 ∧
      0 < d 1 ^ 2 + d 0 * d 2 ∧
      0 < d 2 ^ 2 + d 0 * d 1 := by
    have hp0 : 0 < d 0 ^ 2 + d 1 * d 2 := by
      by_cases h0 : d 0 = 0
      · have hzero : (0 : Fin 3) = i₀ := hi₀ 0 h0
        have h1 : 0 < d 1 := lt_of_le_of_ne (hd_nonneg 1)
          (Ne.symm (hne_of_ne 1 (by simpa [hzero] using
            (show (1 : Fin 3) ≠ 0 by decide))))
        have h2 : 0 < d 2 := lt_of_le_of_ne (hd_nonneg 2)
          (Ne.symm (hne_of_ne 2 (by simpa [hzero] using
            (show (2 : Fin 3) ≠ 0 by decide))))
        simpa [h0] using (mul_pos h1 h2)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0)
          (mul_nonneg (hd_nonneg 1) (hd_nonneg 2))
    have hp1 : 0 < d 1 ^ 2 + d 0 * d 2 := by
      by_cases h1 : d 1 = 0
      · have hzero : (1 : Fin 3) = i₀ := hi₀ 1 h1
        have h0 : 0 < d 0 := lt_of_le_of_ne (hd_nonneg 0)
          (Ne.symm (hne_of_ne 0 (by simpa [hzero] using
            (show (0 : Fin 3) ≠ 1 by decide))))
        have h2 : 0 < d 2 := lt_of_le_of_ne (hd_nonneg 2)
          (Ne.symm (hne_of_ne 2 (by simpa [hzero] using
            (show (2 : Fin 3) ≠ 1 by decide))))
        simpa [h1] using (mul_pos h0 h2)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1)
          (mul_nonneg (hd_nonneg 0) (hd_nonneg 2))
    have hp2 : 0 < d 2 ^ 2 + d 0 * d 1 := by
      by_cases h2 : d 2 = 0
      · have hzero : (2 : Fin 3) = i₀ := hi₀ 2 h2
        have h0 : 0 < d 0 := lt_of_le_of_ne (hd_nonneg 0)
          (Ne.symm (hne_of_ne 0 (by simpa [hzero] using
            (show (0 : Fin 3) ≠ 2 by decide))))
        have h1 : 0 < d 1 := lt_of_le_of_ne (hd_nonneg 1)
          (Ne.symm (hne_of_ne 1 (by simpa [hzero] using
            (show (1 : Fin 3) ≠ 2 by decide))))
        simpa [h2] using (mul_pos h0 h1)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h2)
          (mul_nonneg (hd_nonneg 0) (hd_nonneg 1))
    exact ⟨hp0, hp1, hp2⟩
  let D : Matrix (Fin 3) (Fin 3) Real := Matrix.diagonal d
  have hRD : (D * D + D.adjugate).PosDef := by
    have hD : D = Matrix.diagonal ![d 0, d 1, d 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hD, reaction_diagonal]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact hdiag_pos.1
    · exact hdiag_pos.2.1
    · exact hdiag_pos.2.2
  let U : Matrix.unitaryGroup (Fin 3) Real := hH.eigenvectorUnitary
  have hU : (U : Matrix (Fin 3) (Fin 3) Real) *
      (U : Matrix (Fin 3) (Fin 3) Real).transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.prop)
  have hrepr : A = (U : Matrix (Fin 3) (Fin 3) Real) * D *
      (U : Matrix (Fin 3) (Fin 3) Real).transpose := by
    have hs := hH.spectral_theorem
    simpa [U, D, Matrix.star_eq_conjTranspose] using hs
  have hinj : Function.Injective (fun v : Fin 3 → Real =>
      Matrix.vecMul v (U : Matrix (Fin 3) (Fin 3) Real)) := by
    intro x y hxy
    have hxy' := congrArg (fun z : Fin 3 → Real =>
      Matrix.vecMul z (U : Matrix (Fin 3) (Fin 3) Real).transpose) hxy
    simpa [Matrix.vecMul_vecMul, hU, Matrix.vecMul_one] using hxy'
  rw [hrepr, reaction_orthogonal_conj _ _ hU]
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.PosDef.mul_mul_conjTranspose_same hRD hinj)

theorem rank_trichotomy_of_reaction_annihilation
    {A : Matrix (Fin 3) (Fin 3) Real} (hA : A.PosSemidef)
    (hnull : ∀ v : Fin 3 → Real,
      A.mulVec v = 0 → (A * A + A.adjugate).mulVec v = 0) :
    A.rank = 0 ∨ A.rank = 1 ∨ A.rank = 3 := by
  have hle : A.rank ≤ 3 := Matrix.rank_le_height A
  have htwo : A.rank ≠ 2 := by
    intro htwo
    have hdim : A.rank +
        Module.finrank Real (Matrix.mulVecLin A).ker = 3 := by
      simpa [Matrix.rank] using (Matrix.mulVecLin A).finrank_range_add_finrank_ker
    have hkerpos : 0 < Module.finrank Real (Matrix.mulVecLin A).ker := by
      omega
    obtain ⟨v, hvne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkerpos
    have hvker : A.mulVec v = 0 := LinearMap.mem_ker.mp v.2
    have hvreaction : (A * A + A.adjugate).mulVec v = 0 := hnull v hvker
    have hR : (A * A + A.adjugate).PosDef :=
      curvatureOperatorReaction_posDef_of_rank_two hA htwo
    have hvne' : (v : Fin 3 → Real) ≠ 0 := by
      intro h
      apply hvne
      exact Subtype.ext h
    have hpositive : 0 < dotProduct v ((A * A + A.adjugate).mulVec v) := by
      simpa [show star (v : Fin 3 → Real) = v from rfl] using
        hR.dotProduct_mulVec_pos hvne'
    rw [hvreaction] at hpositive
    simp at hpositive
  omega

end Matrix

namespace LinearMap

theorem reactionPolynomial_posSemidef
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →ₗ[ℝ] V} (hA : A.IsPositive) :
    ((2 : ℝ) • (A.comp A) - (LinearMap.trace ℝ V A) • A +
      (((LinearMap.trace ℝ V A) ^ 2 - LinearMap.trace ℝ V (A.comp A)) / 2) •
        LinearMap.id).IsPositive := by
  classical
  let n := Module.finrank ℝ V
  let b := hA.isSymmetric.eigenvectorBasis (show Module.finrank ℝ V = n from rfl)
  let d := hA.isSymmetric.eigenvalues (show Module.finrank ℝ V = n from rfl)
  have hd : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal d :=
    hA.isSymmetric.toMatrix_eigenvectorBasis rfl
  have hsq : LinearMap.toMatrix b.toBasis b.toBasis (A.comp A) =
      Matrix.diagonal (fun i => d i ^ 2) := by
    rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, hd,
      Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  have htr : LinearMap.trace ℝ V A = ∑ i, d i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, hd, Matrix.trace_diagonal]
  have htrsq : LinearMap.trace ℝ V (A.comp A) = ∑ i, d i ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, hsq, Matrix.trace_diagonal]
  have hdnonneg : ∀ i, 0 ≤ d i := by
    intro i
    exact hA.nonneg_eigenvalues rfl i
  apply (LinearMap.posSemidef_toMatrix_iff b).mp
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      ((2 : ℝ) • (A.comp A) - (LinearMap.trace ℝ V A) • A +
        (((LinearMap.trace ℝ V A) ^ 2 - LinearMap.trace ℝ V (A.comp A)) / 2) •
          LinearMap.id) = Matrix.diagonal
      (fun i => 2 * d i ^ 2 - (∑ j, d j) * d i +
        ((∑ j, d j) ^ 2 - ∑ j, d j ^ 2) / 2) := by
    simp only [map_add, map_sub, map_smul, LinearMap.toMatrix_id, hsq, hd, htr, htrsq]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, h]
  rw [hmat]
  apply Matrix.PosSemidef.diagonal
  intro i
  have hrest := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ.erase i) (f := d) (fun j _ => hdnonneg j)
  have hsum : ∑ j, d j = d i + ∑ j ∈ Finset.univ.erase i, d j := by
    exact (Finset.add_sum_erase _ d (Finset.mem_univ i)).symm
  have hsumsq : ∑ j, d j ^ 2 = d i ^ 2 + ∑ j ∈ Finset.univ.erase i, d j ^ 2 := by
    exact (Finset.add_sum_erase _ (fun j => d j ^ 2) (Finset.mem_univ i)).symm
  change 0 ≤ 2 * d i ^ 2 - (∑ j, d j) * d i +
    ((∑ j, d j) ^ 2 - ∑ j, d j ^ 2) / 2
  rw [hsum, hsumsq]
  nlinarith [sq_nonneg (d i)]

end LinearMap
