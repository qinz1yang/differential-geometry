import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Analysis.InnerProductSpace.MatrixEuclidean
import DifferentialGeometry.Analysis.Matrix.ThreeByThreeReaction

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Analysis.InnerProductSpace
open scoped BigOperators RealInnerProductSpace

def curvatureOperatorReaction3
    (A : Matrix (Fin 3) (Fin 3) Real) : Matrix (Fin 3) (Fin 3) Real :=
  A * A + A.adjugate

def curvatureOperatorReactionEndomorphism3
    {V : Type*} [AddCommGroup V] [Module Real V]
    [finite : FiniteDimensional Real V]
    (A : V →ₗ[Real] V) : V →ₗ[Real] V :=
  let _ := finite
  (2 : Real) • (A.comp A) - (LinearMap.trace Real V A) • A +
      (((LinearMap.trace Real V A) ^ 2 - LinearMap.trace Real V (A.comp A)) / (2 : Real)) •
        LinearMap.id

theorem curvatureOperatorReactionEndomorphism3_commute
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) :
    Commute A (curvatureOperatorReactionEndomorphism3 A) := by
  change A.comp (curvatureOperatorReactionEndomorphism3 A) =
    (curvatureOperatorReactionEndomorphism3 A).comp A
  unfold curvatureOperatorReactionEndomorphism3
  ext v
  simp

theorem curvatureOperatorReactionEndomorphism3_smul
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (r : ℝ) (A : V →ₗ[ℝ] V) :
    curvatureOperatorReactionEndomorphism3 (r • A) =
      r ^ 2 • curvatureOperatorReactionEndomorphism3 A := by
  have hsq : (r • A).comp (r • A) = r ^ 2 • A.comp A := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, pow_two]
  unfold curvatureOperatorReactionEndomorphism3
  rw [hsq]
  simp only [map_smul, smul_eq_mul, smul_add, smul_sub, smul_smul]
  module

theorem trace_curvatureOperatorReactionEndomorphism3
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V (curvatureOperatorReactionEndomorphism3 A) =
      ((LinearMap.trace ℝ V A) ^ 2 + LinearMap.trace ℝ V (A.comp A)) / 2 := by
  unfold curvatureOperatorReactionEndomorphism3
  simp only [map_add, map_sub, map_smul, smul_eq_mul, LinearMap.trace_id, hdim,
    Nat.cast_ofNat]
  ring

theorem curvatureOperatorReactionEndomorphism3_smul_id
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) (r : ℝ) :
    curvatureOperatorReactionEndomorphism3 (r • (LinearMap.id : V →ₗ[ℝ] V)) =
      (2 * r ^ 2) • LinearMap.id := by
  have hsq : (r • (LinearMap.id : V →ₗ[ℝ] V)).comp (r • LinearMap.id) =
      (r * r) • LinearMap.id := by
    ext v
    simp [smul_smul]
  unfold curvatureOperatorReactionEndomorphism3
  rw [hsq]
  simp only [map_smul, LinearMap.trace_id, hdim, Nat.cast_ofNat]
  rw [smul_smul, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  ring

theorem curvatureOperatorReactionEndomorphism3_conj
    {W W' : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W']
    (e : W ≃ₗ[ℝ] W') (A : W →ₗ[ℝ] W) :
    curvatureOperatorReactionEndomorphism3 (e.conj A) =
      e.conj (curvatureOperatorReactionEndomorphism3 A) := by
  unfold curvatureOperatorReactionEndomorphism3
  rw [← e.conj_comp, LinearMap.trace_conj', LinearMap.trace_conj']
  simp only [map_add, map_sub, map_smul, e.conj_comp, e.conj_id]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem curvatureOperatorReactionEndomorphism3_isSymmetric
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) :
    (curvatureOperatorReactionEndomorphism3 A).IsSymmetric := by
  have hsq : (A.comp A).IsSymmetric := by
    intro x y
    change ⟪A (A x), y⟫ = ⟪x, A (A y)⟫
    rw [hA, hA]
  exact ((hsq.smul (by simp)).sub (hA.smul (by simp))).add
    (LinearMap.IsSymmetric.id.smul (by simp))

def curvatureOperatorReactionSelfAdjoint3 (A : selfAdjoint (E →L[ℝ] E)) :
    selfAdjoint (E →L[ℝ] E) :=
  ⟨(curvatureOperatorReactionEndomorphism3 (A : E →L[ℝ] E).toLinearMap).toContinuousLinearMap,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (curvatureOperatorReactionEndomorphism3_isSymmetric _
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.property))⟩

theorem curvatureOperatorReactionSelfAdjoint3_coe (A : selfAdjoint (E →L[ℝ] E)) :
    (curvatureOperatorReactionSelfAdjoint3 A : E →L[ℝ] E) =
      (curvatureOperatorReactionEndomorphism3 (A : E →L[ℝ] E).toLinearMap).toContinuousLinearMap := rfl

theorem curvatureOperatorReactionSelfAdjoint3_smul
    (r : ℝ) (A : selfAdjoint (E →L[ℝ] E)) :
    curvatureOperatorReactionSelfAdjoint3 (r • A) =
      r ^ 2 • curvatureOperatorReactionSelfAdjoint3 A := by
  apply Subtype.ext
  change (curvatureOperatorReactionEndomorphism3
    (r • (A : E →L[ℝ] E).toLinearMap)).toContinuousLinearMap =
    r ^ 2 • (curvatureOperatorReactionEndomorphism3
      (A : E →L[ℝ] E).toLinearMap).toContinuousLinearMap
  rw [curvatureOperatorReactionEndomorphism3_smul]
  rfl

end

private theorem curvatureOperatorReaction3_eq_trace_polynomial
    (A : Matrix (Fin 3) (Fin 3) Real) :
    curvatureOperatorReaction3 A =
      (2 : Real) • (A * A) - A.trace • A +
        ((A.trace ^ 2 - (A * A).trace) / (2 : Real)) •
          (1 : Matrix (Fin 3) (Fin 3) Real) := by
  unfold curvatureOperatorReaction3
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem curvatureOperatorReactionEndomorphism3_toMatrix
    {V : Type*} [AddCommGroup V] [Module Real V] [FiniteDimensional Real V]
    (basis : Module.Basis (Fin 3) Real V) (A : V →ₗ[Real] V) :
    LinearMap.toMatrix basis basis (curvatureOperatorReactionEndomorphism3 A) =
      curvatureOperatorReaction3 (LinearMap.toMatrix basis basis A) := by
  classical
  let B := LinearMap.toMatrix basis basis A
  have htrace : LinearMap.trace Real V A = B.trace :=
    LinearMap.trace_eq_matrix_trace Real basis A
  have htraceSq : LinearMap.trace Real V (A.comp A) = (B * B).trace := by
    rw [LinearMap.trace_eq_matrix_trace Real basis, LinearMap.toMatrix_comp basis basis basis]
  unfold curvatureOperatorReactionEndomorphism3
  simp only [map_add, map_sub, map_smul, LinearMap.toMatrix_id]
  rw [LinearMap.toMatrix_comp basis basis basis, htrace, htraceSq]
  exact (curvatureOperatorReaction3_eq_trace_polynomial B).symm

private lemma diagProduct_erase_curvatureReaction3
    (l1 l2 l3 : Real) (i : Fin 3) :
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

theorem curvatureOperatorReaction3_diagonal (l1 l2 l3 : Real) :
    curvatureOperatorReaction3 (Matrix.diagonal ![l1, l2, l3]) =
      Matrix.diagonal
        ![l1 ^ 2 + l2 * l3, l2 ^ 2 + l1 * l3, l3 ^ 2 + l1 * l2] := by
  unfold curvatureOperatorReaction3
  rw [Matrix.adjugate_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.mul_apply,
      diagProduct_erase_curvatureReaction3] <;> ring

theorem trace_curvatureOperatorReactionEndomorphism3_eq_eigenvalues
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) :
    LinearMap.trace ℝ E (curvatureOperatorReactionEndomorphism3 A) =
      (hA.eigenvalues hdim 0) ^ 2 + (hA.eigenvalues hdim 1) ^ 2 +
      (hA.eigenvalues hdim 2) ^ 2 +
      hA.eigenvalues hdim 0 * hA.eigenvalues hdim 1 +
      hA.eigenvalues hdim 0 * hA.eigenvalues hdim 2 +
      hA.eigenvalues hdim 1 * hA.eigenvalues hdim 2 := by
  let b := (hA.eigenvectorBasis hdim).toBasis
  have hdiag : LinearMap.toMatrix b b A =
      Matrix.diagonal ![hA.eigenvalues hdim 0, hA.eigenvalues hdim 1,
        hA.eigenvalues hdim 2] := by
    rw [hA.toMatrix_eigenvectorBasis hdim]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ b, curvatureOperatorReactionEndomorphism3_toMatrix,
    hdiag, curvatureOperatorReaction3_diagonal]
  simp only [Matrix.trace, Matrix.diag_diagonal, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem curvatureOperatorReaction3_orthogonal_conj
    (O A : Matrix (Fin 3) (Fin 3) Real) (hO : O * O.transpose = 1) :
    curvatureOperatorReaction3 (O * A * O.transpose) =
      O * curvatureOperatorReaction3 A * O.transpose := by
  unfold curvatureOperatorReaction3
  have hOinv : O.transpose * O = 1 := matrixTransposeMul_orthogonal O hO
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
  have hadj := adjugate_orthogonal_conj O A hO
  rw [hsq, hadj]
  simp only [mul_add, add_mul, Matrix.mul_assoc]

theorem curvatureOperatorReaction3_commute
    (A : Matrix (Fin 3) (Fin 3) Real) :
    Commute A (curvatureOperatorReaction3 A) := by
  change A * curvatureOperatorReaction3 A = curvatureOperatorReaction3 A * A
  unfold curvatureOperatorReaction3
  rw [mul_add, add_mul, Matrix.mul_adjugate, Matrix.adjugate_mul]
  simp [mul_assoc]

theorem curvatureOperatorReaction3_posSemidef
    {A : Matrix (Fin 3) (Fin 3) Real} (hA : A.PosSemidef) :
    (curvatureOperatorReaction3 A).PosSemidef := by
  simpa [curvatureOperatorReaction3] using
    (Matrix.curvatureOperatorReaction_posSemidef (A := A) hA)

theorem curvatureOperatorReaction3_diagonal_rank_two_null_direction
    (a b : Real) :
    curvatureOperatorReaction3 (Matrix.diagonal ![a, b, 0]) 2 2 = a * b := by
  rw [curvatureOperatorReaction3_diagonal]
  simp [Matrix.diagonal]

theorem curvatureOperatorReaction3_diagonal_rank_two_null_direction_pos
    {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    0 < curvatureOperatorReaction3 (Matrix.diagonal ![a, b, 0]) 2 2 := by
  rw [curvatureOperatorReaction3_diagonal_rank_two_null_direction]
  exact mul_pos ha hb

theorem curvatureOperatorReaction3_diagonal_rank_two_excluded
    {a b : Real} (ha : 0 < a) (hb : 0 < b)
    (hnull : curvatureOperatorReaction3 (Matrix.diagonal ![a, b, 0]) 2 2 = 0) :
    False := by
  have hpos := curvatureOperatorReaction3_diagonal_rank_two_null_direction_pos ha hb
  linarith

theorem curvatureOperatorReaction3_posDef_of_rank_two
    {A : Matrix (Fin 3) (Fin 3) Real} (hA : A.PosSemidef) (hrank : A.rank = 2) :
    (curvatureOperatorReaction3 A).PosDef := by
  simpa [curvatureOperatorReaction3] using
    (Matrix.curvatureOperatorReaction_posDef_of_rank_two (A := A) hA hrank)

section

theorem curvatureOperatorReactionEndomorphism3_apply_of_eigenvector
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) {v : V} {ν : ℝ} (hv : A v = ν • v) :
    curvatureOperatorReactionEndomorphism3 A v =
      (2 * ν ^ 2 - LinearMap.trace ℝ V A * ν +
        ((LinearMap.trace ℝ V A) ^ 2 - LinearMap.trace ℝ V (A.comp A)) / 2) • v := by
  unfold curvatureOperatorReactionEndomorphism3
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply, hv, map_smul, smul_smul]
  module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem trace_pair_eq_eigenvalues
    {n : ℕ} (hdim : Module.finrank ℝ V = n) (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric) :
    LinearMap.trace ℝ V A = ∑ i, hA.eigenvalues hdim i ∧
      LinearMap.trace ℝ V (A.comp A) = ∑ i, (hA.eigenvalues hdim i) ^ 2 := by
  let b := (hA.eigenvectorBasis hdim).toBasis
  have hd : LinearMap.toMatrix b b A = Matrix.diagonal (hA.eigenvalues hdim) :=
    hA.toMatrix_eigenvectorBasis hdim
  constructor
  · exact hA.trace_eq_sum_eigenvalues hdim
  · rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b, hd,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [pow_two]

theorem curvatureOperatorReactionEndomorphism3_apply_of_eigenvalues_last
    (hdim : Module.finrank ℝ V = 3) (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric)
    {v : V} (hv : A v = hA.eigenvalues hdim 2 • v) :
    curvatureOperatorReactionEndomorphism3 A v =
      ((hA.eigenvalues hdim 2) ^ 2 +
        hA.eigenvalues hdim 0 * hA.eigenvalues hdim 1) • v := by
  have ht := trace_pair_eq_eigenvalues hdim A hA
  simp only [Fin.sum_univ_three] at ht
  rw [curvatureOperatorReactionEndomorphism3_apply_of_eigenvector A hv, ht.1, ht.2]
  congr 1
  ring

end

end DifferentialGeometry.Geometry.Curvature.DimensionThree
