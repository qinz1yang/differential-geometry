module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Matrix.ThreeByThreeReaction
public import DifferentialGeometry.Geometry.Curvature.QuadraticContraction
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorRepresentation
public import DifferentialGeometry.Geometry.Curvature.QuadraticTensor
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorConjugation
public import DifferentialGeometry.Geometry.Metric.BundlePullback

@[expose] public section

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

theorem curvatureOperatorReaction3_diagonal (l1 l2 l3 : Real) :
    curvatureOperatorReaction3 (Matrix.diagonal ![l1, l2, l3]) =
      Matrix.diagonal
        ![l1 ^ 2 + l2 * l3, l2 ^ 2 + l1 * l3, l3 ^ 2 + l1 * l2] := by
  unfold curvatureOperatorReaction3
  rw [Matrix.adjugate_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.mul_apply,
      prod_erase_eq_ite] <;> ring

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
end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace Matrix

def secondElementarySymmetric {n : Type*} [Fintype n]
    (A : Matrix n n Real) : Real :=
  (A.trace ^ 2 - (A * A).trace) / 2

theorem adjugate_fin_three_eq_sq_sub_trace_smul_add_secondElementarySymmetric
    (A : Matrix (Fin 3) (Fin 3) Real) :
    A.adjugate = A * A - A.trace • A + A.secondElementarySymmetric • 1 := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondElementarySymmetric, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

end Matrix

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

def traceNormalizedCurvatureOperatorMatrix3
    (A : Matrix (Fin 3) (Fin 3) Real) : Matrix (Fin 3) (Fin 3) Real :=
  (2 : Real) • A

theorem traceNormalizedCurvatureOperatorMatrix3_smul_one (k : Real) :
    traceNormalizedCurvatureOperatorMatrix3 (k • (1 : Matrix (Fin 3) (Fin 3) Real)) =
      (2 * k) • 1 := by
  ext i j
  simp [traceNormalizedCurvatureOperatorMatrix3]
  ring

theorem traceNormalizedCurvatureOperatorMatrix3_trace
    (A : Matrix (Fin 3) (Fin 3) Real) :
    (traceNormalizedCurvatureOperatorMatrix3 A).trace = 2 * A.trace := by
  rw [traceNormalizedCurvatureOperatorMatrix3, Matrix.trace_smul]
  rfl

noncomputable def traceNormalizedCurvatureOperatorMatrixAt
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    Matrix (Fin 3) (Fin 3) Real :=
  traceNormalizedCurvatureOperatorMatrix3
    (curvatureOperatorMatrixAt (I := I) x basis A)

omit [IsManifold I ∞ M] in
@[simp] theorem traceNormalizedCurvatureOperatorMatrixAt_apply
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (i j : Fin 3) :
    traceNormalizedCurvatureOperatorMatrixAt (I := I) x basis A i j =
      2 * tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
        (basis (Analysis.LinearAlgebra.bivectorIndex3 j).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 j).1) := by
  rfl

omit [IsManifold I ∞ M] in
theorem traceNormalizedCurvatureOperatorMatrixAt_trace_eq_twice_sectionalSum
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (traceNormalizedCurvatureOperatorMatrixAt (I := I) x basis A).trace =
      2 * ∑ i : Fin 3,
        tensor04StandardAt (I := I) (M := M)
          (A : Tensor04At (I := I) (M := M) x)
          (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
          (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) := by
  rw [traceNormalizedCurvatureOperatorMatrixAt,
    traceNormalizedCurvatureOperatorMatrix3_trace,
    curvatureOperatorMatrixAt_trace_eq_sectionalSum]

omit [IsManifold I ∞ M] in
theorem traceNormalizedCurvatureOperatorMatrixAt_isHermitian
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (traceNormalizedCurvatureOperatorMatrixAt (I := I) x basis A).IsHermitian :=
  (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).smul (by rfl)

omit [IsManifold I ∞ M] in
theorem traceNormalizedCurvatureOperatorMatrixAt_eigenvalues
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (traceNormalizedCurvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues₀ =
      (2 : Real) • orderedSectionalCurvaturesAt (I := I) x basis A := by
  exact DifferentialGeometry.Analysis.Convex.eigenvalues₀_smul_of_nonneg
    (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A) (by norm_num)
    (traceNormalizedCurvatureOperatorMatrixAt_isHermitian (I := I) x basis A)

theorem traceNormalizedCurvatureOperatorMatrixAt_least_eigenvalue
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (traceNormalizedCurvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues₀ 2 =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
  rw [traceNormalizedCurvatureOperatorMatrixAt_eigenvalues,
    leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) g x basis horth]
  rfl

section MetricNormalization

variable [FiniteDimensional Real E] [CompleteSpace E]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [T2Space M]

noncomputable def traceNormalizedMetricCurvatureOperatorMatrixAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) :
    Matrix (Fin 3) (Fin 3) Real :=
  traceNormalizedCurvatureOperatorMatrixAt (I := I) x basis
    (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x)

theorem traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) :
    (traceNormalizedMetricCurvatureOperatorMatrixAt (I := I) (M := M) g x basis).trace =
      metricScalarAt (I := I) (M := M) g x := by
  rw [traceNormalizedMetricCurvatureOperatorMatrixAt,
    traceNormalizedCurvatureOperatorMatrixAt_trace_eq_twice_sectionalSum]
  rw [metricScalarAt_def]
  have hinv : MetricInverseInBasis (I := I) g x basis delta3 :=
    orthonormal_invBasis3 (I := I) g basis horth
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis delta3 hinv]
  let K := metricCurvatureSections (I := I) (M := M) g
  have hLower : Rm04LowersRm13At (I := I) g x
      (metricRm13 (I := I) (M := M) g x)
      (metricRm04 (I := I) (M := M) g x) :=
    rm04LowersRm13At_of_realizes
      (I := I) g (metricCov (I := I) (M := M) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.rm13Realizes K.rm04Realizes x
  have hTrace : RicciRealizesRm04FirstTraceAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricRm04At (I := I) (M := M) g x) delta3 basis := by
    exact ricciFirstTraceAt_of_rm13 (I := I) g basis delta3 hinv
      (metricRicciAt (I := I) (M := M) g x)
      (metricRm13At (I := I) (M := M) g x)
      (metricRm04At (I := I) (M := M) g x)
      (metricRicciAt_eq_trace (I := I) (M := M) g x) hLower
  simp only [delta3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [Fin.sum_univ_three]
  rw [hTrace 0 0, hTrace 1 1, hTrace 2 2]
  simp only [metricAlgebraicCurvatureTensorAt_coe, tensor04StandardAt_apply,
    Fin.sum_univ_three, delta3, Analysis.LinearAlgebra.bivectorIndex3, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, one_mul, zero_mul]
  have hsymm := metricRm04At_mem_algebraicCurvatureTensorSubmodule
    (I := I) (M := M) g x
  have hpair := tensor04StandardAt_pair_swap_of_mem_algebraicCurvatureTensorSubmodule
    hsymm
  have hcurv := mem_algebraicCurvatureTensorSubmodule.mp hsymm
  have h00 : metricRm04At (I := I) (M := M) g x
      (vec4 (basis 0) (basis 0) (basis 0) (basis 0)) = 0 := by
    have h := hcurv.anti_first (basis 0) (basis 0) (basis 0) (basis 0)
    change metricRm04At (I := I) (M := M) g x
      (vec4 (basis 0) (basis 0) (basis 0) (basis 0)) =
        -metricRm04At (I := I) (M := M) g x
          (vec4 (basis 0) (basis 0) (basis 0) (basis 0)) at h
    linarith
  have h11 : metricRm04At (I := I) (M := M) g x
      (vec4 (basis 1) (basis 1) (basis 1) (basis 1)) = 0 := by
    have h := hcurv.anti_first (basis 1) (basis 1) (basis 1) (basis 1)
    change metricRm04At (I := I) (M := M) g x
      (vec4 (basis 1) (basis 1) (basis 1) (basis 1)) =
        -metricRm04At (I := I) (M := M) g x
          (vec4 (basis 1) (basis 1) (basis 1) (basis 1)) at h
    linarith
  have h22 : metricRm04At (I := I) (M := M) g x
      (vec4 (basis 2) (basis 2) (basis 2) (basis 2)) = 0 := by
    have h := hcurv.anti_first (basis 2) (basis 2) (basis 2) (basis 2)
    change metricRm04At (I := I) (M := M) g x
      (vec4 (basis 2) (basis 2) (basis 2) (basis 2)) =
        -metricRm04At (I := I) (M := M) g x
          (vec4 (basis 2) (basis 2) (basis 2) (basis 2)) at h
    linarith
  have h10 : metricRm04At (I := I) (M := M) g x
      (vec4 (basis 1) (basis 0) (basis 0) (basis 1)) =
        metricRm04At (I := I) (M := M) g x
          (vec4 (basis 0) (basis 1) (basis 1) (basis 0)) := by
    simpa [tensor04StandardAt] using hpair (basis 1) (basis 0) (basis 0) (basis 1)
  have h20 : metricRm04At (I := I) (M := M) g x
      (vec4 (basis 2) (basis 0) (basis 0) (basis 2)) =
        metricRm04At (I := I) (M := M) g x
          (vec4 (basis 0) (basis 2) (basis 2) (basis 0)) := by
    simpa [tensor04StandardAt] using hpair (basis 2) (basis 0) (basis 0) (basis 2)
  have h21 : metricRm04At (I := I) (M := M) g x
      (vec4 (basis 2) (basis 1) (basis 1) (basis 2)) =
        metricRm04At (I := I) (M := M) g x
          (vec4 (basis 1) (basis 2) (basis 2) (basis 1)) := by
    simpa [tensor04StandardAt] using hpair (basis 2) (basis 1) (basis 1) (basis 2)
  rw [h00, h11, h22, h10, h20, h21]
  ring

end MetricNormalization

theorem curvatureOperatorReaction3_traceNormalizedCurvatureOperatorMatrix3
    (A : Matrix (Fin 3) (Fin 3) Real) :
    curvatureOperatorReaction3 (traceNormalizedCurvatureOperatorMatrix3 A) =
      (2 : Real) • hamiltonIveyMatrixReaction A := by
  calc
    curvatureOperatorReaction3 (traceNormalizedCurvatureOperatorMatrix3 A) =
        (4 : Real) • curvatureOperatorReaction3 A := by
      unfold curvatureOperatorReaction3 traceNormalizedCurvatureOperatorMatrix3
      rw [Matrix.adjugate_smul, Matrix.smul_mul, Matrix.mul_smul]
      norm_num [smul_add, smul_smul]
    _ = (2 : Real) • hamiltonIveyMatrixReaction A := by
      have hham : hamiltonIveyMatrixReaction A =
          (2 : Real) • curvatureOperatorReaction3 A := by
        unfold hamiltonIveyMatrixReaction curvatureOperatorReaction3
        norm_num [two_smul]
      rw [hham]
      norm_num [smul_smul]

end DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra
open scoped BigOperators

theorem curvatureOperatorReaction3_apply_eq_negative_b_comp
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hR : AlgebraicCurvatureSymmetries3 R) (i j : Fin 3) :
    curvatureOperatorReaction3
        (fun p q => 2 * R (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
          (Analysis.LinearAlgebra.bivectorIndex3 q).2 (Analysis.LinearAlgebra.bivectorIndex3 q).1) i j =
      let a := (Analysis.LinearAlgebra.bivectorIndex3 i).1
      let b := (Analysis.LinearAlgebra.bivectorIndex3 i).2
      let c := (Analysis.LinearAlgebra.bivectorIndex3 j).2
      let d := (Analysis.LinearAlgebra.bivectorIndex3 j).1
      4 * ((-bComp delta3 R a b c d) - (-bComp delta3 R a b d c) +
        (-bComp delta3 R a c b d) - (-bComp delta3 R a d b c)) := by
  let Ric := fun p q => -standardRicci3 R p q
  have hRic : ∀ p q, Ric p q = Ric q p := by
    intro p q
    dsimp [Ric, standardRicci3]
    rw [hR.block_symm 0 q 0 p, hR.block_symm 1 q 1 p, hR.block_symm 2 q 2 p]
  have hrep : R = rm Ric := by
    funext a b c d
    rw [standardRiemannFromRicci3D_of_algebraic_curvature_symmetries hR]
    dsimp [standardRiemannFromRicciRhs3, rm, Ric, kd, delta3, sc, standardScalar3]
    ring
  have hB (a b c d : Fin 3) : bComp delta3 R a b c d = Bt Ric a b c d := by
    rw [hrep]
    simp [bComp, delta3, Bt]
  have hnorm := congrFun (congrFun
    (curvatureOperatorReaction3_traceNormalizedCurvatureOperatorMatrix3
      (curvatureOperatorMatrixOfRicci Ric)) i) j
  rw [← curvatureOperatorReactionMatrix_eq_hamiltonIveyMatrixReaction Ric hRic] at hnorm
  change curvatureOperatorReaction3
      (fun p q => 2 * rm Ric (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
        (Analysis.LinearAlgebra.bivectorIndex3 q).2 (Analysis.LinearAlgebra.bivectorIndex3 q).1) i j =
    2 * (-2 * Bsharp Ric (Analysis.LinearAlgebra.bivectorIndex3 i).1 (Analysis.LinearAlgebra.bivectorIndex3 i).2
      (Analysis.LinearAlgebra.bivectorIndex3 j).2 (Analysis.LinearAlgebra.bivectorIndex3 j).1) at hnorm
  rw [← hrep] at hnorm
  rw [hnorm]
  dsimp only
  rw [hB, hB, hB, hB]
  unfold Bsharp
  ring

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem orthonormal_bivector_family (b : OrthonormalBasis (Fin 3) ℝ E) :
    Orthonormal ℝ (fun i : Fin 3 => exteriorPower.ιMulti ℝ 2
      ![b (Analysis.LinearAlgebra.bivectorIndex3 i).1, b (Analysis.LinearAlgebra.bivectorIndex3 i).2]) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [Analysis.LinearAlgebra.bivectorIndex3, b.inner_eq_ite]

def curvatureBivectorBasis (b : OrthonormalBasis (Fin 3) ℝ E) :
    OrthonormalBasis (Fin 3) ℝ (⋀[ℝ]^2 E) :=
  OrthonormalBasis.mk (orthonormal_bivector_family b)
    ((orthonormal_bivector_family b).linearIndependent.span_eq_top_of_card_eq_finrank (by
      rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis b.toBasis]
      norm_num)).ge

@[simp] theorem curvatureBivectorBasis_apply (b : OrthonormalBasis (Fin 3) ℝ E) (i : Fin 3) :
    curvatureBivectorBasis b i = exteriorPower.ιMulti ℝ 2
      ![b (Analysis.LinearAlgebra.bivectorIndex3 i).1, b (Analysis.LinearAlgebra.bivectorIndex3 i).2] := by
  exact congrFun (OrthonormalBasis.coe_mk _ _) i

def bivectorOrderEmbedding (i : Fin 3) : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![(Analysis.LinearAlgebra.bivectorIndex3 i).1, (Analysis.LinearAlgebra.bivectorIndex3 i).2]
    (by
      intro a c h
      fin_cases a <;> fin_cases c <;> norm_num at h
      fin_cases i <;> decide)

def curvatureBivectorIndexEquiv : Fin 3 ≃ Set.powersetCard (Fin 3) 2 :=
  Equiv.ofBijective (fun i => Set.powersetCard.ofFinEmbEquiv (bivectorOrderEmbedding i)) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, ?_⟩
    · intro i j h
      have he := Set.powersetCard.ofFinEmbEquiv.injective h
      have h0 := congrArg (fun f : Fin 2 ↪o Fin 3 => f 0) he
      have h1 := congrArg (fun f : Fin 2 ↪o Fin 3 => f 1) he
      change (Analysis.LinearAlgebra.bivectorIndex3 i).1 = (Analysis.LinearAlgebra.bivectorIndex3 j).1 at h0
      change (Analysis.LinearAlgebra.bivectorIndex3 i).2 = (Analysis.LinearAlgebra.bivectorIndex3 j).2 at h1
      fin_cases i <;> fin_cases j <;> simp_all [Analysis.LinearAlgebra.bivectorIndex3]
    · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Set.powersetCard.card]
      norm_num)

theorem curvatureBivectorBasis_eq_exteriorPower_reindex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) :
    curvatureBivectorBasis b = (b.exteriorPower 2).reindex curvatureBivectorIndexEquiv.symm := by
  apply DFunLike.ext
  intro i
  rw [OrthonormalBasis.reindex_apply, curvatureBivectorBasis_apply]
  change _ = (b.exteriorPower 2).toBasis _
  rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, curvatureBivectorIndexEquiv,
    Equiv.ofBijective_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  congr 1
  ext q
  fin_cases q <;> rfl

theorem traceNormalizedCurvatureEndomorphism_toMatrix
    (b : OrthonormalBasis (Fin 3) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun x y z w => T ![x, y, z, w])) :
    LinearMap.toMatrix (curvatureBivectorBasis b).toBasis (curvatureBivectorBasis b).toBasis
      (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap =
      fun i j => 2 * T ![b (Analysis.LinearAlgebra.bivectorIndex3 i).1, b (Analysis.LinearAlgebra.bivectorIndex3 i).2,
        b (Analysis.LinearAlgebra.bivectorIndex3 j).2, b (Analysis.LinearAlgebra.bivectorIndex3 j).1] := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
    real_inner_comm, curvatureBivectorBasis_apply, curvatureBivectorBasis_apply]
  change ⟪exteriorPower.traceNormalizedCurvatureEndomorphism T hT
    (exteriorPower.ιMulti ℝ 2 ![b (Analysis.LinearAlgebra.bivectorIndex3 j).1, b (Analysis.LinearAlgebra.bivectorIndex3 j).2]),
    exteriorPower.ιMulti ℝ 2 ![b (Analysis.LinearAlgebra.bivectorIndex3 i).1, b (Analysis.LinearAlgebra.bivectorIndex3 i).2]⟫ = _
  rw [exteriorPower.inner_traceNormalizedCurvatureEndomorphism_ιMulti]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hT.pair_swap (b (Analysis.LinearAlgebra.bivectorIndex3 j).1) (b (Analysis.LinearAlgebra.bivectorIndex3 j).2)
    (b (Analysis.LinearAlgebra.bivectorIndex3 i).2) (b (Analysis.LinearAlgebra.bivectorIndex3 i).1)]
  have ha := hT.anti_first (b (Analysis.LinearAlgebra.bivectorIndex3 i).2) (b (Analysis.LinearAlgebra.bivectorIndex3 i).1)
    (b (Analysis.LinearAlgebra.bivectorIndex3 j).1) (b (Analysis.LinearAlgebra.bivectorIndex3 j).2)
  have hb := hT.anti_last (b (Analysis.LinearAlgebra.bivectorIndex3 i).1) (b (Analysis.LinearAlgebra.bivectorIndex3 i).2)
    (b (Analysis.LinearAlgebra.bivectorIndex3 j).1) (b (Analysis.LinearAlgebra.bivectorIndex3 j).2)
  linarith

theorem curvatureOperatorReactionEndomorphism3_traceNormalizedCurvatureEndomorphism_toMatrix
    (b : OrthonormalBasis (Fin 3) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun x y z w => T ![x, y, z, w])) :
    LinearMap.toMatrix (curvatureBivectorBasis b).toBasis (curvatureBivectorBasis b).toBasis
      (curvatureOperatorReactionEndomorphism3
        (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap) =
      curvatureOperatorReaction3 (fun i j =>
        2 * T ![b (Analysis.LinearAlgebra.bivectorIndex3 i).1, b (Analysis.LinearAlgebra.bivectorIndex3 i).2,
          b (Analysis.LinearAlgebra.bivectorIndex3 j).2, b (Analysis.LinearAlgebra.bivectorIndex3 j).1]) := by
  rw [curvatureOperatorReactionEndomorphism3_toMatrix, traceNormalizedCurvatureEndomorphism_toMatrix]

theorem curvatureOperatorReactionEndomorphism3_traceNormalizedCurvatureEndomorphism_apply_eq_negative_b_comp
    (b : OrthonormalBasis (Fin 3) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun x y z w => T ![x, y, z, w])) (i j : Fin 3) :
    LinearMap.toMatrix (curvatureBivectorBasis b).toBasis (curvatureBivectorBasis b).toBasis
        (curvatureOperatorReactionEndomorphism3
          (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap) i j =
      let R := fun a c d e : Fin 3 => T ![b a, b c, b d, b e]
      let a := (Analysis.LinearAlgebra.bivectorIndex3 i).1
      let c := (Analysis.LinearAlgebra.bivectorIndex3 i).2
      let d := (Analysis.LinearAlgebra.bivectorIndex3 j).2
      let e := (Analysis.LinearAlgebra.bivectorIndex3 j).1
      4 * ((-DifferentialGeometry.Geometry.Curvature.bComp delta3 R a c d e) -
        (-DifferentialGeometry.Geometry.Curvature.bComp delta3 R a c e d) +
        (-DifferentialGeometry.Geometry.Curvature.bComp delta3 R a d c e) -
        (-DifferentialGeometry.Geometry.Curvature.bComp delta3 R a e c d)) := by
  let R := fun a c d e : Fin 3 => T ![b a, b c, b d, b e]
  have hR : AlgebraicCurvatureSymmetries3 R := by
    refine ⟨?_, ?_, ?_⟩
    · intro a c d e
      exact hT.anti_first (b c) (b a) (b d) (b e)
    · intro a c d e
      exact hT.anti_last (b a) (b c) (b e) (b d)
    · intro a c d e
      exact hT.pair_swap (b d) (b e) (b a) (b c)
  rw [curvatureOperatorReactionEndomorphism3_traceNormalizedCurvatureEndomorphism_toMatrix]
  exact curvatureOperatorReaction3_apply_eq_negative_b_comp R hR i j

omit [FiniteDimensional ℝ E] in
private theorem wedge_swap (x y : E) :
    exteriorPower.ιMulti ℝ 2 ![y, x] = -exteriorPower.ιMulti ℝ 2 ![x, y] := by
  have h : (![x, y] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![y, x] := by
    ext i
    fin_cases i <;> simp
  simpa only [h] using (exteriorPower.ιMulti ℝ 2).map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)

private theorem inner_reaction_curvatureBivectorBasis
    (b : OrthonormalBasis (Fin 3) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun x y z w => T ![x, y, z, w])) (i j : Fin 3) :
    ⟪curvatureOperatorReactionEndomorphism3
        (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap
        (curvatureBivectorBasis b i), curvatureBivectorBasis b j⟫ =
      let R := fun a c d e : Fin 3 => T ![b a, b c, b d, b e]
      let a := (Analysis.LinearAlgebra.bivectorIndex3 i).1
      let c := (Analysis.LinearAlgebra.bivectorIndex3 i).2
      let d := (Analysis.LinearAlgebra.bivectorIndex3 j).1
      let e := (Analysis.LinearAlgebra.bivectorIndex3 j).2
      4 * (DifferentialGeometry.Geometry.Curvature.bComp delta3 R a c d e -
        DifferentialGeometry.Geometry.Curvature.bComp delta3 R a c e d +
        DifferentialGeometry.Geometry.Curvature.bComp delta3 R a d c e -
        DifferentialGeometry.Geometry.Curvature.bComp delta3 R a e c d) := by
  have h := curvatureOperatorReactionEndomorphism3_traceNormalizedCurvatureEndomorphism_apply_eq_negative_b_comp
    b T hT i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis] at h
  have hs := curvatureOperatorReactionEndomorphism3_isSymmetric _
    (exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric T hT)
  rw [← hs] at h
  dsimp only at h ⊢
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem alternating_pairs_ext
    (F G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hF1 : ∀ a c d e, F a c d e = -F c a d e)
    (hF2 : ∀ a c d e, F a c d e = -F a c e d)
    (hG1 : ∀ a c d e, G a c d e = -G c a d e)
    (hG2 : ∀ a c d e, G a c d e = -G a c e d)
    (h : ∀ i j, F (Analysis.LinearAlgebra.bivectorIndex3 i).1 (Analysis.LinearAlgebra.bivectorIndex3 i).2
      (Analysis.LinearAlgebra.bivectorIndex3 j).1 (Analysis.LinearAlgebra.bivectorIndex3 j).2 =
        G (Analysis.LinearAlgebra.bivectorIndex3 i).1 (Analysis.LinearAlgebra.bivectorIndex3 i).2
          (Analysis.LinearAlgebra.bivectorIndex3 j).1 (Analysis.LinearAlgebra.bivectorIndex3 j).2) (a c d e : Fin 3) :
    F a c d e = G a c d e := by
  have hp (a c : Fin 3) (hac : a < c) : ∃ i, Analysis.LinearAlgebra.bivectorIndex3 i = (a, c) := by
    fin_cases a <;> fin_cases c <;> norm_num at hac
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hord (a c d e : Fin 3) (hac : a < c) (hde : d < e) : F a c d e = G a c d e := by
    obtain ⟨i, hi⟩ := hp a c hac
    obtain ⟨j, hj⟩ := hp d e hde
    simpa only [hi, hj] using h i j
  have hfirst (a c d e : Fin 3) (hac : a < c) : F a c d e = G a c d e := by
    rcases lt_trichotomy d e with hd | hd | hd
    · exact hord a c d e hac hd
    · subst e
      have hf := hF2 a c d d
      have hg := hG2 a c d d
      linarith
    · rw [hF2, hG2, hord a c e d hac hd]
  rcases lt_trichotomy a c with ha | ha | ha
  · exact hfirst a c d e ha
  · subst c
    have hf := hF1 a a d e
    have hg := hG1 a a d e
    linarith
  · rw [hF1, hG1, hfirst c a d e ha]

theorem endomorphismTensor_curvatureOperatorReactionEndomorphism3_basis
    (b : OrthonormalBasis (Fin 3) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun x y z w => T ![x, y, z, w])) (a c d e : Fin 3) :
    exteriorPower.endomorphismTensor 2
        (curvatureOperatorReactionEndomorphism3
          (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap).toContinuousLinearMap
        ![b a, b c, b d, b e] =
      let R := fun a c d e : Fin 3 => T ![b a, b c, b d, b e]
      4 * (DifferentialGeometry.Geometry.Curvature.bComp delta3 R a c d e -
        DifferentialGeometry.Geometry.Curvature.bComp delta3 R a c e d +
        DifferentialGeometry.Geometry.Curvature.bComp delta3 R a d c e -
        DifferentialGeometry.Geometry.Curvature.bComp delta3 R a e c d) := by
  let R := fun a c d e : Fin 3 => T ![b a, b c, b d, b e]
  have hR : DifferentialGeometry.Geometry.Curvature.Rm04Symm R :=
    ⟨fun a c d e => hT.anti_first _ _ _ _, fun a c d e => hT.anti_last _ _ _ _,
      fun a c d e => hT.pair_swap _ _ _ _, fun a c d e => hT.bianchi _ _ _ _⟩
  let B := DifferentialGeometry.Geometry.Curvature.bComp delta3 R
  have hswap (a c d e : Fin 3) : B a c d e = B c a e d :=
    DifferentialGeometry.Geometry.Curvature.bComp_swap delta3 hR a c d e
  have hpair (a c d e : Fin 3) : B a c d e = B d e a c := by
    simp [B, DifferentialGeometry.Geometry.Curvature.bComp, delta3, mul_comm]
  let Q := fun a c d e => 4 * (B a c d e - B a c e d + B a d c e - B a e c d)
  have hQ1 (a c d e : Fin 3) : Q a c d e = -Q c a d e := by
    dsimp only [Q]
    rw [hswap c a d e, hswap c a e d]
    rw [hpair c d a e, hpair c e a d]
    ring
  have hQ2 (a c d e : Fin 3) : Q a c d e = -Q a c e d := by
    dsimp only [Q]
    ring
  let L := curvatureOperatorReactionEndomorphism3
    (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap
  let F := fun a c d e => ⟪L (exteriorPower.ιMulti ℝ 2 ![b a, b c]),
    exteriorPower.ιMulti ℝ 2 ![b d, b e]⟫
  have hF1 (a c d e : Fin 3) : F a c d e = -F c a d e := by
    dsimp only [F]
    rw [wedge_swap (b c) (b a), map_neg, inner_neg_left]
  have hF2 (a c d e : Fin 3) : F a c d e = -F a c e d := by
    dsimp only [F]
    rw [wedge_swap (b e) (b d), inner_neg_right]
  have hi (i j : Fin 3) : F (Analysis.LinearAlgebra.bivectorIndex3 i).1 (Analysis.LinearAlgebra.bivectorIndex3 i).2
      (Analysis.LinearAlgebra.bivectorIndex3 j).1 (Analysis.LinearAlgebra.bivectorIndex3 j).2 =
        Q (Analysis.LinearAlgebra.bivectorIndex3 i).1 (Analysis.LinearAlgebra.bivectorIndex3 i).2
          (Analysis.LinearAlgebra.bivectorIndex3 j).1 (Analysis.LinearAlgebra.bivectorIndex3 j).2 := by
    simpa only [curvatureBivectorBasis_apply] using inner_reaction_curvatureBivectorBasis b T hT i j
  have hvec : (![b a, b c, b d, b e] : Fin 4 → E) = Fin.append ![b a, b c] ![b d, b e] := by
    ext q
    fin_cases q <;> rfl
  rw [hvec, exteriorPower.endomorphismTensor_apply_append]
  exact alternating_pairs_ext F Q hF1 hF2 hQ1 hQ2 hi a c d e

theorem endomorphismTensor_curvatureOperatorReactionEndomorphism3_eq_curvatureQuadraticReaction
    (b : OrthonormalBasis (Fin 3) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e])) :
    exteriorPower.endomorphismTensor 2
      (curvatureOperatorReactionEndomorphism3
        (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap).toContinuousLinearMap =
      (-2 : ℝ) • curvatureQuadraticReaction b T := by
  apply (TensorField.Multilinear.Bundle.continuousMultilinearMapBasis b.toBasis 4).repr.injective
  ext m
  rw [TensorField.Multilinear.Bundle.continuousMultilinearMap_basis_repr,
    TensorField.Multilinear.Bundle.continuousMultilinearMap_basis_repr]
  have hvec : (fun q : Fin 4 => b (m q)) = ![b (m 0), b (m 1), b (m 2), b (m 3)] := by
    ext q
    fin_cases q <;> rfl
  simp only [OrthonormalBasis.coe_toBasis, hvec, smul_apply, smul_eq_mul]
  rw [endomorphismTensor_curvatureOperatorReactionEndomorphism3_basis,
    curvatureQuadraticReaction_apply]
  have hB (a c d e : Fin 3) : curvatureQuadraticContraction b T ![b a, b c, b d, b e] =
      -DifferentialGeometry.Geometry.Curvature.bComp delta3 (fun a c d e => T ![b a, b c, b d, b e]) a c d e := by
    simp [curvatureQuadraticContraction_apply, DifferentialGeometry.Geometry.Curvature.bComp, delta3]
  dsimp only
  rw [hB, hB, hB, hB]
  ring

theorem traceNormalizedCurvatureEndomorphism_curvatureQuadraticReaction
    (b : OrthonormalBasis (Fin 3) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e])) :
    exteriorPower.traceNormalizedCurvatureEndomorphism (curvatureQuadraticReaction b T)
        (curvatureQuadraticReaction_isAlgCurvForm b T hT) =
      (curvatureOperatorReactionEndomorphism3
        (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap).toContinuousLinearMap := by
  apply exteriorPower.endomorphismTensor_injective 2
  rw [exteriorPower.endomorphismTensor_traceNormalizedCurvatureEndomorphism,
    endomorphismTensor_curvatureOperatorReactionEndomorphism3_eq_curvatureQuadraticReaction]

theorem traceNormalizedCurvatureEndomorphism_curvatureQuadraticReactionTensor
    (hdim : Module.finrank ℝ E = 3)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e])) :
    exteriorPower.traceNormalizedCurvatureEndomorphism (curvatureQuadraticReactionTensor T)
        (curvatureQuadraticReactionTensor_isAlgCurvForm T hT) =
      (curvatureOperatorReactionEndomorphism3
        (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap).toContinuousLinearMap := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  have h := traceNormalizedCurvatureEndomorphism_curvatureQuadraticReaction b T hT
  simpa only [← curvatureQuadraticReactionTensor_eq_of_orthonormalBasis b T] using h

theorem traceNormalizedCurvatureSelfAdjoint_curvatureQuadraticReactionTensor
    (hdim : Module.finrank ℝ E = 3)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e])) :
    exteriorPower.traceNormalizedCurvatureSelfAdjoint (curvatureQuadraticReactionTensor T)
        (curvatureQuadraticReactionTensor_isAlgCurvForm T hT) =
      curvatureOperatorReactionSelfAdjoint3 (exteriorPower.traceNormalizedCurvatureSelfAdjoint T hT) := by
  apply Subtype.ext
  exact traceNormalizedCurvatureEndomorphism_curvatureQuadraticReactionTensor hdim T hT

theorem eq_curvatureOperatorReactionSelfAdjoint3_iff
    (hdim : Module.finrank ℝ E = 3)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e]))
    (B : selfAdjoint ((⋀[ℝ]^2 E) →L[ℝ] ⋀[ℝ]^2 E)) :
    B = curvatureOperatorReactionSelfAdjoint3
        (exteriorPower.traceNormalizedCurvatureSelfAdjoint T hT) ↔
      ∀ a b c d : E,
        ⟪(B : (⋀[ℝ]^2 E) →L[ℝ] ⋀[ℝ]^2 E) (exteriorPower.ιMulti ℝ 2 ![a, b]),
          exteriorPower.ιMulti ℝ 2 ![c, d]⟫ =
        2 * curvatureQuadraticReactionTensor T ![a, b, d, c] := by
  rw [← traceNormalizedCurvatureSelfAdjoint_curvatureQuadraticReactionTensor hdim T hT]
  exact Subtype.ext_iff.trans (exteriorPower.eq_traceNormalizedCurvatureEndomorphism_iff _
    (curvatureQuadraticReactionTensor T) (curvatureQuadraticReactionTensor_isAlgCurvForm T hT))

theorem curvatureOperatorReactionSelfAdjoint3_inner_wedge
    (hdim : Module.finrank ℝ E = 3)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e])) (a b c d : E) :
    ⟪(curvatureOperatorReactionSelfAdjoint3 (exteriorPower.traceNormalizedCurvatureSelfAdjoint T hT) :
        (⋀[ℝ]^2 E) →L[ℝ] ⋀[ℝ]^2 E) (exteriorPower.ιMulti ℝ 2 ![a, b]),
      exteriorPower.ιMulti ℝ 2 ![c, d]⟫ =
        2 * curvatureQuadraticReactionTensor T ![a, b, d, c] :=
  (eq_curvatureOperatorReactionSelfAdjoint3_iff hdim T hT _).mp rfl a b c d

theorem eq_curvatureOperatorReactionSelfAdjoint3_iff_of_inner_wedge
    (hdim : Module.finrank ℝ E = 3)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hT : IsAlgCurvForm (fun a c d e => T ![a, c, d, e]))
    (A B : selfAdjoint ((⋀[ℝ]^2 E) →L[ℝ] ⋀[ℝ]^2 E))
    (hA : ∀ a b c d : E,
      ⟪(A : (⋀[ℝ]^2 E) →L[ℝ] ⋀[ℝ]^2 E) (exteriorPower.ιMulti ℝ 2 ![a, b]),
        exteriorPower.ιMulti ℝ 2 ![c, d]⟫ = 2 * T ![a, b, d, c]) :
    B = curvatureOperatorReactionSelfAdjoint3 A ↔
      ∀ a b c d : E,
        ⟪(B : (⋀[ℝ]^2 E) →L[ℝ] ⋀[ℝ]^2 E) (exteriorPower.ιMulti ℝ 2 ![a, b]),
          exteriorPower.ιMulti ℝ 2 ![c, d]⟫ =
        2 * curvatureQuadraticReactionTensor T ![a, b, d, c] := by
  have hAe : A = exteriorPower.traceNormalizedCurvatureSelfAdjoint T hT := by
    apply Subtype.ext
    exact (exteriorPower.eq_traceNormalizedCurvatureEndomorphism_iff _ T hT).mpr hA
  rw [hAe]
  exact eq_curvatureOperatorReactionSelfAdjoint3_iff hdim T hT B

end DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open _root_.Bundle
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped _root_.Manifold ContDiff BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem endomorphismTensor_curvatureOperatorReactionEndomorphism3_pullback
    (g : SmoothRiemannianMetric I M) (x : M)
    (ι : F ≃L[ℝ] TangentSpace I x)
    (hι : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫)
    (hdim : Module.finrank ℝ F = 3)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4)
    (hA : IsAlgCurvForm (fun a c d e : F => A x ![ι a, ι c, ι d, ι e])) :
    exteriorPower.endomorphismTensor 2
      (curvatureOperatorReactionEndomorphism3
        (exteriorPower.traceNormalizedCurvatureEndomorphism
          ((A x).compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
          (by
            convert hA using 1
            ext a c d e
            change A x (fun q => ι (![a, c, d, e] q)) = _
            congr 1
            ext q
            fin_cases q <;> rfl)).toLinearMap
        ).toContinuousLinearMap =
      (4 : ℝ) • (curvatureQuadraticCombination g A x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap) := by
  rw [← traceNormalizedCurvatureEndomorphism_curvatureQuadraticReactionTensor hdim,
    exteriorPower.endomorphismTensor_traceNormalizedCurvatureEndomorphism,
    curvatureQuadraticReactionTensor_compContinuousLinearMap g x ι hι A, smul_smul]
  norm_num

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end

noncomputable section
namespace DifferentialGeometry.Geometry.Curvature.DimensionThree
open _root_.Bundle
open scoped _root_.Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]

theorem traceNormalizedCurvatureEndomorphism_metric_pullback_eigenvalues_last
    (g : SmoothRiemannianMetric I M) (h : RiemannianMetric V)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ∀ x v w, g.inner x (ι x v) (ι x w) = h.inner x v w) (x : M)
    (hdim : Module.finrank ℝ (V x) = 3)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := (A : Tensor04At (I := I) (M := M) x)
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      have heq : tensor04StandardAt (A : Tensor04At (I := I) (M := M) x) =
          fun a b c d => T ![a, b, c, d] := by
        funext a b c d
        unfold tensor04StandardAt
        congr 1
        ext k
        fin_cases k <;> rfl
      rw [← heq]
      exact mem_algebraicCurvatureTensorSubmodule.mp A.property
    letI : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
    letI : RiemannianBundle V := ⟨h⟩
    letI sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
    let Rbar := exteriorPower.traceNormalizedCurvatureEndomorphism
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    let hRbar : Rbar.toLinearMap.IsSymmetric := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    let hdbar : Module.finrank ℝ (⋀[ℝ]^2 (V x)) = 3 := by
      rw [exteriorPower.finrank_eq, hdim]
      norm_num
    hRbar.eigenvalues hdbar 2 =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
  intro T hT Rbar hRbar hdbar
  let _ : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
  let _ : RiemannianBundle V := ⟨h⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y => Bundle.instInnerProductSpaceReal y
  let e := g.toRiemannianMetric.toLinearIsometryEquiv h id ι hι x
  let F₂ := exteriorPower.mapLinearIsometryEquiv 2 e
  let Rg := exteriorPower.traceNormalizedCurvatureEndomorphism T hT
  have heq : Rbar = F₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Rg.comp F₂.toContinuousLinearEquiv.toContinuousLinearMap) :=
    exteriorPower.traceNormalizedCurvatureEndomorphism_pullback_eq_conjugate e T hT
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [← (ι x).toLinearEquiv.finrank_eq]
    exact hdim
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdimT)
  let B := curvatureBivectorBasis b
  have horth : OrthonormalBasisAt g x b.toBasis := by
    intro i j
    exact b.inner_eq_ite i j
  have hRg := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric T hT
  have hdg : Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) = 3 := by
    rw [exteriorPower.finrank_eq, hdimT]
    norm_num
  have heigen : hRbar.eigenvalues hdbar = hRg.eigenvalues hdg := by
    apply (hRbar.eigenvalues_eq_eigenvalues_iff hdbar hRg hdg).mpr
    change Rbar.toLinearMap.charpoly = Rg.toLinearMap.charpoly
    rw [heq]
    change (F₂.symm.toLinearEquiv.conj Rg.toLinearMap).charpoly = _
    exact LinearEquiv.charpoly_conj _ _
  rw [heigen]
  let Rmat := traceNormalizedCurvatureOperatorMatrixAt (I := I) x b.toBasis A
  have hA : Rmat.IsHermitian := traceNormalizedCurvatureOperatorMatrixAt_isHermitian
    (I := I) x b.toBasis A
  have heigenA : hRg.eigenvalues hdg = hA.eigenvalues₀ := by
    apply (hRg.eigenvalues_eq_eigenvalues_iff hdg
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace).mpr
    rw [← Rg.toLinearMap.charpoly_toMatrix B.toBasis, traceNormalizedCurvatureEndomorphism_toMatrix]
    have hmat : (fun i j => 2 * T ![b (Analysis.LinearAlgebra.bivectorIndex3 i).1, b (Analysis.LinearAlgebra.bivectorIndex3 i).2,
        b (Analysis.LinearAlgebra.bivectorIndex3 j).2, b (Analysis.LinearAlgebra.bivectorIndex3 j).1]) = Rmat := by
      ext i j
      change 2 * T _ = 2 * T _
      congr 2
      ext k
      fin_cases k <;> rfl
    rw [hmat]
    exact (Matrix.charpoly_toLin Rmat (PiLp.basisFun 2 ℝ (Fin 3))).symm
  rw [heigenA]
  exact traceNormalizedCurvatureOperatorMatrixAt_least_eigenvalue g x b.toBasis horth _
end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
