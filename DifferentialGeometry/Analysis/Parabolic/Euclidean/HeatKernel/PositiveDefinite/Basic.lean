module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.Topology.MetricSpace.HolderNorm
public import DifferentialGeometry.Analysis.Integration.Gaussian.PositiveDefinite
public import DifferentialGeometry.Analysis.Matrix.PositiveDefinite

@[expose] public section

noncomputable section

open Matrix Real
open scoped MatrixOrder RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

section PositiveDefinite

variable {n : Type*} [Fintype n] [DecidableEq n]
def spdSqrtEquiv (A : Matrix n n ℝ) (hA : A.PosDef) :
    EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
  let S := CFC.sqrt A
  let hS : S.PosDef := hA.isStrictlyPositive.sqrt.posDef
  let L := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) S
  have hunit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hinj : Function.Injective L := by
    intro x y hxy
    apply WithLp.ofLp_injective
    apply Matrix.mulVec_injective_of_isUnit hunit
    simpa only [L, Matrix.ofLp_toEuclideanCLM] using
      congrArg WithLp.ofLp hxy
  ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr
      (L.toLinearMap.surjective_of_injective hinj))

@[simp]
theorem spdSqrtEquiv_apply (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : EuclideanSpace ℝ n) :
    spdSqrtEquiv A hA x =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) x := by
  rfl

private theorem spdSqrtEquiv_eq_matrixCLM (A : Matrix n n ℝ) (hA : A.PosDef) :
    (spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) := by
  apply ContinuousLinearMap.ext
  intro x
  exact spdSqrtEquiv_apply A hA x

theorem spdSqrt_comp (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : EuclideanSpace ℝ n) :
    spdSqrtEquiv A hA (spdSqrtEquiv A hA x) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x := by
  simp only [spdSqrtEquiv_apply]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

theorem spdSqrt_selfAdj (A : Matrix n n ℝ) (hA : A.PosDef) :
    IsSelfAdjoint
      (spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := by
  have heq :
      (spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) := by
    apply ContinuousLinearMap.ext
    intro x
    exact spdSqrtEquiv_apply A hA x
  rw [heq]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  rw [show
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) :
      EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        Matrix.toEuclideanLin (CFC.sqrt A) from
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (CFC.sqrt A)]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (CFC.sqrt_nonneg A).isSelfAdjoint.isHermitian
theorem spdSqrt_norm_sq (A : Matrix n n ℝ) (hA : A.PosDef)
    (x : EuclideanSpace ℝ n) :
    ‖spdSqrtEquiv A hA x‖ ^ 2 =
      inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) := by
  calc
    ‖spdSqrtEquiv A hA x‖ ^ 2 =
        inner ℝ (spdSqrtEquiv A hA x) (spdSqrtEquiv A hA x) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (spdSqrtEquiv A hA (spdSqrtEquiv A hA x)) :=
      (spdSqrt_selfAdj A hA).isSymmetric x (spdSqrtEquiv A hA x)
    _ = inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) := by
      rw [spdSqrt_comp]

theorem spdSqrt_det (A : Matrix n n ℝ) (hA : A.PosDef) :
    LinearMap.det
        ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
          EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
      Real.sqrt A.det := by
  let b := (EuclideanSpace.basisFun n ℝ).toBasis
  have hlin :
      ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
        EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        Matrix.toLin b b (CFC.sqrt A) := by
    apply LinearMap.ext
    intro x
    change spdSqrtEquiv A hA x = Matrix.toLin b b (CFC.sqrt A) x
    rw [spdSqrtEquiv_apply]
    rfl
  calc
    LinearMap.det
        ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
          EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        (LinearMap.toMatrix b b
          ((spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ]
            EuclideanSpace ℝ n) : EuclideanSpace ℝ n →ₗ[ℝ]
              EuclideanSpace ℝ n)).det :=
      (LinearMap.det_toMatrix b _).symm
    _ = (CFC.sqrt A).det := by rw [hlin, LinearMap.toMatrix_toLin]
    _ = Real.sqrt A.det := by simpa using hA.posSemidef.det_sqrt

theorem gaussianIntegral_posDef (A : Matrix n n ℝ) (hA : A.PosDef) :
    ∫ x : EuclideanSpace ℝ n,
        Real.exp (-inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x)) =
      (Real.sqrt A.det)⁻¹ *
        (Real.pi : ℝ) ^ (Fintype.card n / 2 : ℝ) := by
  simpa using
    MeasureTheory.integral_exp_neg_quadratic (A := A) hA

theorem spdSqrt_apply_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMax : ℝ} (hMax : 0 ≤ ellMax)
    (hupper : ∀ x : EuclideanSpace ℝ n,
      inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) ≤ ellMax * ‖x‖ ^ 2)
    (x : EuclideanSpace ℝ n) :
    ‖spdSqrtEquiv A hA x‖ ≤ √ellMax * ‖x‖ := by
  have hnorm := DifferentialGeometry.Analysis.norm_posDefSqrt_le_of_quadratic_le
    (A := A) hA hMax hupper
  calc
    ‖spdSqrtEquiv A hA x‖ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) x‖ := by
      rw [spdSqrtEquiv_apply]
    _ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ √ellMax * ‖x‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

theorem spdSqrt_norm_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMax : ℝ} (hMax : 0 ≤ ellMax)
    (hupper : ∀ x : EuclideanSpace ℝ n,
      inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) ≤ ellMax * ‖x‖ ^ 2) :
    ‖(spdSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ ≤
      √ellMax := by
  simpa only [spdSqrtEquiv_eq_matrixCLM A hA] using
    DifferentialGeometry.Analysis.norm_posDefSqrt_le_of_quadratic_le
      (A := A) hA hMax hupper

theorem spdSqrt_inv_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMin : ℝ} (hMin : 0 < ellMin)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      ellMin * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x)) :
    ‖((spdSqrtEquiv A hA).symm :
      EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)‖ ≤ (√ellMin)⁻¹ := by
  have hinv :
      ((spdSqrtEquiv A hA).symm :
        EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)).inverse := by
    calc
      ((spdSqrtEquiv A hA).symm :
          EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
          (spdSqrtEquiv A hA :
            EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n).inverse :=
        (ContinuousLinearMap.inverse_equiv (spdSqrtEquiv A hA)).symm
      _ = (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)).inverse := by
        rw [spdSqrtEquiv_eq_matrixCLM A hA]
  simpa only [hinv] using
    DifferentialGeometry.Analysis.norm_posDefSqrt_inv_le_of_quadratic_lower
      (A := A) hA hMin hlower
theorem spdSqrt_symm_le (A : Matrix n n ℝ) (hA : A.PosDef)
    {ellMin : ℝ} (hMin : 0 < ellMin)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      ellMin * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x))
    (y : EuclideanSpace ℝ n) :
    ‖(spdSqrtEquiv A hA).symm y‖ ≤ (√ellMin)⁻¹ * ‖y‖ := by
  exact (ContinuousLinearMap.le_opNorm
    ((spdSqrtEquiv A hA).symm :
      EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) y).trans
    (mul_le_mul_of_nonneg_right
      (spdSqrt_inv_le A hA hMin hlower) (norm_nonneg y))


end PositiveDefinite

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry
