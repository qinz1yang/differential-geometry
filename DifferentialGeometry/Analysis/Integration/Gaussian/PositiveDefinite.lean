module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

noncomputable section

open Matrix Real
open scoped MatrixOrder RealInnerProductSpace

namespace MeasureTheory

private abbrev quadraticMatrixCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A

private def quadraticSqrtEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosDef) :
    EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
  let S := CFC.sqrt A
  let hS : S.PosDef := hA.isStrictlyPositive.sqrt.posDef
  let L := quadraticMatrixCLM S
  have hunit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hinj : Function.Injective L := by
    intro x y hxy
    apply WithLp.ofLp_injective
    apply Matrix.mulVec_injective_of_isUnit hunit
    simpa only [L, quadraticMatrixCLM, Matrix.ofLp_toEuclideanCLM] using
      congrArg WithLp.ofLp hxy
  ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr
      (L.toLinearMap.surjective_of_injective hinj))

private theorem quadraticSqrtEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosDef) (x : EuclideanSpace ℝ n) :
    quadraticSqrtEquiv A hA x = quadraticMatrixCLM (CFC.sqrt A) x := by
  rfl

private theorem quadraticSqrt_comp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosDef) (x : EuclideanSpace ℝ n) :
    quadraticSqrtEquiv A hA (quadraticSqrtEquiv A hA x) =
      quadraticMatrixCLM A x := by
  simp only [quadraticSqrtEquiv_apply]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

private theorem quadraticSqrt_selfAdj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosDef) :
    IsSelfAdjoint
      (quadraticSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := by
  have heq :
      (quadraticSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
        quadraticMatrixCLM (CFC.sqrt A) := by
    apply ContinuousLinearMap.ext
    intro x
    exact quadraticSqrtEquiv_apply A hA x
  rw [heq]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  rw [show
    (quadraticMatrixCLM (CFC.sqrt A) :
      EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        Matrix.toEuclideanLin (CFC.sqrt A) from
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (CFC.sqrt A)]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (CFC.sqrt_nonneg A).isSelfAdjoint.isHermitian

private theorem quadraticSqrt_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosDef) (x : EuclideanSpace ℝ n) :
    ‖quadraticSqrtEquiv A hA x‖ ^ 2 =
      inner ℝ x (quadraticMatrixCLM A x) := by
  calc
    ‖quadraticSqrtEquiv A hA x‖ ^ 2 =
        inner ℝ (quadraticSqrtEquiv A hA x) (quadraticSqrtEquiv A hA x) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (quadraticSqrtEquiv A hA (quadraticSqrtEquiv A hA x)) :=
      (quadraticSqrt_selfAdj A hA).isSymmetric x (quadraticSqrtEquiv A hA x)
    _ = inner ℝ x (quadraticMatrixCLM A x) := by
      rw [quadraticSqrt_comp]

private theorem quadraticSqrt_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosDef) :
    LinearMap.det
        ((quadraticSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ]
          EuclideanSpace ℝ n) :
          EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
      Real.sqrt A.det := by
  let b := (EuclideanSpace.basisFun n ℝ).toBasis
  have hlin :
      ((quadraticSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ]
        EuclideanSpace ℝ n) :
        EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        Matrix.toLin b b (CFC.sqrt A) := by
    apply LinearMap.ext
    intro x
    change quadraticSqrtEquiv A hA x = Matrix.toLin b b (CFC.sqrt A) x
    rw [quadraticSqrtEquiv_apply]
    rfl
  calc
    LinearMap.det
        ((quadraticSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ]
          EuclideanSpace ℝ n) :
          EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
        (LinearMap.toMatrix b b
          ((quadraticSqrtEquiv A hA : EuclideanSpace ℝ n →L[ℝ]
            EuclideanSpace ℝ n) : EuclideanSpace ℝ n →ₗ[ℝ]
              EuclideanSpace ℝ n)).det :=
      (LinearMap.det_toMatrix b _).symm
    _ = (CFC.sqrt A).det := by rw [hlin, LinearMap.toMatrix_toLin]
    _ = Real.sqrt A.det := by simpa using hA.posSemidef.det_sqrt

theorem integral_exp_neg_quadratic {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    (∫ x : EuclideanSpace ℝ n,
      Real.exp (-inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x))) =
      (Real.sqrt A.det)⁻¹ * (Real.pi : ℝ) ^ ((Fintype.card n : ℝ) / 2) := by
  let L := quadraticSqrtEquiv A hA
  let f : EuclideanSpace ℝ n → ℝ := fun y => Real.exp (-‖y‖ ^ 2)
  have hdet : LinearMap.det (L : EuclideanSpace ℝ n →ₗ[ℝ]
      EuclideanSpace ℝ n) = Real.sqrt A.det := quadraticSqrt_det A hA
  have hdet_pos : 0 < LinearMap.det (L : EuclideanSpace ℝ n →ₗ[ℝ]
      EuclideanSpace ℝ n) := hdet ▸ Real.sqrt_pos.2 hA.det_pos
  have hmap : Measure.map
      (L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)
      (volume : Measure (EuclideanSpace ℝ n)) =
        ENNReal.ofReal ((LinearMap.det (L : EuclideanSpace ℝ n →ₗ[ℝ]
          EuclideanSpace ℝ n))⁻¹) • volume := by
    simpa [abs_of_pos hdet_pos] using
      Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (EuclideanSpace ℝ n)) hdet_pos.ne'
  calc
    ∫ x : EuclideanSpace ℝ n,
        Real.exp (-inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x)) =
        ∫ x : EuclideanSpace ℝ n, f (L x) := by
          congr 1
          funext x
          simp only [f, L, quadraticSqrt_norm_sq]
    _ = ∫ y : EuclideanSpace ℝ n, f y ∂Measure.map
          (L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)
          volume := by
            rw [integral_map]
            · rfl
            · exact (L : EuclideanSpace ℝ n →L[ℝ]
                EuclideanSpace ℝ n).continuous.aemeasurable
            · exact Real.continuous_exp.comp
                (continuous_neg.comp (continuous_norm.pow 2)) |>.aestronglyMeasurable
    _ = (LinearMap.det (L : EuclideanSpace ℝ n →ₗ[ℝ]
          EuclideanSpace ℝ n))⁻¹ * ∫ y : EuclideanSpace ℝ n, f y := by
            rw [hmap, integral_smul_measure]
            simp [ENNReal.toReal_ofReal, hdet_pos.le, smul_eq_mul]
    _ = (Real.sqrt A.det)⁻¹ *
        (Real.pi : ℝ) ^ ((Fintype.card n : ℝ) / 2) := by
          rw [hdet]
          simp only [f]
          have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm
            (V := EuclideanSpace ℝ n) (b := 1) zero_lt_one
          simpa only [neg_one_mul, div_one, finrank_euclideanSpace] using
            congrArg (fun z => (Real.sqrt A.det)⁻¹ * z) hg

end MeasureTheory
