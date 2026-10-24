import DifferentialGeometry.Analysis.Elliptic.Euclidean.ScalarOperator.Basic
import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests
import Mathlib.Analysis.CStarAlgebra.Matrix
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.TraceHessian

section

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace

namespace DifferentialGeometry.Analysis
open Parabolic.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem second_fderiv_nonpos_of_localMax
    {u : V → ℝ} {x : V} (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x) (v : V) :
    fderiv ℝ (fderiv ℝ u) x v v ≤ 0 := by
  have hh := secondDirectional_nonneg_of_localMin hu.neg hm.neg v
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun q => fderiv ℝ u q v) x v = fderiv ℝ (fderiv ℝ u) x v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hfn : (fun q => fderiv ℝ (fun y => -u y) q v) =
      fun q => -(fderiv ℝ u q v) := by
    funext q
    rw [fderiv_fun_neg]
    rfl
  rw [hfn, fderiv_fun_neg] at hh
  change 0 ≤ -(fderiv ℝ (fun q => fderiv ℝ u q v) x v) at hh
  rw [he] at hh
  linarith

private theorem trace_toEuclideanCLM_comp_riesz
    (A : Matrix (Fin d) (Fin d) ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    LinearMap.trace ℝ V
      (((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A).toLinearMap.comp
        ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearMap.comp B).toLinearMap) =
      matrixLap A B := by
  let H : V →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearMap.comp B
  change LinearMap.trace ℝ V
    (((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A).toLinearMap.comp H.toLinearMap) =
    matrixLap A B
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  change (∑ i, ⟪b i, ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A)
      (H (b i))⟫_ℝ) = ∑ i, ∑ j, A i j • B (b i) (b j)
  simp only [Matrix.inner_toEuclideanCLM, b, EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
  have hHint (v w : V) : ⟪H v, w⟫_ℝ = B v w := by
    change ⟪(InnerProductSpace.toDual ℝ V).symm (B v), w⟫_ℝ = B v w
    exact InnerProductSpace.toDual_symm_apply
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have hcollapse : (∑ x, (Pi.single i (1 : ℝ) : Fin d → ℝ) x *
      ∑ x_1, A x x_1 * (H (EuclideanSpace.single i 1)).ofLp x_1) =
      ∑ x, A i x * (H (EuclideanSpace.single i 1)).ofLp x := by
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, one_mul]
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hcollapse]
  apply Finset.sum_congr rfl
  intro x _
  have hcoord : (H (EuclideanSpace.single i 1)).ofLp x =
      B (EuclideanSpace.single i 1) (EuclideanSpace.single x 1) := by
    rw [← EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_apply]
    exact hHint _ _
  rw [hcoord]
  simp only [smul_eq_mul]

theorem matrixLap_fderiv_nonpos_of_localMax
    {u : V → ℝ} {x : V} (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) :
    matrixLap A (fderiv ℝ (fderiv ℝ u) x) ≤ 0 := by
  let Aclm : V →L[ℝ] V := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A
  have hApos : ∀ v, 0 ≤ ⟪Aclm v, v⟫_ℝ := by
    intro v
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    exact hA.dotProduct_mulVec_nonneg _
  have htrace := trace_hessian_nonpos_of_localMax hu hm (A := Aclm) hApos
  dsimp only at htrace
  rw [trace_toEuclideanCLM_comp_riesz] at htrace
  exact htrace

theorem divergence_nonpos_of_localMax
    {u : V → ℝ} {x : V} (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x)
    (a : V → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x) (hpos : (a x).PosSemidef) :
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x
      (EuclideanSpace.single i 1)) ≤ 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG (j : Fin d) : DifferentiableAt ℝ
      (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    hD.clm_apply (differentiableAt_const _)
  have hH (j : Fin d) :
      fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x =
        (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  have hprod (i j : Fin d) :
      fderiv ℝ (fun y => a y i j * fderiv ℝ u y (EuclideanSpace.single j 1)) x =
        a x i j • (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1) := by
    rw [fderiv_fun_mul (ha i j) (hG j), hH j, hm.fderiv_eq_zero]
    simp only [zero_apply, zero_smul, add_zero]
  refine le_of_eq_of_le ?_ (matrixLap_fderiv_nonpos_of_localMax hu hm (a x) hpos)
  simp only [matrixLap, EuclideanSpace.basisFun_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun y => ∑ j, a y i j *
    fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_sum (fun j _ => (ha i j).fun_mul (hG j))]
  simp only [sum_apply]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [hprod i j]
    rfl)

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem flux_differentiableAt
    {a : V → Matrix (Fin d) (Fin d) ℝ} {u : V → ℝ} {x : V}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x)
    (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x := by
  change DifferentiableAt ℝ (fun y => ∑ j, a y i j *
    fderiv ℝ u y (EuclideanSpace.single j 1)) x
  exact DifferentiableAt.fun_sum (fun j _ => (ha i j).mul
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)))

theorem divergence_matMulE_smoothGradField_add_smul
    {a : V → Matrix (Fin d) (Fin d) ℝ} {u v : V → ℝ} {x : V}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (c : ℝ) :
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
      (DeGiorgi.smoothGradField (fun z => u z + c * v z) y) i) x (EuclideanSpace.single i 1)) =
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
      (DeGiorgi.smoothGradField u y) i) x (EuclideanSpace.single i 1)) +
    c * (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
      (DeGiorgi.smoothGradField v y) i) x (EuclideanSpace.single i 1)) := by
  have hnear : ∀ᶠ y in 𝓝 x, DeGiorgi.smoothGradField (fun z => u z + c * v z) y =
      DeGiorgi.smoothGradField u y + c • DeGiorgi.smoothGradField v y := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with y hyu hyv
    ext j
    change fderiv ℝ (fun z => u z + c * v z) y (EuclideanSpace.single j 1) = _
    have hh := ((hyu.differentiableAt (by norm_num)).hasFDerivAt.add
      ((hyv.differentiableAt (by norm_num)).hasFDerivAt.const_mul c)).fderiv
    change fderiv ℝ (fun z => u z + c * v z) y = _ at hh
    rw [hh]
    rfl
  have hpart (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
        (DeGiorgi.smoothGradField (fun z => u z + c * v z) y) i) x =
      fderiv ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x +
        c • fderiv ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField v y) i) x := by
    have hf : (fun y => DeGiorgi.matMulE (a y)
        (DeGiorgi.smoothGradField (fun z => u z + c * v z) y) i) =ᶠ[𝓝 x]
        (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i +
          c * DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField v y) i) := by
      filter_upwards [hnear] with y hy
      rw [hy]
      simp only [DeGiorgi.matMulE_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hf.fderiv_eq]
    have hh := ((flux_differentiableAt ha hu i).hasFDerivAt.add
      ((flux_differentiableAt ha hv i).hasFDerivAt.const_mul c)).fderiv
    exact hh
  simp_rw [hpart, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem divergence_matMulE_smoothGradField_eq_scalarEllipticOperator
    (A : V → Matrix (Fin d) (Fin d) ℝ) {u : V → ℝ} {x : V}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hu : ContDiffAt ℝ 2 u x) :
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (A y) (DeGiorgi.smoothGradField u y) i) x
      (EuclideanSpace.single i 1)) =
      scalarEllipticOperator A
        (fun y j => ∑ i, fderiv ℝ (fun z => A z i j) y (EuclideanSpace.single i 1)) u x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG (j : Fin d) : DifferentiableAt ℝ
      (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    hD.clm_apply (differentiableAt_const _)
  have hflux (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (A y) (DeGiorgi.smoothGradField u y) i) x
        (EuclideanSpace.single i 1) =
        ∑ j, (fderiv ℝ (fun y => A y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single j 1) +
          A x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    change fderiv ℝ (fun y => ∑ j, A y i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sum (fun j _ => (hA i j).fun_mul (hG j))]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (hA i j) (hG j),
      fderiv_clm_apply hD (differentiableAt_const _)]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    ring
  simp_rw [hflux]
  simp only [scalarEllipticOperator, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j =>
    fderiv ℝ (fun y => A y i j) x (EuclideanSpace.single i 1) *
      fderiv ℝ u x (EuclideanSpace.single j 1))]
  ring

end DifferentialGeometry.Analysis

end

end
