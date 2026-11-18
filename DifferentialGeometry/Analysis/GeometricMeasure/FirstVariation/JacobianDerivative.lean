/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
open scoped Polynomial
open Matrix

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold


private theorem coeff_one_prod_congr {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f g : ι → R[X])
    (h0 : ∀ i ∈ s, (f i).coeff 0 = (g i).coeff 0)
    (h1 : ∀ i ∈ s, (f i).coeff 1 = (g i).coeff 1) :
    (∏ i ∈ s, f i).coeff 1 = (∏ i ∈ s, g i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Polynomial.mul_coeff_one]
      rw [h0 a (Finset.mem_insert_self a s), h1 a (Finset.mem_insert_self a s)]
      rw [ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))]
      have hp0 : (∏ i ∈ s, f i).coeff 0 = (∏ i ∈ s, g i).coeff 0 := by
        simp only [Polynomial.coeff_zero_prod]
        exact Finset.prod_congr rfl fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      rw [hp0]


private theorem derivative_eval_zero_det_one_add_X_smul_add_sq_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    (Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C +
      (Polynomial.X : ℝ[X]) ^ 2 • B.map Polynomial.C)).derivative.eval 0 =
        Matrix.trace A := by
  let p : ℝ[X] := Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C +
      (Polynomial.X : ℝ[X]) ^ 2 • B.map Polynomial.C)
  change p.derivative.eval 0 = _
  rw [← Polynomial.taylor_coeff_one (r := (0 : ℝ)) (f := p), Polynomial.taylor_zero]
  have hcoeff : p.coeff 1 =
      (Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)).coeff 1 := by
    simp only [p, Matrix.det_apply]
    change (Polynomial.lcoeff ℝ 1) (∑ σ, Equiv.Perm.sign σ • ∏ i,
      (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C +
        (Polynomial.X : ℝ[X]) ^ 2 • B.map Polynomial.C) (σ i) i) =
      (Polynomial.lcoeff ℝ 1) (∑ σ, Equiv.Perm.sign σ • ∏ i,
      (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C) (σ i) i)
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    change (Equiv.Perm.sign σ : ℤ) •
        (∏ i, (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C +
          (Polynomial.X : ℝ[X]) ^ 2 • B.map Polynomial.C) (σ i) i).coeff 1 =
      (Equiv.Perm.sign σ : ℤ) •
        (∏ i, (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C) (σ i) i).coeff 1
    congr 1
    apply coeff_one_prod_congr Finset.univ
    · intro i hi
      simp
    · intro i hi
      simp
  rw [hcoeff, Matrix.coeff_det_one_add_X_smul_one]

namespace Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]


theorem hasDerivAt_tangentialJacobian_id_add_smul
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : E → E) (x : E) (S : Grassmannian n E) (hX : DifferentiableAt ℝ X x) :
    HasDerivAt
      (fun t : ℝ ↦ tangentialJacobian (fun y ↦ y + t • X y) (x, S))
      (tangentialDivergence X x S) 0 := by
  let b : OrthonormalBasis (Fin n) ℝ S.toSubmodule :=
    (stdOrthonormalBasis ℝ S.toSubmodule).reindex (finCongr S.finrank_eq)
  let D : S.toSubmodule →ₗ[ℝ] E :=
    (fderiv ℝ X x).toLinearMap.domRestrict S.toSubmodule
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    inner ℝ (D (b i)) (b j : E) +
      inner ℝ (b i : E) (D (b j))
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    inner ℝ (D (b i)) (D (b j))
  let p : ℝ[X] := Matrix.det
    (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C +
      (Polynomial.X : ℝ[X]) ^ 2 • B.map Polynomial.C)
  have hflow (t : ℝ) : tangentialDerivative (fun y ↦ y + t • X y) x S =
      S.toSubmodule.subtype + t • D := by
    apply LinearMap.ext
    intro v
    change (fderiv ℝ (id + t • X) x) (v : E) = _
    have hf := (hasFDerivAt_id x).add (hX.hasFDerivAt.const_smul t)
    rw [hf.fderiv]
    rfl
  have hsquare (t : ℝ) :
      tangentialJacobian (fun y ↦ y + t • X y) (x, S) ^ 2 = p.eval t := by
    change (tangentialDerivative (fun y ↦ y + t • X y) x S).normDet ^ 2 = _
    calc
      _ = (Matrix.gram ℝ
          (tangentialDerivative (fun y ↦ y + t • X y) x S <| b ·)).det := by
        simpa using LinearMap.normDet_sq_eq_det_gram
          (tangentialDerivative (fun y ↦ y + t • X y) x S) b
      _ = p.eval t := by
        change _ = (Polynomial.evalRingHom t) (Matrix.det
          (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C +
            (Polynomial.X : ℝ[X]) ^ 2 • B.map Polynomial.C))
        rw [RingHom.map_det]
        congr 1
        ext i j
        rw [hflow]
        have hb : inner ℝ (b i : E) (b j : E) =
            if i = j then 1 else 0 := b.inner_eq_ite i j
        change inner ℝ ((b i : E) + t • D (b i))
            ((b j : E) + t • D (b j)) =
          Polynomial.eval t ((1 : Matrix (Fin n) (Fin n) ℝ[X]) i j +
            Polynomial.X * Polynomial.C (A i j) +
            Polynomial.X ^ 2 * Polynomial.C (B i j))
        simp [Matrix.one_apply, A, B, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, hb, apply_ite]
        ring
  have hpderiv : HasDerivAt (fun t : ℝ ↦ p.eval t) (Matrix.trace A) 0 := by
    convert p.hasDerivAt 0 using 1
    simpa [p] using (derivative_eval_zero_det_one_add_X_smul_add_sq_smul A B).symm
  have hp0 : p.eval 0 = 1 := by
    rw [← hsquare 0]
    simp
  have hsqrt : (fun t : ℝ ↦
      tangentialJacobian (fun y ↦ y + t • X y) (x, S)) =
      fun t ↦ Real.sqrt (p.eval t) := by
    funext t
    rw [← hsquare t, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (tangentialJacobian_nonneg _ _)]
  rw [hsqrt]
  convert hpderiv.sqrt (by simp [hp0]) using 1
  rw [hp0]
  simp only [Real.sqrt_one, mul_one]
  have htrace : Matrix.trace A = 2 * tangentialDivergence X x S := by
    rw [tangentialDivergence_eq_sum_inner X x S b]
    change (∑ i, (inner ℝ ((fderiv ℝ X x) (b i : E))
        (b i : E) + inner ℝ (b i : E)
          ((fderiv ℝ X x) (b i : E)))) =
      2 * ∑ i, inner ℝ (b i : E)
        ((fderiv ℝ X x) (b i : E))
    simp_rw [real_inner_comm ((fderiv ℝ X x) (b _ : E))]
    rw [two_mul, Finset.sum_add_distrib]
  rw [htrace]
  ring

end

end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
