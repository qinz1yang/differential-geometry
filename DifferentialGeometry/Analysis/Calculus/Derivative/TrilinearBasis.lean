module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_of_hasDerivAt_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Finite ι] (F : ℝ → V →L[ℝ] V →L[ℝ] V →L[ℝ] V)
    (Sdot : V →L[ℝ] V →L[ℝ] V →L[ℝ] V) (b : Module.Basis ι ℝ V) {t : ℝ}
    (h : ∀ i j k, HasDerivAt (fun r => (F r (b i) (b j)) (b k))
      ((Sdot (b i) (b j)) (b k)) t)
    (X Y Z : V) : HasDerivAt (fun r => (F r X Y) Z) ((Sdot X Y) Z) t := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hX : (∑ i, b.repr X i • b i) = X := b.sum_repr X
  have hY : (∑ j, b.repr Y j • b j) = Y := b.sum_repr Y
  have hZ : (∑ k, b.repr Z k • b k) = Z := b.sum_repr Z
  let : NormedAddCommGroup (V →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
  let : AddMonoidHomClass (V →L[ℝ] V →L[ℝ] V →L[ℝ] V) V (V →L[ℝ] V →L[ℝ] V) :=
    (SemilinearMapClass.distribMulActionSemiHomClass
      (V →L[ℝ] V →L[ℝ] V →L[ℝ] V)).toAddMonoidHomClass
  have expand : ∀ A : V →L[ℝ] V →L[ℝ] V →L[ℝ] V,
      ((A X) Y) Z =
        ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
          ((A (b i) (b j)) (b k)) := by
    intro A
    have step1 : ((A X) Y) Z = ∑ i, b.repr X i • (((A (b i)) Y) Z) := by
      conv_lhs => rw [← hX]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
    have step2 : ∀ i : ι, ((A (b i)) Y) Z =
        ∑ j, b.repr Y j • (((A (b i)) (b j)) Z) := by
      intro i
      conv_lhs => rw [← hY]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
    have step3 : ∀ i j : ι, ((A (b i)) (b j)) Z =
        ∑ k, b.repr Z k • (((A (b i)) (b j)) (b k)) := by
      intro i j
      conv_lhs => rw [← hZ]
      simp only [map_sum, map_smul]
    rw [step1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step2 i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [step3 i j, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]
  have hexp : ∀ r : ℝ, ((F r X) Y) Z =
      ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
        ((F r (b i) (b j)) (b k)) := fun r => expand (F r)
  have htgt : ((Sdot X) Y) Z =
      ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
        ((Sdot (b i) (b j)) (b k)) := expand Sdot
  rw [htgt]
  have hstep : HasDerivAt
      (fun r => ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
        ((F r (b i) (b j)) (b k)))
      (∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) •
        ((Sdot (b i) (b j)) (b k))) t :=
    HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ =>
        HasDerivAt.fun_sum fun k _ => (h i j k).const_smul _
  simpa only [← hexp] using hstep

end DifferentialGeometry.Analysis
