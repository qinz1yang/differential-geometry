module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι]

private lemma sum_swap13 (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ l, f i j l) = ∑ i, ∑ j, ∑ l, f l j i := by
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma sum_swap23 (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ l, f i j l) = ∑ i, ∑ j, ∑ l, f i l j := by
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]

private lemma gramLeft_eq (F M U : Matrix ι ι ℝ) (a b : ι) :
    (∑ i, ∑ j, (∑ l, U l i * F a l) * F b j * M i j) =
      ∑ i, ∑ j, F a i * (U * M) i j * F b j := by
  classical
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap13 (fun i j l => U l i * F a l * F b j * M i j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma gramRight_eq (F M U : Matrix ι ι ℝ) (a b : ι) :
    (∑ i, ∑ j, F a i * (∑ l, U l j * F b l) * M i j) =
      ∑ i, ∑ j, F a i * (M * (U)ᵀ) i j * F b j := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap23 (fun i j l => F a i * (U l j * F b l) * M i j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma gramSum_eq_two_ric (F M U R : Matrix ι ι ℝ) (a b : ι)
    (hcompat : U * M + M * (U)ᵀ = (2 : ℝ) • R) :
    (∑ i, ∑ j, (∑ l, U l i * F a l) * F b j * M i j) +
      (∑ i, ∑ j, F a i * (∑ l, U l j * F b l) * M i j) =
        2 * (∑ i, ∑ j, F a i * F b j * R i j) := by
  classical
  rw [gramLeft_eq F M U a b, gramRight_eq F M U a b]
  have hcompat_entry : ∀ i j : ι,
      (U * M) i j + (M * (U)ᵀ) i j = 2 * R i j := by
    intro i j
    have h := congrFun (congrFun hcompat i) j
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
  rw [← Finset.sum_add_distrib]
  rw [show (∑ i, (∑ j, F a i * (U * M) i j * F b j +
        ∑ j, F a i * (M * (U)ᵀ) i j * F b j)) =
      ∑ i, ∑ j, (F a i * (U * M) i j * F b j +
        F a i * (M * (U)ᵀ) i j * F b j) by
    simp only [Finset.sum_add_distrib]]
  rw [show (∑ i, ∑ j, (F a i * (U * M) i j * F b j +
        F a i * (M * (U)ᵀ) i j * F b j)) =
      ∑ i, ∑ j, F a i * ((U * M) i j + (M * (U)ᵀ) i j) * F b j by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring]
  rw [show (∑ i, ∑ j, F a i * ((U * M) i j + (M * (U)ᵀ) i j) * F b j) =
      ∑ i, ∑ j, F a i * (2 * R i j) * F b j by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcompat_entry i j]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma gramMetric_eq_neg_two_ric (F R : Matrix ι ι ℝ) (a b : ι) :
    (∑ i, ∑ j, F a i * F b j * (-2 * R i j)) =
      -2 * (∑ i, ∑ j, F a i * F b j * R i j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem matrixGram_hasDerivWithinAt_zero
    {M R U F : ℝ → Matrix ι ι ℝ} {J : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M (-2 • R t) J t)
    (hF : HasDerivWithinAt F (F t * U t) J t)
    (hcompat : U t * M t + M t * (U t)ᵀ = (2 : ℝ) • R t) :
    HasDerivWithinAt (fun s => F s * M s * (F s)ᵀ) 0 J t := by
  classical
  change HasDerivWithinAt
    (fun s : ℝ => fun i j : ι => (F s * M s * (F s)ᵀ) i j) 0 J t
  rw [hasDerivWithinAt_pi]
  intro a
  rw [hasDerivWithinAt_pi]
  intro b
  have hMpi : HasDerivWithinAt
      (fun s : ℝ => fun i j : ι => M s i j)
      (fun i j : ι => (-2 • R t) i j) J t := hM
  have hFpi : HasDerivWithinAt
      (fun s : ℝ => fun i j : ι => F s i j)
      (fun i j : ι => (F t * U t) i j) J t := hF
  have hMentry : ∀ i j : ι,
      HasDerivWithinAt (fun s => M s i j) (-2 * R t i j) J t := by
    intro i j
    have h := (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp hMpi) i)) j
    have hsmul : ((-(2 : ℤ)) • R t) i j = -2 * R t i j := by
      simp
    convert h using 1
    exact hsmul.symm
  have hFentry : ∀ i j : ι,
      HasDerivWithinAt (fun s => F s i j) ((F t * U t) i j) J t := by
    intro i j
    exact (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hFpi) i)) j
  let dA : ι → ℝ := fun i => ∑ l, U t l i * F t a l
  let dB : ι → ℝ := fun j => ∑ l, U t l j * F t b l
  let ricSum : ℝ := ∑ i, ∑ j, F t a i * F t b j * R t i j
  let termDeriv : ι → ι → ℝ := fun i j =>
    (dA i * F t b j + F t a i * dB j) * M t i j +
      (F t a i * F t b j) * (-2 * R t i j)
  have hsum : HasDerivWithinAt
      (fun s => ∑ i, ∑ j, F s a i * F s b j * M s i j)
      (∑ i, ∑ j, termDeriv i j) J t := by
    refine HasDerivWithinAt.fun_sum ?_
    intro i _
    refine HasDerivWithinAt.fun_sum ?_
    intro j _
    have hA := hFentry a i
    have hB := hFentry b j
    have hG := hMentry i j
    have hAB := HasDerivWithinAt.mul hA hB
    have hABG := HasDerivWithinAt.mul hAB hG
    convert hABG using 1
    simp only [Pi.mul_apply, termDeriv, dA, dB, Matrix.mul_apply]
    have hsumA : (∑ x, U t x i * F t a x) = ∑ x, F t a x * U t x i :=
      Finset.sum_congr rfl fun x _ => by ring
    have hsumB : (∑ x, U t x j * F t b x) = ∑ x, F t b x * U t x j :=
      Finset.sum_congr rfl fun x _ => by ring
    simp only [hsumA, hsumB]
  have hmetric :
      (∑ i, ∑ j, (F t a i * F t b j) * (-2 * R t i j)) = -2 * ricSum := by
    simpa only [ricSum] using gramMetric_eq_neg_two_ric (F t) (R t) a b
  have hzero : (∑ i, ∑ j, termDeriv i j) = 0 := by
    have hgram := gramSum_eq_two_ric (F t) (M t) (U t) (R t) a b hcompat
    calc
      (∑ i, ∑ j, termDeriv i j) =
          (∑ i, ∑ j, dA i * F t b j * M t i j) +
            (∑ i, ∑ j, F t a i * dB j * M t i j) +
            (∑ i, ∑ j, (F t a i * F t b j) * (-2 * R t i j)) := by
        simp only [termDeriv, add_mul, Finset.sum_add_distrib]
      _ = 2 * ricSum + (-2 * ricSum) := by rw [hgram, hmetric]
      _ = 0 := by ring
  have hfun : (fun s => (F s * M s * (F s)ᵀ) a b) =
      (fun s => ∑ i, ∑ j, F s a i * F s b j * M s i j) := by
    funext s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun]
  rw [hzero] at hsum
  exact hsum

end DifferentialGeometry.Analysis.ODE
