module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem repr_apply_eq_mul_repr (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H)
    (alpha : ι → ℝ) (hA : ∀ i, A (b i) = alpha i • b i) (x : H) (i : ι) :
    b.repr (A x) i = alpha i * b.repr x i := by
  classical
  have horth : ∀ i j : ι, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal)
  have hAx : HasSum (fun j => (b.repr x j * alpha j) • b j) (A x) := by
    have h := (b.hasSum_repr x).mapL A
    refine h.congr_fun (fun j => ?_)
    change (b.repr x j * alpha j) • b j = A (b.repr x j • b j)
    rw [map_smul, hA j, smul_smul]
  have hc := hAx.mapL (innerSL ℝ (b i))
  rw [b.repr_apply_apply]
  change (innerSL ℝ (b i)) (A x) = alpha i * b.repr x i
  rw [← hc.tsum_eq]
  rw [tsum_eq_single i]
  · change inner ℝ (b i) ((b.repr x i * alpha i) • b i) = alpha i * b.repr x i
    rw [inner_smul_right, horth i i, ite_eq_left rfl, mul_one]
    ring
  · intro j hj
    change inner ℝ (b i) ((b.repr x j * alpha j) • b j) = 0
    rw [inner_smul_right, horth i j]
    split_ifs with h
    · exact (hj h.symm).elim
    · ring

theorem repr_pow_eq_mul_repr (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H)
    (alpha : ι → ℝ) (hA : ∀ i, A (b i) = alpha i • b i)
    (n : ℕ) (x : H) (i : ι) :
    b.repr ((A ^ n) x) i = alpha i ^ n * b.repr x i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change b.repr (A ((A ^ n) x)) i = alpha i ^ (n + 1) * b.repr x i
      rw [b.repr_apply_eq_mul_repr A alpha hA, ih, pow_succ]
      ring

theorem repr_aeval_eq_mul_repr (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H)
    (alpha : ι → ℝ) (hA : ∀ i, A (b i) = alpha i • b i)
    (p : Polynomial ℝ) (x : H) (i : ι) :
    b.repr (Polynomial.aeval A p x) i = p.eval (alpha i) * b.repr x i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.aeval_add, Polynomial.eval_add, add_apply, map_add]
      change b.repr (Polynomial.aeval A p x) i + b.repr (Polynomial.aeval A q x) i =
        (Polynomial.eval (alpha i) p + Polynomial.eval (alpha i) q) * b.repr x i
      rw [hp, hq, add_mul]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply]
      rw [map_smul]
      change a * b.repr ((A ^ n) x) i = a * alpha i ^ n * b.repr x i
      rw [b.repr_pow_eq_mul_repr A alpha hA n x i]
      ring

end HilbertBasis
