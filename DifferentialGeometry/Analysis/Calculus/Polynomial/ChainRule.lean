module

public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

open Bundle Filter Manifold
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mvfderiv_mvPolynomial_eval {σ : Type*} (v : M → σ → ℝ) (P : MvPolynomial σ ℝ)
    {x : M} {w : TangentSpace I x} (hv : ∀ i, MDiffAt (fun y => v y i) x) :
    mvfderiv I (fun y => MvPolynomial.eval (v y) P) x w =
      MvPolynomial.eval (v x)
        (MvPolynomial.mkDerivation ℝ
          (fun i => MvPolynomial.C (mvfderiv I (fun y => v y i) x w)) P) := by
  classical
  let c : σ → MvPolynomial σ ℝ :=
    fun i => MvPolynomial.C (mvfderiv I (fun y => v y i) x w)
  have key : ∀ P : MvPolynomial σ ℝ,
      MDiffAt (fun y => MvPolynomial.eval (v y) P) x ∧
        mvfderiv I (fun y => MvPolynomial.eval (v y) P) x w =
          MvPolynomial.eval (v x) (MvPolynomial.mkDerivation ℝ c P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have hfun : (fun y : M => MvPolynomial.eval (v y) (MvPolynomial.C a)) =
          (fun _ : M => a) := by funext y; exact MvPolynomial.eval_C a
      constructor
      · rw [hfun]
        exact mdifferentiableAt_const (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ) (c := a)
      · rw [hfun, mvfderiv_const, MvPolynomial.derivation_C]
        simp only [zero_apply, map_zero]
    | add P Q hP hQ =>
      have hfun : (fun y : M => MvPolynomial.eval (v y) (P + Q)) =
          (fun y : M => MvPolynomial.eval (v y) P) +
            (fun y : M => MvPolynomial.eval (v y) Q) := by
        funext y; exact MvPolynomial.eval_add
      constructor
      · rw [hfun]; exact hP.1.add hQ.1
      · rw [hfun, mvfderiv_add hP.1 hQ.1, add_apply, hP.2, hQ.2, map_add, MvPolynomial.eval_add]
    | mul_X P i hP =>
      have hfun : (fun y : M => MvPolynomial.eval (v y) (P * MvPolynomial.X i)) =
          (fun y : M => MvPolynomial.eval (v y) P) * (fun y : M => v y i) := by
        funext y; rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]; rfl
      constructor
      · rw [hfun]; exact hP.1.mul (hv i)
      · rw [hfun, mvfderiv_mul hP.1 (hv i), add_apply, smul_apply, smul_apply, hP.2,
          Derivation.leibniz, MvPolynomial.mkDerivation_X]
        simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
          Algebra.smul_def, Algebra.algebraMap_self_apply]
        have hci : MvPolynomial.eval (v x) (c i) = (mvfderiv I (fun y => v y i) x) w :=
          MvPolynomial.eval_C _
        rw [hci]
  exact (key P).2

theorem hasDerivWithinAt_eval_rename_pderiv {σ τ : Type*} [Fintype σ]
    (ι : σ → τ) (A : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ)
    {w : ℝ → τ → ℝ} {J : Set ℝ} {t : ℝ}
    (hd : ∀ i, HasDerivWithinAt (fun s => w s (ι i))
      (MvPolynomial.eval (w t) (A i)) J t) :
    HasDerivWithinAt
      (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P))
      (MvPolynomial.eval (w t)
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i P))) J t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (MvPolynomial.C c))) =
        fun _ : ℝ => c := by
      funext s
      simp
    have hder : MvPolynomial.eval (w t)
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i (MvPolynomial.C c))) = 0 := by
      simp
    rw [hfun, hder]
    exact hasDerivWithinAt_const t J c
  | add P Q hP hQ =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (P + Q))) =
        fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P) +
          MvPolynomial.eval (w s) (MvPolynomial.rename ι Q) := by
      funext s
      simp
    rw [hfun]
    have hsum : (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i (P + Q))) =
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i P)) +
          ∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i Q) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [hsum, map_add]
    exact hP.fun_add hQ
  | mul_X P i hP =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (P * MvPolynomial.X i))) =
        fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P) * w s (ι i) := by
      funext s
      simp
    rw [hfun]
    have hthis : ∀ j : σ, MvPolynomial.eval (w t)
          (A j * MvPolynomial.rename ι (MvPolynomial.pderiv j (P * MvPolynomial.X i))) =
        MvPolynomial.eval (w t) (A j) *
            MvPolynomial.eval (w t) (MvPolynomial.rename ι (MvPolynomial.pderiv j P))
            * w t (ι i) +
          (if j = i then MvPolynomial.eval (w t) (A j) *
            MvPolynomial.eval (w t) (MvPolynomial.rename ι P) else 0) := by
      intro j
      by_cases hji : j = i
      · rw [ite_eq_left hji, MvPolynomial.pderiv_mul, hji, MvPolynomial.pderiv_X_self, mul_one]
        simp only [map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.eval_X]
        ring
      · rw [ite_eq_right hji, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm hji),
          mul_zero, add_zero]
        simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.eval_X]
        ring
    have hsum : MvPolynomial.eval (w t)
          (∑ j : σ, A j * MvPolynomial.rename ι (MvPolynomial.pderiv j (P * MvPolynomial.X i))) =
        MvPolynomial.eval (w t) (∑ j : σ, A j * MvPolynomial.rename ι (MvPolynomial.pderiv j P))
            * w t (ι i) +
          MvPolynomial.eval (w t) (A i) * MvPolynomial.eval (w t) (MvPolynomial.rename ι P) := by
      rw [map_sum, Finset.sum_congr rfl (fun j _ => hthis j), Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul, map_sum]
        exact congrArg (· * w t (ι i)) (Finset.sum_congr rfl fun j _ =>
          (MvPolynomial.eval_mul (f := w t) (p := A j)
            (q := MvPolynomial.rename ι (MvPolynomial.pderiv j P))).symm)
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          rw [ite_eq_right hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    simpa only [mul_comm] using hP.fun_mul (hd i)

end DifferentialGeometry.Analysis

end
