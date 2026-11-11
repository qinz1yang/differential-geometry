module

public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Derivation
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

end DifferentialGeometry.Analysis

end
