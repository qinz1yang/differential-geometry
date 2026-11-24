module

public import DifferentialGeometry.Analysis.Calculus.CInfConvergence
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus.TimeJet

open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff

variable {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem polynomial_eval_contDiffOn {W : Set E} {v : E → σ → ℝ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun y => v y i) W) (P : MvPolynomial σ ℝ) :
    ContDiffOn ℝ ∞ (fun y => MvPolynomial.eval (v y) P) W := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (contDiffOn_const (c := c))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP =>
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul (hv i)

theorem mapCInfConvergence_polynomial_eval {W : Set E} (hW : IsOpen W)
    {v : ℕ → E → σ → ℝ} {v₀ : E → σ → ℝ}
    (h : ∀ i, MapCInfConvergenceOnCompacts W (fun n y => v n y i) (fun y => v₀ y i))
    (hv : ∀ n i, ContDiffOn ℝ ∞ (fun y => v n y i) W)
    (hv₀ : ∀ i, ContDiffOn ℝ ∞ (fun y => v₀ y i) W) (P : MvPolynomial σ ℝ) :
    MapCInfConvergenceOnCompacts W (fun n y => MvPolynomial.eval (v n y) P)
      (fun y => MvPolynomial.eval (v₀ y) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using (mapCInfConvergence_const (fun _ : E => c) (U := W))
  | add P Q hP hQ =>
    have hh := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW
      (fun z => z.1 + z.2)
      (contDiff_fst.add contDiff_snd) hP hQ
      (fun n => polynomial_eval_contDiffOn (hv n) P)
      (polynomial_eval_contDiffOn hv₀ P)
      (fun n => polynomial_eval_contDiffOn (hv n) Q)
      (polynomial_eval_contDiffOn hv₀ Q)
    simpa only [map_add] using hh
  | mul_X P i hP =>
    have hh := DifferentialGeometry.Analysis.Calculus.mapCInfConvergence_scalar_binopOn hW
      (fun z => z.1 * z.2)
      (contDiff_fst.mul contDiff_snd) hP (h i)
      (fun n => polynomial_eval_contDiffOn (hv n) P)
      (polynomial_eval_contDiffOn hv₀ P) (fun n => hv n i) (hv₀ i)
    simpa only [map_mul, MvPolynomial.eval_X] using hh

end DifferentialGeometry.Analysis.Calculus.TimeJet
end

section PolynomialEvolution

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped _root_.Topology ContDiff Manifold

variable {σ : Type*}

theorem polynomial_hasDerivWithinAt
    (evolve : σ → MvPolynomial σ ℝ) (v : ℝ → σ → ℝ) {J : Set ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivWithinAt (fun s => v s i)
      (MvPolynomial.eval (v t) (evolve i)) J t) (P : MvPolynomial σ ℝ) :
    HasDerivWithinAt (fun s => MvPolynomial.eval (v s) P)
      (MvPolynomial.eval (v t) (MvPolynomial.mkDerivation ℝ evolve P)) J t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.derivation_C, map_zero] using
      (hasDerivWithinAt_const t J c)
  | add P Q hP hQ =>
    simpa only [map_add] using hP.fun_add hQ
  | mul_X P i hP =>
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X, Derivation.leibniz,
      MvPolynomial.mkDerivation_X, smul_eq_mul, map_add, map_mul,
      add_comm, mul_comm]
      using hP.fun_mul (hv i)

theorem iteratedDerivWithin_polynomial_eval
    (evolve : σ → MvPolynomial σ ℝ) (v : ℝ → σ → ℝ) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J)
    (hv : ∀ t ∈ J, ∀ i, HasDerivWithinAt (fun s => v s i)
      (MvPolynomial.eval (v t) (evolve i)) J t)
    (P : MvPolynomial σ ℝ) (q : ℕ) :
    ∀ t ∈ J, iteratedDerivWithin q (fun s => MvPolynomial.eval (v s) P) J t =
      MvPolynomial.eval (v t) ((MvPolynomial.mkDerivation ℝ evolve)^[q] P) := by
  induction q with
  | zero => intro t _ht; rfl
  | succ q ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, Function.iterate_succ_apply']
    have hd := polynomial_hasDerivWithinAt evolve v (hv t ht)
      ((MvPolynomial.mkDerivation ℝ evolve)^[q] P)
    have hd' := hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => ih s hs)
      (ih t ht)
    exact hd'.derivWithin (hJ t ht)

theorem polynomial_eval_contMDiffAt_of_variables
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {v : M → σ → ℝ} {x : M}
    (hv : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => v y i) x)
    (P : MvPolynomial σ ℝ) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => MvPolynomial.eval (v y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (contMDiffAt_const (c := c))
  | add P Q hP hQ =>
    apply (hP.add hQ).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y => by
      simp only [map_add, Pi.add_apply]
  | mul_X P i hP =>
    apply (hP.mul (hv i)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y => by
      simp only [map_mul, MvPolynomial.eval_X, Pi.mul_apply]

end DifferentialGeometry.Analysis

end PolynomialEvolution
