module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_iteratedDeriv_bound_of_forall_continuousLinearMap {F α : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (n : ℕ) (x : α → ℝ) (f : α → ℝ → F)
    (hf : ∀ a, ContDiffAt ℝ n (f a) (x a))
    (hb : ∀ L : F →L[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a,
      ‖iteratedDeriv n (fun y => L (f a y)) (x a)‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖iteratedDeriv n (f a) (x a)‖ ≤ C := by
  classical
  let b := Module.finBasis ℝ F
  let L (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  choose C hC hbound using fun i => hb (L i)
  refine ⟨∑ i, C i * ‖b i‖, Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (norm_nonneg _), ?_⟩
  intro a
  have hcoord (i : Fin (Module.finrank ℝ F)) :
      ‖b.equivFun (iteratedDeriv n (f a) (x a)) i‖ ≤ C i := by
    have heq : iteratedDeriv n (fun y => L i (f a y)) (x a) =
        L i (iteratedDeriv n (f a) (x a)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
        show (fun y => L i (f a y)) = L i ∘ f a from rfl,
        (L i).iteratedFDeriv_comp_left (hf a) le_rfl]
      rfl
    have h := hbound i a
    rw [heq] at h
    exact h
  conv_lhs => rw [← b.sum_equivFun (iteratedDeriv n (f a) (x a))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)

end DifferentialGeometry.Analysis
