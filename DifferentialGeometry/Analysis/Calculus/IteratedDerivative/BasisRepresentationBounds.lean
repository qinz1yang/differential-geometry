module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

theorem norm_le_sum_norm_of_eq_sum_smul
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ι → F) {f : E → F} {c : ι → E → ℝ} {x : E}
    (hrep : ∀ y, f y = ∑ i, c i y • b i) :
    ‖f x‖ ≤ ∑ i, ‖c i x‖ * ‖b i‖ := by
  classical
  rw [hrep x]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro i _
  rw [norm_smul]

theorem norm_iteratedFDeriv_le_sum_norm_iteratedFDeriv_of_eq_sum_smul
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ι → F) {f : E → F} {c : ι → E → ℝ} {N : ℕ} {x : E}
    (hrep : ∀ y, f y = ∑ i, c i y • b i)
    (hc : ∀ i, ContDiffAt ℝ N (c i) x) :
    ‖iteratedFDeriv ℝ N f x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ N (c i) x‖ * ‖b i‖ := by
  classical
  have hf_eq : f = fun y : E => ∑ i, c i y • b i := funext hrep
  rw [hf_eq]
  rw [iteratedFDeriv_fun_sum_apply
    (fun i _ => (hc i).smul_const (b i))]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro i _
  rw [iteratedFDeriv_smul_const_apply (hc i)]
  calc
    ‖((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ N (c i) x)‖
        ≤ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (b i)‖ *
            ‖iteratedFDeriv ℝ N (c i) x‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ = ‖b i‖ * ‖iteratedFDeriv ℝ N (c i) x‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply,
        ContinuousLinearMap.norm_id, one_mul]
    _ = ‖iteratedFDeriv ℝ N (c i) x‖ * ‖b i‖ := by
      rw [mul_comm]

theorem norm_iteratedFDeriv_le_sum_norm_iteratedFDeriv_basis
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis ι ℝ F) {f : E → F} {c : ι → E → ℝ} {N : ℕ} {x : E}
    (hrep : ∀ y, f y = ∑ i, c i y • b i)
    (hc : ∀ i, ContDiffAt ℝ N (c i) x) :
    ‖iteratedFDeriv ℝ N f x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ N (c i) x‖ * ‖b i‖ :=
  norm_iteratedFDeriv_le_sum_norm_iteratedFDeriv_of_eq_sum_smul
    (b := fun i => b i) hrep hc

end Calculus
end Analysis
end DifferentialGeometry

end
