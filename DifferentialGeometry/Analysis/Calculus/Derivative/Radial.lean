module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function

namespace DifferentialGeometry

theorem fderiv_ne_zero_of_hasDerivAt_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z : E} {c : ℝ} (hf : DifferentiableAt ℝ f z)
    (h : HasDerivAt (fun s : ℝ => f (s • z)) c 1) (hc : c ≠ 0) :
    fderiv ℝ f z ≠ 0 := by
  intro hzero
  have hγ : HasDerivAt (fun s : ℝ => s • z) z 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const z
  have hcomp : HasDerivAt (fun s : ℝ => f (s • z)) ((fderiv ℝ f z) z) 1 := by
    simpa only [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hγ (by simp)
  have hcz : (fderiv ℝ f z) z = c := hcomp.unique h
  exact hc (by rw [← hcz, hzero]; rfl)

end DifferentialGeometry
