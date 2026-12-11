module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

noncomputable def unitSphereNormalize
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : {v : E // v ≠ 0}) : Metric.sphere (0 : E) 1 :=
  ⟨‖(v : E)‖⁻¹ • (v : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)⟩

@[simp] theorem unitSphereNormalize_coe
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : {v : E // v ≠ 0}) :
    (unitSphereNormalize v : E) = ‖(v : E)‖⁻¹ • (v : E) := rfl

end DifferentialGeometry.Analysis.InnerProductSpace
