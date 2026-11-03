module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

noncomputable section

open scoped Manifold

namespace DifferentialGeometry
namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_eq_id_of_comp_smul_eq_smul_id
    {f : E → M} {t : ℝ} (ht : t ≠ 0)
    (hf : MDifferentiableAt 𝓘(ℝ, E) I f (0 : E))
    (h : HasMFDerivAt 𝓘(ℝ, E) I (fun v : E => f (t • v))
      (0 : E) (t • ContinuousLinearMap.id ℝ E)) :
    mfderiv 𝓘(ℝ, E) I f (0 : E) = ContinuousLinearMap.id ℝ E := by
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I f (0 : E)
  have hsmul : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => t • v)
      (0 : E) (t • ContinuousLinearMap.id ℝ E) :=
    ((hasFDerivAt_id (0 : E)).const_smul t).hasMFDerivAt
  have hf_at : HasMFDerivAt 𝓘(ℝ, E) I f ((fun v : E => t • v) 0) L := by
    have hpoint : (fun v : E => t • v) 0 = (0 : E) := smul_zero t
    rw [hpoint]
    exact hf.hasMFDerivAt
  have hchain := hf_at.comp (0 : E) hsmul
  have hLeq : L.comp (t • ContinuousLinearMap.id ℝ E) =
      t • ContinuousLinearMap.id ℝ E :=
    hchain.mfderiv.symm.trans h.mfderiv
  have hfactor : L.comp (t • ContinuousLinearMap.id ℝ E) = t • L := by
    ext δ
    exact L.map_smul t δ
  exact (smul_right_injective (E →L[ℝ] E) ht) (hfactor.symm.trans hLeq)

end Analysis
end DifferentialGeometry

end
