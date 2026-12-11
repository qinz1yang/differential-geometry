module

public import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Metric.Family.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Coordinates.Frame
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuousOn_chartGramMatrix_of_tensor0SFamily
    {A : ℝ → (x : M) → Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) 2 x} {J : Set ℝ}
    (hA : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 J A)
    (alpha : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M => A q.1 q.2 (Curvature.vec2
        (chartBasisVecFiber (I := I) alpha i q.2)
        (chartBasisVecFiber (I := I) alpha j q.2)))
      (J ×ˢ (trivializationAt E (TangentSpace I) alpha).baseSet) := by
  let Q := ↥(J ×ˢ (trivializationAt E (TangentSpace I) alpha).baseSet)
  have hframe (l : Fin 2) : Continuous (fun q : Q =>
      TotalSpace.mk' E q.1.2
        (chartBasisVecFiber (I := I) alpha (![i, j] l) q.1.2)) :=
    (chartBasisVec_contMDiffOn (I := I) alpha (![i, j] l)).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun q : Q => q.2.2)
  have heval := hA.eval_continuous (P := Q)
    (τ := fun q : Q => q.1.1) (b := fun q : Q => q.1.2)
    (v := fun l (q : Q) => chartBasisVecFiber (I := I) alpha (![i, j] l) q.1.2)
    (continuous_fst.comp continuous_subtype_val) (fun q : Q => q.2.1)
    (continuous_snd.comp continuous_subtype_val) hframe
  rw [continuousOn_iff_continuous_domRestrict]
  exact heval.congr (fun q => by
    congr 1
    funext l
    fin_cases l <;> simp [Curvature.vec2])

end DifferentialGeometry.Geometry
