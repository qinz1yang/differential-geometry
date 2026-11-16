module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem mfderiv_extChartAt_apply_mfderiv_symm {q : M} {y : E} (hy : y ∈ (extChartAt I q).target)
    (w : E) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I q) ((extChartAt I q).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I q).symm y w) : E) = w := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := q) hy
  rw [I.range_eq_univ, mfderivWithin_univ] at h
  exact congrArg (fun L : E →L[ℝ] E => L w) h

end DifferentialGeometry.Geometry.Manifold
