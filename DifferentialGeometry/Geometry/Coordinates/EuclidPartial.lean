module

public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity

@[expose] public section

open scoped ContDiff

namespace DifferentialGeometry.Analysis.Laplacian.TensorRegularity

lemma euclidPartial_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hu : ContDiff ℝ ∞ u) (i : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (euclidPartial (E := E) i u) := by
  have hfd : ContDiff ℝ ∞ (fun y => fderiv ℝ u y) :=
    hu.fderiv_right (m := ∞) (by rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl])
  have hcomp : euclidPartial (E := E) i u =
      (fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) ∘ (fun y => fderiv ℝ u y) := by
    funext y; rfl
  rw [hcomp]
  exact (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single i 1)).contDiff.comp hfd

end DifferentialGeometry.Analysis.Laplacian.TensorRegularity
