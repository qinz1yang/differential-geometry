module

public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderDeckRecentering
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric

public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Metric.Cylinder

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Product (SpatialNeckCylinder SpatialNeckCylinderModel)

theorem scalarOneShrinkingCylinderMetric_pullback_lineTranslation
    (t : ℝ) (ht : t < 1) (c : ℝ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht)
      (Metric.Cylinder.cylinderLineTranslation c) = Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, s⟩ ⟨v, a⟩ ⟨w, b⟩
  erw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  simp only [Metric.Cylinder.cylinderLineTranslation_apply]
  erw [Metric.Cylinder.mfderiv_cylinderLineTranslation, Metric.Cylinder.mfderiv_cylinderLineTranslation]
  erw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner, Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem cylinderLineTranslation_centered_pullback
    (g : ℝ → SmoothRiemannianMetric I M)
    (d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, I⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) d =
      Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) (p : M) :
    let z := d.symm p
    let e := (Metric.Cylinder.cylinderLineTranslation z.2).trans d
    e (z.1, 0) = p ∧
      (∀ y : SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
      ∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) e =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  dsimp only
  refine ⟨?_, fun _ => rfl, ?_⟩
  · change d ((d.symm p).1, 0 + (d.symm p).2) = p
    rw [zero_add]
    exact d.apply_symm_apply p
  · intro t ht
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hmetric t ht,
      scalarOneShrinkingCylinderMetric_pullback_lineTranslation]

end DifferentialGeometry.Geometry.Metric.Cylinder

end
