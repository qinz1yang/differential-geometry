module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskConormal

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry

theorem euclideanMetric_diskMapConformalCoefficient_id (z : ℂ) :
    diskMapConformalCoefficient (DifferentialGeometry.euclideanMetric (E := ℂ)) id z = 1 := by
  have h1 : diskMapPartial (E := ℂ) id z (1 : ℂ) = (1 : ℂ) := diskMapPartial_self z 1
  rw [diskMapConformalCoefficient, h1]
  change Inner.inner ℝ (1 : ℂ) (1 : ℂ) = 1
  simp

theorem euclideanMetric_diskMapConformalAt_id (z : ℂ) :
    DiskMapConformalAt (DifferentialGeometry.euclideanMetric (E := ℂ)) id z := by
  have h1 : diskMapPartial (E := ℂ) id z (1 : ℂ) = (1 : ℂ) := diskMapPartial_self z 1
  have hI : diskMapPartial (E := ℂ) id z Complex.I = Complex.I := diskMapPartial_self z Complex.I
  constructor
  · rw [h1, hI]
    change Inner.inner ℝ (1 : ℂ) Complex.I = 0
    simp
  · rw [h1, hI]
    change Inner.inner ℝ (1 : ℂ) (1 : ℂ) = Inner.inner ℝ Complex.I Complex.I
    simp

theorem euclideanMetric_inwardConormal_id_unit {z : ℂ} (hz : ‖z‖ = 1) :
    (DifferentialGeometry.euclideanMetric (E := ℂ)).inner z
      (diskMapInwardConormal (DifferentialGeometry.euclideanMetric (E := ℂ)) id z)
      (diskMapInwardConormal (DifferentialGeometry.euclideanMetric (E := ℂ)) id z) = 1 :=
  (euclideanMetric_diskMapConformalAt_id z).inwardConormal_unit hz
    (by rw [euclideanMetric_diskMapConformalCoefficient_id]; norm_num)

theorem euclideanMetric_inwardConormal_id_orthogonal (z : ℂ) :
    (DifferentialGeometry.euclideanMetric (E := ℂ)).inner z
      (diskMapPartial id z (Complex.I * z))
      (diskMapInwardConormal (DifferentialGeometry.euclideanMetric (E := ℂ)) id z) = 0 :=
  (euclideanMetric_diskMapConformalAt_id z).inwardConormal_orthogonal

end DifferentialGeometry.Geometry
