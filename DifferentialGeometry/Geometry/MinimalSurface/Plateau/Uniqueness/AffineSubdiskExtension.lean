module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction

@[expose] public section

noncomputable section

open Set Filter Function Metric Manifold DifferentialGeometry MeasureTheory ComplexConjugate
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

theorem diskExtension_affineSubdisk {Y : Type*} [TopologicalSpace Y] (q : C(closedDisk, Y))
    (r : ℝ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    diskExtension (affineSubdisk q 0 r) w = diskExtension q ((r : ℂ) * w) := by
  have h := diskExtension_coe (affineSubdisk q 0 r : closedDisk → Y) ⟨w, hw⟩
  change diskExtension (affineSubdisk q 0 r) w = _ at h
  rw [h]
  change diskExtension q (0 + r • w) = _
  rw [zero_add, Complex.real_smul]

end DifferentialGeometry.Geometry
