module

public import DifferentialGeometry.Geometry.Curvature.Cylinder
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature

theorem sqrt_inner_ricciSharp_cylinderReferenceMetric_le {s : ℝ} (hs : s ≤ 0)
    (y : Cylinder) (v : TangentSpace CylinderModel y) :
    Real.sqrt ((cylinderReferenceMetric s).inner y (ricciSharp (cylinderReferenceMetric s) y v)
        (ricciSharp (cylinderReferenceMetric s) y v)) ≤
      (1 / 2) * Real.sqrt ((cylinderReferenceMetric s).inner y v v) := by
  let g := cylinderReferenceMetric s
  let u : TangentSpace CylinderModel y := (v.1, 0)
  have hc : 0 < 2 * (1 - s) := by linarith
  have he : ricciSharp g y v = (2 * (1 - s))⁻¹ • u := by
    refine (ricciSharp_cylinderReferenceMetric hs y v).trans ?_
    apply Prod.ext
    · rfl
    · change (0 : ℝ) = (2 * (1 - s))⁻¹ * 0
      ring
  have hn : Real.sqrt (g.inner y u u) ≤ Real.sqrt (g.inner y v v) := by
    apply Real.sqrt_le_sqrt
    rw [cylinderReferenceMetric_inner s hs, cylinderReferenceMetric_inner s hs]
    nlinarith [sq_nonneg v.2]
  have hcoef : |(2 * (1 - s))⁻¹| ≤ 1 / 2 := by
    rw [abs_of_pos (inv_pos.mpr hc)]
    rw [inv_le_comm₀ hc (by norm_num)]
    linarith
  change Real.sqrt (g.inner y (ricciSharp g y v) (ricciSharp g y v)) ≤
    (1 / 2) * Real.sqrt (g.inner y v v)
  calc
    _ = Real.sqrt (g.inner y ((2 * (1 - s))⁻¹ • u) ((2 * (1 - s))⁻¹ • u)) := by rw [he]
    _ = |(2 * (1 - s))⁻¹| * Real.sqrt (g.inner y u u) :=
      DifferentialGeometry.Geometry.Riemannian.sqrt_inner_smul g y _ u
    _ ≤ (1 / 2) * Real.sqrt (g.inner y v v) :=
      mul_le_mul hcoef hn (Real.sqrt_nonneg _) (by norm_num)

end DifferentialGeometry.Geometry.Neck
