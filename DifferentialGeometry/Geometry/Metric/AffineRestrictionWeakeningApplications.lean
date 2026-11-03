module

public import DifferentialGeometry.Geometry.Metric.AffineRestrictionWeakening

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped ENNReal

namespace DifferentialGeometry.MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem plane_cloud_test_weakening {A : AffineSubspace ℝ E} {x : E} (hxA : x ∈ A)
    {ρ Γ δ : ℝ} (hρ : 0 < ρ) (hΓ : 0 < Γ) (hΓδ : Γ < δ / 8) :
    hausdorffEDist ((A : Set E) ∩ ball x (ρ / δ)) ((A : Set E) ∩ ball x (ρ / δ)) ≤
      ENNReal.ofReal (δ * ρ) :=
  cloud_test_weakening (S := (A : Set E)) hxA hxA hρ hΓ hΓδ
    ((hausdorffEDist_self).trans_le zero_le)

theorem affine_restriction_line_example {e r : ℝ} (he : 0 < e) (hr : 0 < r) :
    hausdorffEDist ((⊤ : AffineSubspace ℝ ℝ) ∩ closedBall (0 : ℝ) r)
        (((⊤ : AffineSubspace ℝ ℝ) : Set ℝ) ∩ closedBall (0 : ℝ) r) ≤ ENNReal.ofReal (6 * e) :=
  affine_restriction_closedBall (S := ((⊤ : AffineSubspace ℝ ℝ) : Set ℝ))
    (AffineSubspace.mem_top ℝ ℝ 0) (AffineSubspace.mem_top ℝ ℝ 0) he hr le_rfl
    ((hausdorffEDist_self).trans_le zero_le)

end DifferentialGeometry.MetricGeometry
