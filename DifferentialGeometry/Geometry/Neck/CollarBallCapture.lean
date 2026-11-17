module

public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Manifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]

theorem _root_.DifferentialGeometry.Geometry.Neck.collar_ball_subset_image_of_eps_lt_one (C : CylinderReference)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞)
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps R : ℝ}
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn h g F U times order eps) (hmetric : h 0 = C.metric 0)
    (heps : eps < 1) (hzero : 0 ∈ times) (hR : 0 < R)
    (hsource : U ⊆ F.source) (hslab : univ ×ˢ Icc (-R) R ⊆ U)
    (p : Sphere 2) :
    riemannianBallOf (g 0) (F (p, 0)) (Real.sqrt (1 - eps) * R) ⊆
      F '' (univ ×ˢ Icc (-R) R) := by
  have hminus : 0 < 1 - eps := sub_pos.mpr heps
  have hsqrt : 0 < Real.sqrt (1 - eps) := Real.sqrt_pos.mpr hminus
  have hball : riemannianClosedBallOf (C.metric 0) (p, 0) R ⊆
      univ ×ˢ Icc (-R) R := by
    simpa only [zero_sub, zero_add] using C.closedBall_subset_slab (p, 0) hR.le
  have hcapture := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (C.metric 0) (g 0) F (p, 0)
    (L := (Real.sqrt (1 - eps))⁻¹) hR (inv_pos.mpr hsqrt)
    (C.isCompact_closedBall (p, 0) hR.le) (hball.trans (hslab.trans hsource))
    (by
      intro y hy v
      have hlow := (cmp.equivalence 0 hzero y (hslab (hball hy)) v).1
      rw [hmetric, cmp.pullback_eq 0 y (hslab (hball hy)) (fun _ => v)] at hlow
      have hh := mul_le_mul_of_nonneg_left hlow (inv_pos.mpr hminus).le
      rw [← mul_assoc, inv_mul_cancel₀ hminus.ne', one_mul] at hh
      simpa only [inv_pow, Real.sq_sqrt hminus.le] using hh)
  rw [div_inv_eq_mul, mul_comm R] at hcapture
  exact hcapture.trans (image_mono hball)

end DifferentialGeometry.Geometry.Neck
