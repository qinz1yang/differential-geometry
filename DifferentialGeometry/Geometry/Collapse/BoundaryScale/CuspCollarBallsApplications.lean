module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBounds
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarLocalization
public import DifferentialGeometry.Geometry.Hyperbolic.CuspTorusArea

public section

set_option autoImplicit false

noncomputable section

open Set Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.exists_collar_ball_data_of_distanceToBoundary_le_ten
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) {p : W.Carrier}
    (hp : distanceToBoundary W g p ≤ ENNReal.ofReal 10) :
    ∃ i, ∃ q : CuspHalfSpace, 0 ≤ q.2.val 0 ∧ q.2.val 0 < 11 ∧ (B.collar i).toFun q = p ∧
      (∀ r : ℝ, r ≤ 1 → riemannianBallOf g p r ⊆
        (B.collar i).toFun '' {q' : CuspHalfSpace | |q'.2.val 0 - q.2.val 0| < 101 / 100 * r ∧
          q'.2.val 0 < 98}) ∧
      (∀ x y : Topology.Torus, riemannianEDistOf (B.collar i).cusp.torusMetric x y ≤
        ENNReal.ofReal (2 * δ)) ∧
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure torusModel Topology.Torus
        (B.collar i).cusp.torusMetric univ).toReal ≤ 4 * Real.pi * δ ^ 2 := by
  obtain ⟨i, x, z, hz0, hz, hxp⟩ := B.exists_collar_height_lt_eleven hδ hp
  have hval : (halfSpaceOneLift z).val 0 = z :=
    (halfSpaceOneLift_val_zero z).trans (max_eq_left hz0)
  have hz0' : 0 ≤ (halfSpaceOneLift z).val 0 := hz0.trans hval.ge
  have hz' : (halfSpaceOneLift z).val 0 < 11 := hval.le.trans_lt hz
  have h96 : (halfSpaceOneLift z).val 0 ≤ 96 := hz'.le.trans (by norm_num : (11 : ℝ) ≤ 96)
  refine ⟨i, (x, halfSpaceOneLift z), hz0', hz', hxp, fun r hr => ?_,
    B.torus_riemannianEDistOf_le_two_mul hδ i,
    B.torus_area_le_four_pi_mul_sq hδ i⟩
  rw [← hxp]
  exact (B.collar i).riemannianBallOf_subset_image_window_of_le_hundredth hδ h96 hr

end DifferentialGeometry.Geometry.Collapse
