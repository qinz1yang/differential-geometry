import DifferentialGeometry.Geometry.Collapse.BoundaryZeroScale
import DifferentialGeometry.Geometry.Collapse.CutPieceBalls
import DifferentialGeometry.Geometry.Boundary.Distance

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature
open Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem nine_lt_distanceToBoundary_of_mem_ball (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {i x : W.Carrier} {r : ℝ} (hr : r ≤ 1)
    (hi : ENNReal.ofReal boundaryBufferDistance < distanceToBoundary W g i)
    (hx : x ∈ riemannianBallOf g i r) :
    ENNReal.ofReal 9 < distanceToBoundary W g x := by
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    change riemannianEDistOf g i x < ENNReal.ofReal r at hx
    rw [ENNReal.ofReal_of_nonpos h.le] at hx
    exact (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ _)) hx
  have hri : ENNReal.ofReal (r + 9) ≤ distanceToBoundary W g i := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hi.le
    rw [boundaryBufferDistance]
    linarith
  exact (DifferentialGeometry.Geometry.Boundary.upperSemicontinuous_distanceToBoundary W g).2.2.2.2
    i x r 9 hr0 (by norm_num) hri hx

theorem boundary_localization (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {i x : W.Carrier} {r : ℝ} (hr : 0 < r)
    (v w : TangentSpace W.model x)
    (hplane : 0 < g.inner x v v * g.inner x w w - g.inner x v w ^ 2)
    (hlower : SectionalBoundedBelowAt g x (-(1 / (60 * r) ^ 2)))
    (hupper : metricRm04StandardAt (I := W.model) (M := W.Carrier) g x v w w v ≤
      -(1 / 8) * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2))
    (hi : ENNReal.ofReal boundaryBufferDistance < distanceToBoundary W g i) :
    r ≤ Real.sqrt 8 / 60 ∧ r < 1 / 20 ∧
      ∀ y ∈ riemannianBallOf g i r, ENNReal.ofReal 9 < distanceToBoundary W g y := by
  obtain ⟨h1, h2⟩ := zeroScale_le_of_sectional_lower_bound g x hr v w hplane hlower hupper
  exact ⟨h1, h2, fun y hy =>
    nine_lt_distanceToBoundary_of_mem_ball W g (h2.le.trans (by norm_num)) hi hy⟩

end DifferentialGeometry.Geometry.Collapse
