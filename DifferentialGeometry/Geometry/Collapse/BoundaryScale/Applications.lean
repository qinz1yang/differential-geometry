import DifferentialGeometry.Geometry.Collapse.BoundaryScale.AnalyticData
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CurvatureBuffers
import DifferentialGeometry.Geometry.Hyperbolic.Cusp

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem curvatureRadius_cusp_lt_three (Hc : HyperbolicCusp) (p : CuspHalfSpace)
    (v w : TangentSpace halfCollarModel p)
    (hgram : 0 < Hc.metric.inner p v v * Hc.metric.inner p w w - Hc.metric.inner p v w ^ 2) :
    curvatureRadius Hc.metric p < 3 := by
  apply curvatureRadius_lt_three_of_negative_plane Hc.metric p v w hgram
  rw [cusp_constant_sectional_curvature_of_fields Hc.torusMetric Hc.torus_flat Hc.metric
    Hc.metric_formula p v w]
  linarith only [hgram]

section Carrier

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem boundary_standing_normalized_data {K : ℕ} {A : ℝ → ℝ} {n δ w' ρ : ℝ}
    (hn : 3 ≤ n) (hδ : 0 ≤ δ) (hδn : δ * (16 * n ^ 4) ≤ 1)
    (hcoll : boundaryVolumeCollapsed W g δ)
    (hderiv : curvatureDerivativesControlled g K A δ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w)
    (hnear : ∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
      1 ≤ curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
        ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a))
    (hwn : n⁻¹ ≤ w') (hwc : w' < euclideanThreeUnitBallVolume)
    (p : W.Carrier) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * firstVolumeScale g p w') :
    ENNReal.ofReal (2 * n * firstVolumeScale g p n⁻¹) < curvatureRadius g p ∧
      (∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p (n / 4),
        SectionalBoundedBelowAt (normalizedCenterMetric g ρ hρ) y (-((n / 4) ^ 2)⁻¹)) ∧
      ∀ R, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
        ∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p R,
          curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k y ≤
            (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2) w' := by
  have hstand := ofReal_two_mul_firstVolumeScale_lt_curvatureRadius_of_boundary_data W g hn hδ
    hδn hcoll hnear p
  have hδn' : δ * n ^ 4 ≤ 1 := by linarith only [hδn]
  exact ⟨hstand,
    normalizedCenterMetric_sectional_of_standing g p (by linarith only [hn]) hstand hwn hρ hρu,
    normalizedCenterMetric_derivative_bounds_of_standing g p hderiv hA
      (by linarith only [hn]) hδn'
      hstand hwn hwc hρ hρu⟩

theorem scaled_ball_subset_interior_of_negative_plane {p q : W.Carrier} {D n u ρ B : ℝ}
    (hDp : distanceToBoundary W g p = ENNReal.ofReal D) (hD : 10 < D)
    (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal (D + 101 / 100))
    (v w : TangentSpace W.model q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -(1 / 8) * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2))
    (hstand : ENNReal.ofReal (2 * n * u) < curvatureRadius g p)
    (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u) (hB : B ≤ n / 2) :
    riemannianBallOf g p (B * ρ) ⊆ W.model.interior W.Carrier := by
  have hR := curvatureRadius_le_add_three_of_negative_plane g (by linarith) hq v w hgram hneg
  apply riemannianBallOf_scaled_subset_interior W g (by
    rw [hDp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hD) _ hstand hρ hρu hB
  rw [hDp, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  exact hR

end Carrier

end DifferentialGeometry.Geometry.Collapse
