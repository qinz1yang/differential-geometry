import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6SeedBallFootprintCXSP
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem secondary_unit_ball_scalar
    {P : OrientedThreeStage.{u}} {g : P.Metric} {y : P.Carrier} {eps C1 C2 C L Q : ℝ}
    (W : SpatialCanonicalWitness g eps C1 C2 y)
    (hC : 1 ≤ C) (hC2 : 2 * C2 ≤ C) (hL : 3 ≤ L) (hQ : 0 < Q)
    (hupper : metricScalarAt g y < Q * (L + 1)) :
    1 / 2 ≤ C * L ∧
      ∀ z ∈ riemannianBallOf g y (Real.sqrt (metricScalarAt g y))⁻¹,
        metricScalarAt g z ≤ (C * L) * Q := by
  have hL0 : 0 ≤ L := by linarith
  have hC20 : 0 ≤ C2 := (by norm_num : (0 : ℝ) ≤ 1).trans W.one_le_comparison_constant
  have hCL : L ≤ C * L := by nlinarith only [mul_le_mul_of_nonneg_right hC hL0]
  refine ⟨by linarith only [hCL, hL], ?_⟩
  intro z hz
  have hscalar := (W.scalar_bounds z
    (W.ball_inside (riemannianBallOf_mono _ _ W.radius_lower hz))).2
  calc
    metricScalarAt g z ≤ C2 * metricScalarAt g y := hscalar
    _ ≤ C2 * (Q * (L + 1)) := mul_le_mul_of_nonneg_left hupper.le hC20
    _ ≤ (2 * C2) * (L * Q) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : L + 1 ≤ 2 * L)
        (mul_nonneg hC20 hQ.le)
      nlinarith only [hm]
    _ ≤ C * (L * Q) := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hL0 hQ.le)
    _ = (C * L) * Q := by ring

theorem secondary_unit_ball_distance
    {P : OrientedThreeStage.{u}} (g : P.Metric) {p y : P.Carrier}
    {H0 r L Rn dCenter d0 : ℝ} (hH : 0 < H0) (hr : 0 < r) (hL : 3 ≤ L)
    (hlower : (H0 * (r ^ 2)⁻¹) * (L - 1) < Rn)
    (hdCenter : 0 ≤ dCenter) (hfit : dCenter + 1 / Real.sqrt H0 ≤ d0)
    (hcenter : riemannianEDistOf g p y ≤ ENNReal.ofReal (dCenter * r)) :
    ∀ z ∈ riemannianBallOf g y (Real.sqrt Rn)⁻¹,
      riemannianEDistOf g p z ≤ ENNReal.ofReal (d0 * r) := by
  let Q := H0 * (r ^ 2)⁻¹
  have hQ : 0 < Q := mul_pos hH (inv_pos.mpr (sq_pos_of_pos hr))
  have hQR : Q ≤ Rn := by
    have hm := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ L - 1) hQ.le
    nlinarith only [hm, hlower]
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsR : 0 < Real.sqrt Rn := Real.sqrt_pos.mpr (hQ.trans_le hQR)
  have hradius : (Real.sqrt Rn)⁻¹ ≤ 1 / Real.sqrt Q := by
    rw [one_div]
    exact (inv_le_inv₀ hsR hsQ).mpr (Real.sqrt_le_sqrt hQR)
  intro z hz
  apply seed_closedBall_distance g hH hr (by norm_num : (0 : ℝ) ≤ 1)
    hdCenter hfit hcenter z
  exact hz.le.trans (ENNReal.ofReal_le_ofReal hradius)

end DifferentialGeometry.RicciFlow.LongTime
