import DifferentialGeometry.Geometry.Metric.Approximation.Bilipschitz
import DifferentialGeometry.Geometry.Metric.Approximation.PrescribedProductCoordinates
import DifferentialGeometry.Topology.MetricSpace.GromovHausdorff.KleinerLottTransport

set_option autoImplicit false

noncomputable section

open Set Metric Function

namespace DifferentialGeometry.MetricGeometry

universe u v

namespace PointedBallApprox

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]
variable {p : X} {a : E} {b : Y} {R ε δ : ℝ}

theorem toKleinerLottWithFirstCoordinate_toFun
    (f : PointedBallApprox p (WithLp.toLp 2 (a, b)) R ε) (h : X → E)
    (hδ : 0 < δ) (hδone : δ < 1) (hε : ε < δ / 2) (hR : δ⁻¹ ≤ R) (x : BallCarrier p R) :
    (f.toKleinerLottWithFirstCoordinate h hδ hδone hε hR).toFun x.val = f.toFun x := by
  classical
  change (if hx : dist x.val p ≤ R then f.toFun ⟨x.val, hx⟩ else WithLp.toLp 2 (h x.val, b)) = _
  rw [dite_eq_left x.property]

end PointedBallApprox

end DifferentialGeometry.MetricGeometry
