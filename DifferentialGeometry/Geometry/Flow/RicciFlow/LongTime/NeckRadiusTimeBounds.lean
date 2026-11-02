import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryGuardWindow
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
  DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem radius_le_neck_on_bounded_time
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {b r t U : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (htU : t ≤ U)
    (hscale : r ≤ b * Real.sqrt t) (hcap : b * Real.sqrt U ≤ Hp.parameters.neckRadius U) :
    r ≤ Hp.parameters.neckRadius t := by
  calc r ≤ b * Real.sqrt t := hscale
    _ ≤ b * Real.sqrt U := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htU) hb
    _ ≤ Hp.parameters.neckRadius U := hcap
    _ ≤ Hp.parameters.neckRadius t := Hp.radius_antitone ht (ht.trans htU) htU

theorem earlier_smaller_normalized_radius {b r q t v : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (ht : 0 ≤ t) (hv : 0 ≤ v) (htv : t / 2 ≤ v)
    (hr : r ≤ b * Real.sqrt t) (hqr : q ≤ r / 2) :
    q ≤ b * Real.sqrt v := by
  have hr0 : 0 ≤ r := by linarith
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  rw [mul_pow, Real.sq_sqrt ht] at hr2
  have hq2 := pow_le_pow_left₀ hq hqr 2
  rw [div_pow] at hq2
  have hbt : b ^ 2 * t ≤ b ^ 2 * (2 * v) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
  have hsqrt : (b * Real.sqrt v) ^ 2 = b ^ 2 * v := by rw [mul_pow, Real.sq_sqrt hv]
  have hpos : 0 ≤ b * Real.sqrt v := mul_nonneg hb (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg b) hv]

end DifferentialGeometry.RicciFlow.LongTime
