module

public import DifferentialGeometry.Analysis.SpecialFunctions.Sqrt.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

@[expose] public section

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

end DifferentialGeometry.RicciFlow.LongTime
