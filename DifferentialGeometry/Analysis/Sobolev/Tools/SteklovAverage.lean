module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient
public import DifferentialGeometry.Analysis.Sobolev.SteklovAverage

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

local instance SteklovAverage.instMeasurableSpaceEuclideanSpaceRealFin_differentialGeometry : MeasurableSpace E := WithLp.measurableSpace 2 (Fin d → ℝ)

theorem hasWeakPartialDeriv_integral_translate
    {w : E → ℝ} (hw : MemLp w 2 volume) (k : Fin d) (h : ℝ) :
    DeGiorgi.HasWeakPartialDeriv k (diffQuot k h w)
      (fun x => h⁻¹ * ∫ r in (0 : ℝ)..h, w (x + r • EuclideanSpace.single k 1)) univ := by
  have hloc : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  have hgen := hasWeakPartialDeriv_steklovAverage (d := d) hloc k h
  rw [show diffQuot k h w =
      (fun x => (w (x + h • EuclideanSpace.single k 1) - w x) / h) by
    funext x
    by_cases hh : h = 0
    · subst h
      simp [diffQuot]
    · rw [diffQuot_apply_of_ne k hh]]
  simpa only [smul_eq_mul] using hgen

end DifferentialGeometry.Analysis.Sobolev
