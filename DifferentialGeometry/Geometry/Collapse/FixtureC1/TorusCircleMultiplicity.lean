import DifferentialGeometry.Geometry.Collapse.RescaledLimits.ModifiedScale
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Collapse

theorem euclid_le_modelVolume_neg_sq_three {q R : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) :
    euclideanUnitBallVolume 3 * R ^ 3 ≤ modelVolume (-(q ^ 2)) 3 R := by
  rw [modelVolume_neg_sq q 3 R hq, hyperbolicRadialVolume]
  have hc := euclideanUnitBallVolume_pos 3
  have hint : ∫ t in (0 : ℝ)..R, t ^ 2 ≤
      ∫ t in (0 : ℝ)..R, hyperbolicDensity q (3 - 1) t := by
    apply intervalIntegral.integral_mono_on hR
    · exact (continuous_pow 2).intervalIntegrable 0 R
    · exact ((hyperbolicSn_continuous q).pow _).intervalIntegrable 0 R
    · intro t ht
      have h := hyperbolicSn_ge_self hq ht.1
      exact pow_le_pow_left₀ ht.1 h 2
  rw [integral_pow] at hint
  calc euclideanUnitBallVolume 3 * R ^ 3
      = ((3 : ℕ) : ℝ) * euclideanUnitBallVolume 3 * ((R ^ (2 + 1) - 0 ^ (2 + 1)) / (2 + 1)) := by
        push_cast
        ring
    _ ≤ ((3 : ℕ) : ℝ) * euclideanUnitBallVolume 3 *
          ∫ t in (0 : ℝ)..R, hyperbolicDensity q (3 - 1) t :=
        mul_le_mul_of_nonneg_left hint (by positivity)

theorem circle_multiplicity_const_ge :
    (401 * 401 : ℝ) ≤ modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
      modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  have hq : (0 : ℝ) ≤ 1 / 2000000 := by norm_num
  have hω := euclideanUnitBallVolume_pos 3
  have hlow := euclid_le_modelVolume_neg_sq_three hq (R := 3 * 2000000 + 2 / 3) (by norm_num)
  have hup := modelVolume_neg_sq_three_le hq (R := 1 / 3) (by norm_num)
  have hexp : Real.exp (2 * (1 / 2000000) * (1 / 3)) < 2 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_half_lt_two
  have hpos : 0 < modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) :=
    lt_of_lt_of_le (by positivity) (euclid_le_modelVolume_neg_sq_three hq (R := 1 / 3)
      (by norm_num))
  rw [le_div_iff₀ hpos]
  have h1 : modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) ≤
      euclideanUnitBallVolume 3 * (1 / 3) ^ 3 * 2 :=
    hup.trans (mul_le_mul_of_nonneg_left hexp.le (by positivity))
  calc (401 * 401 : ℝ) * modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)
      ≤ (401 * 401) * (euclideanUnitBallVolume 3 * (1 / 3) ^ 3 * 2) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ euclideanUnitBallVolume 3 * (3 * 2000000 + 2 / 3) ^ 3 := by
        have : (401 * 401 : ℝ) * ((1 / 3) ^ 3 * 2) ≤ (3 * 2000000 + 2 / 3) ^ 3 := by norm_num
        nlinarith
    _ ≤ _ := hlow

end DifferentialGeometry.Geometry.Collapse
