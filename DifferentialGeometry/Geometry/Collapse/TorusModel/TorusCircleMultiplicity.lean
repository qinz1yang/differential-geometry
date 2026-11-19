module

public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Collapse

theorem circle_multiplicity_const_ge :
    (401 * 401 : ℝ) ≤ modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
      modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  have hq : (0 : ℝ) ≤ 1 / 2000000 := by norm_num
  have hω := euclideanUnitBallVolume_pos 3
  have hlow :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
      (n := 3) (by norm_num) (q := 1 / 2000000) (R := 3 * 2000000 + 2 / 3) (by norm_num)
  have hup :=
    DifferentialGeometry.Geometry.Comparison.modelVolume_neg_sq_le_euclidean_mul_exp
      (n := 3) (by norm_num) hq (R := 1 / 3) (by norm_num)
  have hexp : Real.exp (2 * (1 / 2000000) * (1 / 3)) < 2 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) DifferentialGeometry.Analysis.exp_half_lt_two
  have hpos : 0 < modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) :=
    lt_of_lt_of_le (by positivity)
      (DifferentialGeometry.Geometry.Riemannian.VolumeComparison.euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
        (n := 3) (by norm_num) (q := 1 / 2000000) (R := 1 / 3) (by norm_num))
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
