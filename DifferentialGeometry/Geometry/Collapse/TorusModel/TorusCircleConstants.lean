module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleChart
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

set_option autoImplicit false

noncomputable section

section TorusCircleExamples

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

def torPeriodsC1 : DifferentialGeometry.FlatTorus.LatticePeriods where
  L := fun i => if i = 2 then 1 / 10 ^ 7 else 80000000
  pos := fun i => by
    by_cases h : i = 2 <;> simp [h]

def torBetaC1 : ℕ → ℝ := fun k => if k = 3 then 3 / 20 else 1 / 10 ^ 7

theorem torC1 : torPeriodsC1.L 0 = ((80000000 : ℕ) : ℝ) * 1 := by
  simp [torPeriodsC1]

theorem torus_circle_periods_second_axis_eq_eighty_million : torPeriodsC1.L 1 = ((80000000 : ℕ) : ℝ) * 1 := by
  simp [torPeriodsC1]

theorem torus_circle_periods_third_axis_eq_ten_millionth : torPeriodsC1.L 2 = 1 / 10 ^ 7 := by simp [torPeriodsC1]

theorem torC1_planePeriod : FlatTorus.planePeriod torPeriodsC1 = 80000000 := by
  simp [FlatTorus.planePeriod, torPeriodsC1]

theorem torC1_chart :
    letI := (DifferentialGeometry.FlatTorus.torusMetricSpace torPeriodsC1).rescale (1 : ℝ)⁻¹ (inv_pos.mpr one_pos)
    (torChart torPeriodsC1 (R := 1) (β := torBetaC1) one_pos
      (by simp [torBetaC1]) (by simp [torBetaC1])
      (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
      (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)
      (DifferentialGeometry.FlatTorus.torPi torPeriodsC1 0)).center = DifferentialGeometry.FlatTorus.torPi torPeriodsC1 0 :=
  rfl

theorem torC1_cover (p : DifferentialGeometry.FlatTorus.Tor torPeriodsC1) :
    ∃ j ∈ DifferentialGeometry.FlatTorus.torCentres torPeriodsC1 1 80000000, dist p j ≤ 1 := by
  have h := DifferentialGeometry.FlatTorus.TorusPeriods.exists_cover
    (DifferentialGeometry.FlatTorus.toFlatTorusPeriods torPeriodsC1) one_pos 80000000
    torC1 torus_circle_periods_second_axis_eq_eighty_million
    (by
      dsimp only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods]
      rw [torus_circle_periods_third_axis_eq_ten_millionth]
      norm_num) p
  dsimp only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods,
    DifferentialGeometry.FlatTorus.TorusPeriods.centres,
    DifferentialGeometry.FlatTorus.TorusPeriods.dist] at h
  rwa [DifferentialGeometry.FlatTorus.torCentres_eq_image] at h

theorem torC1_sep :
    1 ≤ dist (DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 0 0))
      (DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 1 0)) :=
  DifferentialGeometry.FlatTorus.TorusPeriods.exists_sep
    (DifferentialGeometry.FlatTorus.toFlatTorusPeriods torPeriodsC1) one_pos 80000000
    torC1 torus_circle_periods_second_axis_eq_eighty_million
    (a := 0) (b := 0) (a' := 1) (b' := 0)
    (by simp) (by simp) (by simp) (by simp) (by simp)

end DifferentialGeometry.Geometry.Collapse

end TorusCircleExamples

section TorusCircleMultiplicity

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

end TorusCircleMultiplicity
