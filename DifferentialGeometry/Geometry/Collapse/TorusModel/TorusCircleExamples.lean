module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleChart
public import Mathlib.Data.Int.Star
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

@[expose] public section

set_option autoImplicit false

noncomputable section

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
