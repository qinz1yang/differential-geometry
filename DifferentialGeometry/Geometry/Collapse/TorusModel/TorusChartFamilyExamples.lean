module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusChartFamily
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
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleConstants
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem torC1_hβ3 : torBetaC1 3 ≤ 3 / 20 := by simp [torBetaC1]

def torCircleFamilyC1 :
    CircleFamily 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) (fun _ => (1 : ℝ)) (fun _ => one_pos)
      torBetaC1 :=
  torCircleFamily torPeriodsC1 (R := 1) (β := torBetaC1) one_pos
    (by simp [torBetaC1]) (by simp [torBetaC1])
    (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
    (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)
    80000000 torC1 torus_circle_periods_second_axis_eq_eighty_million torC1_hβ3

theorem torC1_origin_centre :
    DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 0 0) ∈ torCircleFamilyC1.centres :=
  ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩

theorem torC1_origin_cutoff :
    torCircleFamilyC1.cutoff (DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 0 0))
      (DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 0 0)) = 1 :=
  torCircleFamilyC1.plateau _ torC1_origin_centre _
    (mem_ball_self (by norm_num))

theorem torC1_stratum_two (p : DifferentialGeometry.FlatTorus.Tor torPeriodsC1) :
    p ∈ scaledSplittingStratum.{0, 0} (fun _ : DifferentialGeometry.FlatTorus.Tor torPeriodsC1 => (1 : ℝ))
      (fun _ => one_pos) torBetaC1 2 := by
  rw [torStratum_two_eq_univ torPeriodsC1 one_pos (β := torBetaC1)
    (by simp [torBetaC1]) (by simp [torBetaC1]; norm_num) torC1_hβ3
    (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
    (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)]
  exact mem_univ p

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

def torusCircleOnlyChartFamily
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) 3) :
    LocalChartFamilyWithZeroSublevelTypes (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) (DifferentialGeometry.FlatTorus.torMetric torPeriodsC1)
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist torPeriodsC1) (fun _ => (1 : ℝ)) (fun _ => one_pos) 0
      torBetaC1 1 0 0 0 0 (1 / 1000) (1 / 1000) 0 0 0 0 0 0 0 (1 / 10) 0 0 0 0 0 0 0 0 oM :=
  torusChartFamilyWithZeroSublevelTypes torPeriodsC1 (R := 1) (β := torBetaC1) one_pos
    (by simp [torBetaC1]) (by simp [torBetaC1])
    (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
    (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)
    80000000 torC1 torus_circle_periods_second_axis_eq_eighty_million torC1_hβ3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) oM

variable (oM : ManifoldOrientation 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) 3)

theorem torusCircleOnlyChartFamily_circle_centres_nonempty : (torusCircleOnlyChartFamily oM).circle.centres.Nonempty :=
  by
    apply Set.Nonempty.image
    exact ⟨(0, 0), ⟨by simp, by simp⟩⟩

theorem torusCircleOnlyChartFamily_slim_edge_zero_centres_empty :
    (torusCircleOnlyChartFamily oM).slim.centres = ∅ ∧ (torusCircleOnlyChartFamily oM).edge.centres = ∅ ∧
      (torusCircleOnlyChartFamily oM).zero.centres = ∅ :=
  ⟨rfl, rfl, rfl⟩

end DifferentialGeometry.Geometry.Collapse
