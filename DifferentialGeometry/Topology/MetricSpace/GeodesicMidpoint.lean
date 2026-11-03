module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import DifferentialGeometry.Topology.MetricSpace.GeodesicCompactness
public import DifferentialGeometry.Topology.MetricSpace.Geodesic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology NNReal

namespace Metric

variable {X : Type*} [MetricSpace X]

theorem exists_metric_segment_of_midpoints [ProperSpace X]
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (a b : X) :
    ∃ f : Icc (0 : ℝ) 1 → X, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isometricSegment_of_midpoints hm a b
  by_cases hzero : dist a b = 0
  · have hab : a = b := dist_eq_zero.mp hzero
    subst b
    refine ⟨fun _ => a, continuous_const, rfl, rfl, ?_⟩
    intro s t
    simp
  · have hDpos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
    let f : Icc (0 : ℝ) 1 → X := fun s =>
      γ ⟨(s : ℝ) * dist a b, by
        constructor
        · exact mul_nonneg s.property.1 hDpos.le
        · nlinarith [s.property.2, hDpos.le]⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · apply hγ.continuous.comp
      exact Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    · simpa only [f, zero_mul] using hγ0
    · simpa only [f, one_mul] using hγ1
    · intro s t
      dsimp only [f]
      rw [hγ.dist_eq, Subtype.dist_eq, Real.dist_eq]
      rw [← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
      exact mul_comm _ _

theorem exists_midpoint_of_approximate_midpoints [ProperSpace X] (a b : X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z, dist a z ≤ dist a b / 2 + ε ∧
      dist b z ≤ dist a b / 2 + ε) :
    ∃ z, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2 := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose z hza hzb using fun n => h (ε n) (hpos n)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hevent : ∀ᶠ n in atTop, z n ∈ closedBall a (dist a b / 2 + 1) := by
    filter_upwards [hε.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    change dist (z n) a ≤ dist a b / 2 + 1
    rw [dist_comm]
    exact (hza n).trans (by linarith)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨m, _, hm⟩ := (isCompact_closedBall a (dist a b / 2 + 1)).ultrafilter_le_nhds
    (Ultrafilter.map z U) (le_principal_iff.mpr (hU hevent))
  change Tendsto z U (𝓝 m) at hm
  have ham : dist a m ≤ dist a b / 2 := by
    have hh := le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hm)
      (tendsto_const_nhds.add (hε.mono_left hU)) (Eventually.of_forall hza)
    simpa only [add_zero] using hh
  have hbm : dist b m ≤ dist a b / 2 := by
    have hh := le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hm)
      (tendsto_const_nhds.add (hε.mono_left hU)) (Eventually.of_forall hzb)
    simpa only [add_zero] using hh
  have htri := dist_triangle a m b
  rw [dist_comm b m] at hbm
  refine ⟨m, ?_, ?_⟩ <;> linarith

theorem exists_metric_segment_of_approximate_midpoints [ProperSpace X]
    (h : ∀ a b : X, ∀ ε : ℝ, 0 < ε → ∃ z, dist a z ≤ dist a b / 2 + ε ∧
      dist b z ≤ dist a b / 2 + ε) (a b : X) :
    ∃ f : Icc (0 : ℝ) 1 → X, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t :=
  exists_metric_segment_of_midpoints
    (fun x y => exists_midpoint_of_approximate_midpoints x y (h x y)) a b

end Metric
