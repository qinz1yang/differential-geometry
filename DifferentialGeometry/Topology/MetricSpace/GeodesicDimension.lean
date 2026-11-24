module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Analysis.NormedSpace.OpenImageDimension

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace Metric

variable {X : Type*} [MetricSpace X]

theorem one_le_dimH_of_nonconstant_segment {a b : X} (hab : a ≠ b)
    {f : Icc (0 : ℝ) 1 → X}
    (hd : ∀ s t, dist (f s) (f t) = dist a b * dist s t) :
    1 ≤ dimH (univ : Set X) := by
  let c := dist a b
  have hc : 0 < c := dist_pos.mpr hab
  let S : Set X := range f
  let g : X → ℝ := fun x => dist x (f ⟨0, by norm_num⟩)
  have hg : LipschitzWith 1 g := LipschitzWith.dist_left _
  have hmem : (interior (g '' S)).Nonempty := by
    refine ⟨c / 2, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    apply Filter.mem_of_superset
      (Metric.ball_mem_nhds (c / 2) (by positivity : 0 < c / 4))
    intro y hy
    have hy' : |y - c / 2| < c / 4 := by simpa only [mem_ball, Real.dist_eq] using hy
    have hy'' := abs_lt.mp hy'
    have h0 : 0 ≤ y := by linarith only [hy''.1, hc]
    have h1 : y ≤ c := by linarith only [hy''.2, hc]
    let t : Icc (0 : ℝ) 1 :=
      ⟨y / c, ⟨div_nonneg h0 hc.le, (div_le_one hc).mpr h1⟩⟩
    refine ⟨f t, ?_, ?_⟩
    · exact ⟨t, rfl⟩
    · dsimp only [g]
      rw [hd t ⟨0, by norm_num⟩]
      have ht : dist t (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) = y / c := by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h0 hc.le)]
      rw [ht]
      field_simp
      ring
  have hdim : (1 : ℝ≥0∞) ≤ dimH S := by
    have h : (Module.finrank ℝ ℝ : ℝ≥0∞) ≤ dimH S := by
      rw [← Real.dimH_of_nonempty_interior hmem]
      exact hg.lipschitzOnWith.dimH_image_le
    simpa only [Module.finrank_self, Nat.cast_one] using h
  exact hdim.trans (dimH_mono (subset_univ S))

theorem subsingleton_of_dimH_lt_one
    (hsegments : ∀ a b : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (hdim : dimH (univ : Set X) < 1) : Subsingleton X := by
  refine ⟨fun a b => ?_⟩
  by_contra hab
  obtain ⟨f, _, _, _, hd⟩ := hsegments a b
  exact (not_lt_of_ge (one_le_dimH_of_nonconstant_segment hab hd)) hdim

end Metric
