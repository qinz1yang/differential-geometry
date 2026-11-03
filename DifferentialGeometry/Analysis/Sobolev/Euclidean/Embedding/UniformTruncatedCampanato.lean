module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.TruncatedCampanato

@[expose] public section

section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : E) 1

theorem exists_uniform_holder_bound_of_truncated_variance_bound
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : R₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E → F,
      MemLp v 2 (volume.restrict D) → ContinuousOn v D →
      (∀ x ∈ closedBall (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ R₀ →
        (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
          V * r ^ (2 + 2 * α)) →
      ∀ x ∈ D, ∀ y ∈ D, dist x y < R₀ / 2 →
        ‖v x - v y‖ ≤ C * (dist x y) ^ α := by
  simpa only [Nat.cast_ofNat] using
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_uniform_holder_bound_of_truncated_variance
      (d := 2) (F := F) hV hα hR₀

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_uniform_holder_bound_of_truncated_weak_gradient_power
    {A p δ : ℝ} (hA : 0 ≤ A) (hp : 0 < p) (hδ : δ ≤ 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ f : Plane → ℝ,
      ∀ hw : DeGiorgi.MemW1pWitness 2 f (ball (0 : Plane) 1),
      ContinuousOn f (ball (0 : Plane) 1) →
      (∀ x ∈ closedBall (0 : Plane) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        (∫ y in ball (0 : Plane) 1 ∩ ball x s, ‖hw.weakGrad y‖ ^ 2) ≤ A * s ^ p) →
      ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, dist x y < δ / 2 →
        |f x - f y| ≤ H * (dist x y) ^ (p / 2) := by
  obtain ⟨H, hH, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_holder_bound_of_truncated_variance_bound
    (F := ℝ) (V := 16 * A) (α := p / 2) (R₀ := δ) (by positivity) (half_pos hp) hδ
  refine ⟨H, hH, ?_⟩
  intro f hw hfc hgrad x hx y hy hxy
  have hvar : ∀ c ∈ closedBall (0 : Plane) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
      (∫ z in ball (0 : Plane) 1 ∩ ball c s,
        ‖f z - ⨍ w in ball (0 : Plane) 1 ∩ ball c s, f w‖ ^ 2) ≤
        (16 * A) * s ^ (2 + 2 * (p / 2)) := by
    intro c hc s hs hsδ
    have hdiam : ∀ x ∈ ball (0 : Plane) 1 ∩ ball c s,
        ∀ y ∈ ball (0 : Plane) 1 ∩ ball c s, ‖x - y‖ ≤ 2 * s := by
      intro x hx y hy
      have hh := dist_triangle x c y
      rw [dist_comm c y] at hh
      rw [← dist_eq_norm]
      exact hh.trans (by linarith [mem_ball.mp hx.2, mem_ball.mp hy.2])
    have hP := integral_sub_average_sq_le_of_convex_subset_unitBall
      (isOpen_ball.inter isOpen_ball).measurableSet
      ((convex_ball (0 : Plane) 1).inter (convex_ball c s)) inter_subset_left hw hdiam
    have hg := hgrad c hc s hs hsδ
    have hcoeff : (2 : ℝ) ^ 2 * (2 * s) ^ 2 = 16 * s ^ 2 := by ring
    rw [hcoeff] at hP
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ 16 * s ^ 2 * ∫ z in ball (0 : Plane) 1 ∩ ball c s, ‖hw.weakGrad z‖ ^ 2 := hP
      _ ≤ 16 * s ^ 2 * (A * s ^ p) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by
        rw [show 2 + 2 * (p / 2) = 2 + p by ring, Real.rpow_add hs, Real.rpow_two]
        ring
  simpa only [Real.norm_eq_abs] using hbound f hw.memLp hfc hvar x hx y hy hxy

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
