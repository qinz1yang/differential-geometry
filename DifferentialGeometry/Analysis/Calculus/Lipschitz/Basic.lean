module

public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem exists_lipschitzOn_with_not_lipschitzWith_two :
    ∃ f : ℝ → ℝ, LipschitzOnWith 2 f (Icc (0 : ℝ) 1) ∧ ¬ LipschitzWith 2 f := by
  refine ⟨fun x => x ^ 2, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    have hfact : |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [hfact]
    have hsum : |x + y| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith only [hx.1, hy.1], by linarith only [hx.2, hy.2]⟩
    calc |x - y| * |x + y| ≤ |x - y| * 2 :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = 2 * |x - y| := by ring
  · rw [lipschitzWith_iff_dist_le_mul]
    intro h
    have h3 := h 3 0
    rw [Real.dist_eq, Real.dist_eq] at h3
    norm_num at h3

end DifferentialGeometry.Analysis

namespace LipschitzOnWith

theorem of_abs_sub_le_mul_dist_add_dist
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X × Y → ℝ} {S : Set (X × Y)} {K : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S,
      |f x - f y| ≤ (K : ℝ) * (dist x.1 y.1 + dist x.2 y.2)) :
    LipschitzOnWith (2 * K) f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change |f x - f y| ≤ ((2 * K : ℝ≥0) : ℝ) * dist x y
  rw [NNReal.coe_mul, NNReal.coe_ofNat, Prod.dist_eq]
  calc
    _ ≤ (K : ℝ) * (dist x.1 y.1 + dist x.2 y.2) := h x hx y hy
    _ ≤ (K : ℝ) * (max (dist x.1 y.1) (dist x.2 y.2) +
        max (dist x.1 y.1) (dist x.2 y.2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_max_left _ _) (le_max_right _ _)) K.coe_nonneg
    _ = _ := by ring

end LipschitzOnWith
