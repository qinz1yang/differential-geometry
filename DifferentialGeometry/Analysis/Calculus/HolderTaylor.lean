module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem norm_taylor_remainder_le_of_holderOnWith_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {C α : ℝ≥0}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hDf : HolderOnWith C α (fderiv ℝ f) s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + (α : ℝ)) := by
  by_cases hxy : y = x
  · subst y
    simp only [sub_self, map_zero, norm_zero]
    positivity
  have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤
        C * ‖y - x‖ ^ (α : ℝ) := by
    intro z hz
    have hz' : z ∈ s := hs.segment_subset hx hy hz
    have hdist : dist z x ≤ ‖y - x‖ := by
      simpa only [dist_eq_norm] using norm_sub_le_of_mem_segment hz
    simpa only [dist_eq_norm] using hDf.dist_le_of_le hz' hx hdist
  have hmean := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (s := segment ℝ x y) (x := x) (y := y) (f := f)
    (C := (C : ℝ) * ‖y - x‖ ^ (α : ℝ))
    (φ := fderiv ℝ f x) (fun z hz => hf z (hs.segment_subset hx hy hz)) hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤
        ((C : ℝ) * ‖y - x‖ ^ (α : ℝ)) * ‖y - x‖ := hmean
    _ = C * ‖y - x‖ ^ (1 + (α : ℝ)) := by
      rw [add_comm, Real.rpow_add hnorm, Real.rpow_one]
      ring

end DifferentialGeometry.Analysis.Calculus
