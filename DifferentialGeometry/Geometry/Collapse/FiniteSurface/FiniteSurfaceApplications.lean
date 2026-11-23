module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeModelCore
public import DifferentialGeometry.Analysis.Calculus.Inverse.MonotoneRoot
public import DifferentialGeometry.Analysis.Integration.Measure.OpenPos
public import DifferentialGeometry.Geometry.Metric.L2ProductSegment
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Distortion
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimFibreGraphApplications
public import DifferentialGeometry.Analysis.Real.InterpolationBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import DifferentialGeometry.Geometry.Metric.L2ProductVerticalSegment

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Geometry.Collapse

theorem edgeModelCore_line :
    (∃ W : Set ℝ, IsOpen W ∧ {x : ℝ | x ≤ 9} ⊆ W ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Analysis.edgeModelCore fun x : ℝ => x) W) ∧
    edgeCoreSublevel (fun x : ℝ => x) (fun x : ℝ => x) 4 = Iic 4 := by
  have hFr : ∀ x : ℝ, |x - x| < 1 / 100 := fun x => by simp
  refine ⟨contMDiffOn_edgeModelCore (r := fun x : ℝ => x) continuous_id isOpen_univ
    contMDiff_id.contMDiffOn (fun _ _ _ => mem_univ _) le_rfl hFr, ?_⟩
  rw [edgeCoreSublevel_eq le_rfl hFr ⟨by norm_num, by norm_num⟩]
  rfl

theorem edgeModelCore_abs_isCompact :
    IsCompact (edgeCoreSublevel (fun x : ℝ => dist x 0 / 1) (fun x : ℝ => |x|) 4) ∧
      closedBall (0 : ℝ) ((4 - 1 / 100) * 1) ⊆
        edgeCoreSublevel (fun x : ℝ => dist x 0 / 1) (fun x : ℝ => |x|) 4 := by
  have hFr : ∀ x : ℝ, |(|x|) - dist x 0 / 1| < 1 / 100 := fun x => by simp
  obtain ⟨h₁, h₂, -⟩ := edgeModelCore_dist_isCompact (z₀ := (0 : ℝ)) one_pos continuous_abs le_rfl
    hFr (⟨by norm_num, by norm_num⟩ : (4 : ℝ) ∈ Icc (3 : ℝ) 6)
  exact ⟨h₁, h₂⟩

theorem one_add_cos_metricComparisonAngle_zero_five_nineteen_halves_lt {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 1000) :
    1 + Real.cos (DifferentialGeometry.Geometry.Comparison.Toponogov.metricComparisonAngle
      (0 : ℝ≥0) 5 (19 / 2)) < 300 * δ := by
  refine one_add_cos_metricComparisonAngle_lt (q := fun y : ℝ≥0 => (y : ℝ)) hδ hδ' rfl
    (fun y _ => y.2) (fun y _ y' _ => ?_) ?_ ?_ ?_
  · rw [NNReal.dist_eq, Real.dist_eq, sub_self, abs_zero]; exact hδ.le
  · rw [NNReal.dist_eq]; norm_num
  · rw [NNReal.dist_eq]; norm_num
  · rw [NNReal.dist_eq]; norm_num

theorem root_of_fst {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ T : ℝ × Unit → ℝ, ContinuousOn T (Icc (-1) 1 ×ˢ univ) ∧ T (s, ()) = s := by
  obtain ⟨T, hT, hroot⟩ := DifferentialGeometry.Analysis.exists_continuousOn_unique_root (Z := Unit) (f := Prod.fst) (a := 1) (b := 2)
    (c := 1) continuous_fst (fun _ => strictMono_id.strictMonoOn _) (fun t _ _ => by simp)
    one_pos (by norm_num)
  exact ⟨T, hT, ((hroot s hs ()).2.2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩ rfl).symm⟩

theorem slim_constants_one_inequality :
    Real.sqrt ((9 * (10 ^ 6 * (1 : ℝ)) / 10 + 1 / 100) ^ 2 + (10 ^ 3 * (1 : ℝ)) ^ 2) + 1 <
      91 / 100 * (10 ^ 6 * (1 : ℝ)) := by
  have h := slimChart_constants (Δ := 1) (σ := 1 / 100) (β := 1) le_rfl (by norm_num) le_rfl le_rfl
  exact h.2.2.1

end DifferentialGeometry.Geometry.Collapse
