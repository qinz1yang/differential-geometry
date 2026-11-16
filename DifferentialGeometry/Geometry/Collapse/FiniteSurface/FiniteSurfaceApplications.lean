module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeModelCore
public import DifferentialGeometry.Analysis.Calculus.Inverse.MonotoneRoot
public import DifferentialGeometry.Analysis.Integration.Measure.OpenPos
public import DifferentialGeometry.Geometry.Metric.L2ProductSegment
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.MetricDistortion
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimGraph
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

theorem not_exists_small_distortion_of_equilateral {X : Type*} [PseudoMetricSpace X]
    {y₁ y₂ y₃ : X} (h₁₂ : dist y₁ y₂ = 1 / 2) (h₁₃ : dist y₁ y₃ = 1 / 2)
    (h₂₃ : dist y₂ y₃ = 1 / 2) :
    ¬ ∃ (q : X → ℝ) (δ : ℝ), δ < 1 / 6 ∧ |dist (q y₁) (q y₂) - dist y₁ y₂| ≤ δ ∧
      |dist (q y₁) (q y₃) - dist y₁ y₃| ≤ δ ∧ |dist (q y₂) (q y₃) - dist y₂ y₃| ≤ δ := by
  rintro ⟨q, δ, hδ, d₁₂, d₁₃, d₂₃⟩
  have hside : (1 / 2 : ℝ) ≤ 3 * δ := by
    apply DifferentialGeometry.Geometry.half_le_three_mul_of_equilateral
      (s := 1 / 2) h₁₂ h₁₃ h₂₃
    · simpa only [h₁₂] using d₁₂
    · simpa only [h₁₃] using d₁₃
    · simpa only [h₂₃] using d₂₃
  linarith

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

theorem eq_vertical_midpoint {Z : Type*} [MetricSpace Z] {t ℓ : ℝ} {z : Z}
    {m : WithLp 2 (ℝ × Z)} (h₁ : dist (WithLp.toLp 2 (t, z)) m = ℓ / 2)
    (h₂ : dist m (WithLp.toLp 2 (t + ℓ, z)) = ℓ / 2) : m = WithLp.toLp 2 (t + ℓ / 2, z) := by
  obtain ⟨hsnd, -, hdist⟩ := DifferentialGeometry.Geometry.vertical_of_dist_add_dist_le (t := t) (ℓ := ℓ) (z := z) (m := m)
    (by linarith)
  rw [← WithLp.toLp_ofLp (p := 2) m]
  congr 1
  exact Prod.ext (show m.fst = t + ℓ / 2 by linarith) hsnd

theorem eq_zero_of_integral_line {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) (hint : Integrable f) (h0 : ∫ x, f x = 0) : f = 0 :=
  DifferentialGeometry.Analysis.eq_zero_of_integral_eq_zero_of_continuous_nonneg volume hf hnn hint h0

end DifferentialGeometry.Geometry.Collapse
