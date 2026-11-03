module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory

namespace DifferentialGeometry.Analysis

theorem norm_sq_integral_le_integral_norm_sq {α H : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {f : α → H} (hf : Integrable f μ)
    (hfsq : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hnorm : Integrable (fun x => ‖f x‖) μ := hf.norm
  have hbase : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  have hsquare : (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (fun t : ℝ => t ^ 2) :=
      Even.convexOn_pow (by decide)
    have h := hconv.map_integral_le (f := fun x => ‖f x‖) (g := fun t : ℝ => t ^ 2)
      (by fun_prop) isClosed_univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
      hnorm hfsq
    simpa only [Function.comp_def] using h
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg (fun x => norm_nonneg _)
  have hsquares : ‖∫ x, f x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x‖ ∂μ) ^ 2 := by
    nlinarith only [hbase, hnonneg, norm_nonneg (∫ x, f x ∂μ)]
  exact hsquares.trans hsquare

end DifferentialGeometry.Analysis
