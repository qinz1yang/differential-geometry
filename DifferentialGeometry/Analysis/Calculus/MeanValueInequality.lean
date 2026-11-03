module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open MeasureTheory intervalIntegral
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem sq_slope_le_integral_sq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {x v : E} :
    (f (x + v) - f x) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖(fderiv ℝ f (x + t • v)) v‖ ^ 2 := by
  set φ : ℝ → ℝ := fun t => (fderiv ℝ f (x + t • v)) v with hφ_def
  have hdir : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := by
    intro t
    have h_smul : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (𝕜 := ℝ) t) v
    simpa using h_smul.const_add x
  have hcomp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • v)) (φ t) t := by
    intro t
    have hf_at : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
      (hf.differentiable_one (x + t • v)).hasFDerivAt
    simpa [φ, Function.comp_def] using hf_at.comp_hasDerivAt t (hdir t)
  have hφ_cont : Continuous φ := by
    have hfd : Continuous (fun y : E => fderiv ℝ f y) := hf.continuous_fderiv one_ne_zero
    have hγ : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hfd.comp hγ).clm_apply continuous_const
  have hφ_int : IntervalIntegrable φ volume 0 1 := hφ_cont.intervalIntegrable 0 1
  have hFTC : ∫ t in (0 : ℝ)..1, φ t = f (x + v) - f x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => f (x + s • v)) (f' := φ) (a := 0) (b := 1)
      (fun t _ => hcomp t) hφ_int
    simpa using h
  have hμprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [Real.volume_Ioc]
  have hsq_convex : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := by
    refine Even.convexOn_pow (n := 2) ?_
    exact ⟨1, by ring⟩
  have hcont_on : ContinuousOn (fun t : ℝ => t ^ 2) Set.univ :=
    (continuous_pow 2).continuousOn
  have hφ_int' : Integrable φ ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    hφ_cont.integrableOn_Ioc (a := 0) (b := 1)
  have hφ2_int : Integrable (fun t : ℝ => φ t ^ 2)
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    (hφ_cont.pow 2).integrableOn_Ioc (a := 0) (b := 1)
  have hmem : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)),
      φ t ∈ (Set.univ : Set ℝ) :=
    Filter.Eventually.of_forall (fun t => Set.mem_univ _)
  have hJensen : (∫ t in Set.Ioc (0 : ℝ) 1, φ t) ^ 2 ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, (φ t) ^ 2 :=
    hsq_convex.map_integral_le hcont_on isClosed_univ hmem hφ_int' hφ2_int
  have hIoc : (∫ t in Set.Ioc (0 : ℝ) 1, φ t) = ∫ t in (0 : ℝ)..1, φ t :=
    (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hIoc2 : (∫ t in Set.Ioc (0 : ℝ) 1, (φ t) ^ 2) =
      ∫ t in (0 : ℝ)..1, (φ t) ^ 2 :=
    (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  calc (f (x + v) - f x) ^ 2 = (∫ t in (0 : ℝ)..1, φ t) ^ 2 := by rw [hFTC]
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, φ t) ^ 2 := by rw [hIoc]
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (φ t) ^ 2 := hJensen
    _ = ∫ t in (0 : ℝ)..1, (φ t) ^ 2 := hIoc2
    _ = ∫ t in (0 : ℝ)..1, ‖(fderiv ℝ f (x + t • v)) v‖ ^ 2 := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        simp [φ, Real.norm_eq_abs, sq_abs]

end DifferentialGeometry.Analysis.Calculus
