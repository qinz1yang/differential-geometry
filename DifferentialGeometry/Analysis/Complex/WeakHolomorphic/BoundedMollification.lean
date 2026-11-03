module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Integration.Convolution.Approximation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Convolution

namespace DifferentialGeometry.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem weighted_normed_bump_convolution_sub_tendsto_zero
    (G : ℂ → V) (hG : LocallyIntegrable G volume)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ z, ‖G z‖ ≤ B)
    (ρ : ℕ → ContDiffBump (0 : ℂ))
    (hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0))
    {K : ℝ} (hratio : ∀ n, (ρ n).rOut ≤ K * (ρ n).rIn)
    (ψ : ℂ → ℝ) (hψ : Integrable ψ volume) (hψnonneg : ∀ z, 0 ≤ ψ z) :
    (∀ n, Integrable (fun z => ψ z *
      ‖((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) z - G z‖) volume) ∧
    Tendsto (fun n => ∫ z, ψ z *
      ‖((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) z - G z‖)
      atTop (𝓝 0) :=
  DifferentialGeometry.Analysis.tendsto_integral_weight_mul_norm_convolution_sub
    (E := ℂ) (V := V) (μ := volume) G hG hB hbound ρ hρ hratio ψ hψ hψnonneg

end DifferentialGeometry.Analysis
