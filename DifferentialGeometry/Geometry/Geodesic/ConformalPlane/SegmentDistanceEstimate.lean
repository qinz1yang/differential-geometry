module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Module.Convex
public import DifferentialGeometry.Analysis.Calculus.CurveLength

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Geometry

theorem eventually_slope_lt {Ω : Set ℂ} (hΩ : IsOpen Ω) {lam d : ℂ → ℝ}
    (hlam : ContinuousOn lam Ω)
    (hseg : ∀ x y : ℂ, segment ℝ x y ⊆ Ω →
      d y ≤ d x + ∫ t in (0 : ℝ)..1, Real.sqrt (lam (x + t • (y - x))) * ‖y - x‖)
    {η : ℝ → ℂ} {x : ℝ} {η' : ℂ} (hη : HasDerivAt η η' x) (hx : η x ∈ Ω) {r : ℝ}
    (hr : Real.sqrt (lam (η x)) * ‖η'‖ < r) :
    ∀ᶠ z in 𝓝[>] x, slope (fun t => d (η t)) x z < r := by
  exact DifferentialGeometry.Analysis.eventually_slope_lt_of_segment
    hΩ hlam hseg hη hx hr

theorem le_add_integral_of_segment {Ω : Set ℂ} (hΩ : IsOpen Ω) {lam d : ℂ → ℝ}
    (hlam : ContinuousOn lam Ω) (hd : ContinuousOn d Ω)
    (hseg : ∀ x y : ℂ, segment ℝ x y ⊆ Ω →
      d y ≤ d x + ∫ t in (0 : ℝ)..1, Real.sqrt (lam (x + t • (y - x))) * ‖y - x‖)
    {η : ℝ → ℂ} (hη : ContDiff ℝ 1 η) {a b : ℝ} (hab : a ≤ b)
    (hηΩ : ∀ t ∈ Icc a b, η t ∈ Ω) :
    d (η b) ≤ d (η a) + ∫ t in a..b, Real.sqrt (lam (η t)) * ‖deriv η t‖ := by
  exact DifferentialGeometry.Analysis.le_add_integral_of_segment
    hΩ hlam hd hseg hη hab hηΩ

end DifferentialGeometry.Geometry
