module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology ContDiff

namespace DifferentialGeometry
namespace Analysis

theorem contDiffAt_of_eventually_eq_zero_of_partialFDeriv_isInvertible
    {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : P × X → Y} {p0 : P} {x0 : X} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiffAt ℝ n f (p0, x0)) (hzero : f (p0, x0) = 0)
    (hinv : (fderiv ℝ f (p0, x0) ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible)
    {φ : P → X} (hφ0 : φ p0 = x0) (hcont : ContinuousAt φ p0)
    (hsolve : ∀ᶠ p in 𝓝 p0, f (p, φ p) = 0) : ContDiffAt ℝ n φ p0 := by
  let ψ := hf.implicitFunction hn hinv
  have hψ : ContDiffAt ℝ n ψ p0 := hf.contDiffAt_implicitFunction hn hinv
  have hbranch : φ =ᶠ[𝓝 p0] ψ := by
    have htend : Tendsto (fun p : P => (p, φ p)) (𝓝 p0) (𝓝 (p0, x0)) := by
      simpa [hφ0] using (Filter.tendsto_id.prodMk_nhds hcont)
    filter_upwards [htend.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hinv),
      hsolve] with p hp hfp
    exact ((hp.mp (by rw [hfp, hzero])).symm)
  exact hψ.congr_of_eventuallyEq hbranch

end Analysis
end DifferentialGeometry
