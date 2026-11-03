module

public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section

open Set Filter

open scoped Topology

namespace DifferentialGeometry.Analysis

theorem zero_germ_of_closure_interior_zero_set
    {v : ℂ → ℝ}
    (halt : (∀ᶠ z in 𝓝 (0 : ℂ), v z = 0) ∨
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball (0 : ℂ) ρ,
        z ≠ 0 → fderiv ℝ v z ≠ 0)
    (hcl : (0 : ℂ) ∈ closure (interior (v ⁻¹' ({0} : Set ℝ)))) :
    ∀ᶠ z in 𝓝 (0 : ℂ), v z = 0 := by
  rcases halt with hzero | ⟨ρ, hρ, hregular⟩
  · exact hzero
  · obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hcl ρ hρ
    have hzero : v =ᶠ[𝓝 z] fun _ => (0 : ℝ) := mem_interior_iff_mem_nhds.mp hz
    by_cases hz0 : z = 0
    · exact hz0 ▸ hzero
    · have hdz : fderiv ℝ v z = 0 := by
        simpa only [fderiv_const_apply] using hzero.fderiv_eq (𝕜 := ℝ)
      exact (hregular z (Metric.mem_ball.mpr (by simpa only [dist_comm] using hdist)) hz0 hdz).elim

end DifferentialGeometry.Analysis
