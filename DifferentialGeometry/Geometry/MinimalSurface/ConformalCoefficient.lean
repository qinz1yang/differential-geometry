module

public import DifferentialGeometry.Geometry.Metric.ZeroDerivative
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem eq_of_conformalCoefficient_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 U Ω)
    (hconf : ∀ z ∈ Ω, DiskMapConformalAt g U z)
    (hzero : ∀ z ∈ Ω, diskMapConformalCoefficient g U z = 0) :
    ∃ c : M, EqOn U (fun _ => c) Ω := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨U z₀, ?_⟩
    intro z hz
    exact eq_of_mfderiv_eq_zero_on_convex g hΩ hU (Subset.refl Ω) hconv
      (fun w hw => (hconf w hw).coefficient_eq_zero_iff.mp (hzero w hw)) hz hz₀
  · refine ⟨U 0, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim

end DifferentialGeometry.Geometry
