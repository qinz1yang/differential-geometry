module

public import DifferentialGeometry.Geometry.Curvature.GaussBonnetMorrey

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem IsMorreyDisk.neg_integral_sectionalDensity_le
    [CompactSpace M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ₀ : freeLoop M} {u : C(closedDisk, M)}
    (hM : IsMorreyDisk g γ₀ u) {U : ℂ → M} (hU : SmoothDiskExtension (E := E) u U)
    (hA : 0 < riemannianDiskArea g u)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ) :
    -(∫ z in Metric.closedBall (0 : ℂ) 1, diskMapSectionalDensity g U z) ≤
      -(2 * Real.pi) + ∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity g U γ φ θ := by
  have h := hM.two_pi_le_integral_sectionalDensity_add_boundary_of_area_pos hU hA hγ hi hφ hm
    htrace
  linarith

end DifferentialGeometry.Geometry
