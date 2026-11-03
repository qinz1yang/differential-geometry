module

public import DifferentialGeometry.Geometry.Curvature.DiskCurvatureInequality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem not_exists_const_of_riemannianDiskArea_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)}
    (hA : 0 < riemannianDiskArea g u) : ¬ ∃ c : M, ∀ z : closedDisk, u z = c := by
  rintro ⟨c, hc⟩
  have hu : (u : closedDisk → M) = fun _ => c := funext hc
  rw [hu, riemannianDiskArea_const] at hA
  exact lt_irrefl 0 hA

theorem IsMorreyDisk.two_pi_le_integral_sectionalDensity_add_boundary
    [CompactSpace M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ₀ : freeLoop M} {u : C(closedDisk, M)}
    (hM : IsMorreyDisk g γ₀ u) {U : ℂ → M} (hU : SmoothDiskExtension (E := E) u U)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ) :
    2 * Real.pi ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapSectionalDensity g U z) +
      (∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity g U γ φ θ) :=
  hU.curvature_inequality g (hM.conformal_of_extension_closedBall hU)
    (fun q hq => hM.tension_eq_zero_of_extension hU q hq) hnon hγ hi hφ hm htrace

theorem IsMorreyDisk.two_pi_le_integral_sectionalDensity_add_boundary_of_area_pos
    [CompactSpace M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ₀ : freeLoop M} {u : C(closedDisk, M)}
    (hM : IsMorreyDisk g γ₀ u) {U : ℂ → M} (hU : SmoothDiskExtension (E := E) u U)
    (hA : 0 < riemannianDiskArea g u)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ) :
    2 * Real.pi ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapSectionalDensity g U z) +
      (∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity g U γ φ θ) :=
  hM.two_pi_le_integral_sectionalDensity_add_boundary hU
    (not_exists_const_of_riemannianDiskArea_pos g hA) hγ hi hφ hm htrace

end DifferentialGeometry.Geometry
