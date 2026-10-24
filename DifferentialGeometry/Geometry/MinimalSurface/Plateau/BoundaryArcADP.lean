import DifferentialGeometry.Geometry.MinimalSurface.Plateau.AngleTrace
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskBoundaryMetric
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskExtension
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BoundarySmoothness
import DifferentialGeometry.Geometry.MinimalSurface.Regularity.BoundaryArc

set_option autoImplicit false
noncomputable section

open Manifold Set Metric Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem morrey_disk_closed_extension_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Γ : freeLoop M}
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u) :
    ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U ∧ ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w := by
  obtain ⟨σ, -, htr⟩ := hu.trace
  obtain ⟨U, hU⟩ := exists_smooth_extension_of_conformal_harmonic_disk g hΓ u hu.smoothInterior
    hu.conformal hu.harmonic σ htr
  exact ⟨U, hU, hU.lipschitz g⟩

theorem morrey_disk_regular_boundary_arc
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Γ : freeLoop M}
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u)
    {U : ℂ → M} (hU : SmoothDiskExtension (E := E) u U) :
    ∃ (z₀ : ℂ) (δ : ℝ), ‖z₀‖ = 1 ∧ 0 < δ ∧
      ∀ z ∈ Metric.ball z₀ δ ∩ Metric.closedBall 0 1,
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) := by
  exact exists_regular_boundary_arc_of_isMorreyDisk hΓ hu hU

theorem morrey_disk_closed_extension_regular_arc
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Γ : freeLoop M}
    (hΓ : IsSmoothEmbeddedLoop (E := E) Γ) {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u) :
    ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U ∧
      (∃ L : ℝ≥0, ∀ z w : closedDisk,
        riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) ∧
      ∃ (z₀ : ℂ) (δ : ℝ), ‖z₀‖ = 1 ∧ 0 < δ ∧
        ∀ z ∈ Metric.ball z₀ δ ∩ Metric.closedBall 0 1,
          Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) := by
  obtain ⟨U, hU, hL⟩ := morrey_disk_closed_extension_lipschitz g hΓ hu
  exact ⟨U, hU, hL, morrey_disk_regular_boundary_arc hΓ hu hU⟩

end DifferentialGeometry.Geometry
