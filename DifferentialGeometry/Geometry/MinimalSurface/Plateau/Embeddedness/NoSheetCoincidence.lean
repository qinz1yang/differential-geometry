module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.ConformalHarmonicCoincidentGermClosure
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.SheetCoincidenceDisk

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem boundary_fiber_eq_of_bdry_sep {Y : Type*} (f : closedDisk → Y)
    (hbdry : ∀ θ θ' : loopCircle, f (diskBoundary θ) = f (diskBoundary θ') → θ = θ')
    (hsep : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle, f z ≠ f (diskBoundary θ)) :
    ∀ (θ : loopCircle) (z : closedDisk), f z = f (diskBoundary θ) → z = diskBoundary θ := by
  intro θ z hz
  by_cases hlt : ‖(z : ℂ)‖ < 1
  · exact absurd hz (hsep z hlt θ)
  · obtain ⟨θ', rfl⟩ := exists_diskBoundary_eq_of_not_mem_ball z hlt
    rw [hbdry θ' θ hz]

theorem coincidentGermPairs_eq_empty_confHarm [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hdim : Module.finrank ℝ E = 3)
    {f : C(closedDisk, M)} {F : ℂ → M} (hF : SmoothDiskExtension (E := E) f F)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z))
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension f) z)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension f) z = 0)
    (hbdry : ∀ θ θ' : loopCircle, f (diskBoundary θ) = f (diskBoundary θ') → θ = θ')
    (hsep : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle, f z ≠ f (diskBoundary θ)) :
    coincidentGermPairs (f : closedDisk → M) = ∅ := by
  have hboundary := boundary_fiber_eq_of_bdry_sep (f : closedDisk → M) hbdry hsep
  exact coincidentGermPairs_eq_empty_of_isClosed hF hrank ⟨diskBoundary 0, hboundary 0⟩
    (CuspIncompressibility.conformalHarmonic_coincident_germ_pairs_isClosed
      hdim hF hrank hconf hharm hboundary)

theorem no_open_sheet_coincidence [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hdim : Module.finrank ℝ E = 3)
    {f : C(closedDisk, M)} {F : ℂ → M} (hF : SmoothDiskExtension (E := E) f F)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z))
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension f) z)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension f) z = 0)
    (hbdry : ∀ θ θ' : loopCircle, f (diskBoundary θ) = f (diskBoundary θ') → θ = θ')
    (hsep : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle, f z ≠ f (diskBoundary θ)) :
    ¬ ∃ V₁ V₂ : Set ℂ, IsOpen V₁ ∧ IsOpen V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧
      V₁ ⊆ Metric.ball 0 1 ∧ V₂ ⊆ Metric.ball 0 1 ∧
      InjOn (diskExtension f) V₁ ∧ InjOn (diskExtension f) V₂ ∧
      diskExtension f '' V₁ = diskExtension f '' V₂ :=
  no_open_sheet_coincidence_of_coincidentGermPairs_eq_empty
    (coincidentGermPairs_eq_empty_confHarm hdim hF hrank hconf hharm hbdry hsep)

theorem no_open_sheet_inclusion [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hdim : Module.finrank ℝ E = 3)
    {f : C(closedDisk, M)} {F : ℂ → M} (hF : SmoothDiskExtension (E := E) f F)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z))
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension f) z)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension f) z = 0)
    (hbdry : ∀ θ θ' : loopCircle, f (diskBoundary θ) = f (diskBoundary θ') → θ = θ')
    (hsep : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ∀ θ : loopCircle, f z ≠ f (diskBoundary θ)) :
    ¬ ∃ V₁ V₂ : Set ℂ, IsOpen V₁ ∧ IsOpen V₂ ∧ V₁.Nonempty ∧ Disjoint V₁ V₂ ∧
      V₁ ⊆ Metric.ball 0 1 ∧ V₂ ⊆ Metric.ball 0 1 ∧
      InjOn (diskExtension f) V₁ ∧ InjOn (diskExtension f) V₂ ∧
      diskExtension f '' V₁ ⊆ diskExtension f '' V₂ :=
  no_open_sheet_inclusion_of_coincidentGermPairs_eq_empty
    (coincidentGermPairs_eq_empty_confHarm hdim hF hrank hconf hharm hbdry hsep)

end DifferentialGeometry.Geometry
