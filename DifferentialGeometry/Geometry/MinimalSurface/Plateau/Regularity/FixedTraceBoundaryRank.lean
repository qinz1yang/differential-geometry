import DifferentialGeometry.Geometry.MinimalSurface.Plateau.AngleTrace
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskBoundaryMetric
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothTraceLift

set_option autoImplicit false

noncomputable section

open Manifold Set Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem SmoothDiskExtension.exists_regular_signed_trace_lift
    {γ : freeLoop M} {u : C(closedDisk, M)} {U : ℂ → M}
    (hU : SmoothDiskExtension (E := E) u U) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    {σ : C(loopCircle, loopCircle)} (hσ : IsWeaklyMonotoneOnce σ)
    (htrace : diskTrace u = γ.comp σ)
    (hrank : ∀ z ∈ sphere (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) ∧
      ((Monotone ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧ ∀ t, 0 < deriv ψ t) ∨
       (Antitone ψ ∧ (∀ t, ψ (t + 1) = ψ t - 1) ∧ ∀ t, deriv ψ t < 0)) := by
  have hσ' : IsWeaklyMonotoneOnce σ := hσ
  obtain ⟨ψ, hψc, hlift, _⟩ := hσ
  have hψ : ContDiff ℝ ∞ ψ :=
    hγ.contDiff_weakTraceLift hU.smoothUpToBoundary htrace hψc hlift
  obtain ⟨hderne, hsign'⟩ :=
    SmoothDiskExtension.deriv_ne_zero_of_boundary_rank hU hγ hσ' htrace hrank hψ hlift
  refine ⟨ψ, hψ, hlift, ?_⟩
  rcases hsign' with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · exact Or.inl ⟨hm.monotone, hp, fun t =>
      lt_of_le_of_ne hm.monotone.deriv_nonneg (hderne t).symm⟩
  · exact Or.inr ⟨hm.antitone, hp, fun t =>
      lt_of_le_of_ne hm.antitone.deriv_nonpos (hderne t)⟩

end DifferentialGeometry.Geometry
