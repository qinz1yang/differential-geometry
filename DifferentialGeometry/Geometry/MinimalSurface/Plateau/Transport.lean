module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

theorem transported_diskSmoothUpToBoundary_and_weakJordanTrace
    {N Q : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
    (ι : N → Q) (hι : ContMDiff (𝓡 3) (𝓡 3) ∞ ι) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    {u : C(closedDisk, N)} {U : ℂ → N}
    (hu : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {γ₀ : freeLoop N} (hu0 : DiskWeakJordanTrace γ₀ u) {γ₁ : freeLoop Q}
    (hγ : ∀ θ, ι (Φ (γ₀ θ)) = γ₁ θ) {W₀ : Set N} {W₁ : Set Q} (hrange : Set.range u ⊆ W₀)
    (hmaps : MapsTo (fun p => ι (Φ p)) W₀ W₁) (v : C(closedDisk, Q))
    (hv : ∀ z, v z = ι (Φ (u z))) :
    DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧ DiskWeakJordanTrace γ₁ v ∧
      Set.range v ⊆ W₁ := by
  refine ⟨?_, ?_, ?_⟩
  · have hΦu := hu.comp (⟨Φ, Φ.contMDiff.continuous⟩ : C(N, N)) Φ.contMDiff
    have hιΦu := hΦu.comp (⟨ι, hι.continuous⟩ : C(N, Q)) hι
    have hveq : v = (⟨ι, hι.continuous⟩ : C(N, Q)).comp
        ((⟨Φ, Φ.contMDiff.continuous⟩ : C(N, N)).comp u) := by
      ext z
      exact hv z
    rw [hveq]
    exact hιΦu.smoothUpToBoundary
  · obtain ⟨σ, hσ, htr⟩ := hu0
    refine ⟨σ, hσ, ?_⟩
    ext θ
    have h1 : u (diskBoundary θ) = γ₀ (σ θ) := congrArg (fun f : freeLoop N => f θ) htr
    change v (diskBoundary θ) = γ₁ (σ θ)
    rw [hv, h1, hγ]
  · rintro _ ⟨z, rfl⟩
    rw [hv z]
    exact hmaps (hrange ⟨z, rfl⟩)

end DifferentialGeometry.Geometry
