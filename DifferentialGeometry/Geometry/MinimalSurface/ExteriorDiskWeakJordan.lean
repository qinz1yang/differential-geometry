module

public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskMorreyAttainment

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Geometry.MinimalSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

theorem exists_isExteriorSpanningDisk_of_weakJordan {W : Set M} {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) {u : C(closedDisk, M)}
    (hwj : DiskWeakJordanTrace γ u) (hrange : Set.range u ⊆ W)
    (hint : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → u z ∈ interior W)
    (hfront : Set.range γ ⊆ frontier W)
    (hemb : ∃ U : ℂ → M, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U ∧
      Topology.IsEmbedding u ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) U z)) :
    ∃ u' : C(closedDisk, M), isExteriorSpanningDisk W γ u' := by
  obtain ⟨U, hU, hemb', hinj⟩ := hemb
  obtain ⟨σ, ψc, φ, Φ, htrace, hσψ, hΦφ, hbd, -, -⟩ :=
    exists_exactTrace_reparametrization hγ hwj hU hemb' hinj
  have hE : isExteriorSpanningDisk W (γ.comp σ) u :=
    ⟨htrace, fun _ ⟨θ, hθ⟩ => hfront ⟨σ θ, hθ⟩, hemb', hrange, hint, U, hU, hinj⟩
  have hE' := hE.comp_smooth_disk_reparametrization φ ψc Φ hΦφ hbd
  have hγeq : (γ.comp σ).comp ⟨ψc, ψc.continuous⟩ = γ := by
    ext θ
    exact congrArg γ (hσψ θ)
  rw [hγeq] at hE'
  exact ⟨u.comp ⟨φ, φ.continuous⟩, hE'⟩

end DifferentialGeometry.Geometry.MinimalSurface
