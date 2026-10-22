import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterImportedDefs
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Existence
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ProfileConfinement

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

section ProfileConfinement
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem IsMorreyDisk.profile_confinement_P2A_HC2
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : ℝ) (ha : 0 < a)
    (ρ : M → ℝ) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : ∀ x, ρ x < a)
    (hbase : ∀ x : M, 0 < ρ x → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      0 ≤ hessFun g ρ x v v)
    (hcontact : ∀ x : M, ρ x = 0 → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      v ≠ 0 → 0 < hessFun g ρ x v v)
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk (profileMetric_P2A g a ha ρ hρ hρa) γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hboundary : ∀ θ : loopCircle, ρ (γ θ) ≤ 0) :
    (∀ z : closedDisk, ρ (u z) ≤ 0) ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ (u z) < 0) ∧
      ∀ z : closedDisk, ∀ᶠ y in 𝓝 (u z),
        (profileMetric_P2A g a ha ρ hρ hρa).inner y = g.inner y ∧
          barrier_P2A a (ρ y) = ρ y :=
  DifferentialGeometry.Geometry.IsMorreyDisk.profile_confinement
    g a ha ρ hρ hρa hbase hcontact hu hγ hboundary

theorem IsMorreyDisk.range_le_of_profile_P2A_HC2
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : ℝ) (ha : 0 < a)
    (ρ : M → ℝ) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : ∀ x, ρ x < a)
    (hbase : ∀ x : M, 0 < ρ x → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      0 ≤ hessFun g ρ x v v)
    (hcontact : ∀ x : M, ρ x = 0 → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      v ≠ 0 → 0 < hessFun g ρ x v v)
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk (profileMetric_P2A g a ha ρ hρ hρa) γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hboundary : ∀ θ : loopCircle, ρ (γ θ) ≤ 0) :
    range u ⊆ {x | ρ x ≤ 0} := by
  rintro _ ⟨z, rfl⟩
  exact (IsMorreyDisk.profile_confinement_P2A_HC2 g a ha ρ hρ hρa hbase hcontact hu hγ
    hboundary).1 z

end ProfileConfinement

end DifferentialGeometry.RicciFlow.LongTime
