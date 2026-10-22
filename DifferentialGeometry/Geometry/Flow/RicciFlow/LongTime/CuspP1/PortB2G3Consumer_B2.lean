import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BranchExclusion
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ImmersionSmoothInterior
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ReplacementFoldArc
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.CriticalValues
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.SeamProjection
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.ProfileAlternateConfinement
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.RegularValueSourceConnected
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.ForwardPhaseSeamChartConsumer

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory Metric DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

theorem restriction_pair_critical_values_locally_finite_B2
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u)
    (QOriginal : ℂ → M) (hQOriginal : SmoothDiskExtension (E := E) u QOriginal)
    (a : ℂ) (r : ℝ) (hr : 0 < r) (hinside : ‖a‖ + r < 1)
    (hloop : IsSmoothEmbeddedLoop (E := E) (diskTrace (affineSubdisk u a r)))
    (qAlt : C(closedDisk, M))
    (hqAlt : IsMorreyDisk g (diskTrace (affineSubdisk u a r)) qAlt)
    {y : M} (hy : y ∉ Set.range (diskTrace (affineSubdisk u a r))) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ V ⊆ (Set.range (diskTrace (affineSubdisk u a r)))ᶜ ∧
      ((diskInteriorCriticalValues (E := E) (affineSubdisk u a r) ∪
        diskInteriorCriticalValues (E := E) qAlt) ∩ V).Finite :=
  (IMS03Embeddedness.ConsumerAudit.actual_proper_restriction_pair_critical_values_away_trace
    hu QOriginal hQOriginal a r hr hinside hloop qAlt hqAlt).2 y hy

theorem pullback_area_iff_B2
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {g : SmoothRiemannianMetric 𝓘(ℝ, F) N} {p : M → N}
    (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x))
    {u v : C(closedDisk, M)} (hu : DiskSmoothInterior (E := E) u)
    (hv : DiskSmoothInterior (E := E) v) :
    riemannianDiskArea (g.pullback p hp himm) u = riemannianDiskArea (g.pullback p hp himm) v ↔
      riemannianDiskArea g (p ∘ u) = riemannianDiskArea g (p ∘ v) := by
  rw [riemannianDiskArea_pullback_immersion_of_smoothInterior g p hp himm u hu,
    riemannianDiskArea_pullback_immersion_of_smoothInterior g p hp himm v hv]

end DifferentialGeometry.RicciFlow.LongTime
