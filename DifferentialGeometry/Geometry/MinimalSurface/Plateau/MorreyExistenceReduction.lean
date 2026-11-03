module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Analysis.InnerProductSpace.AreaEnergy

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianAreaDensity_le_diskMapEnergyDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) :
    riemannianAreaDensity g U z ≤ diskMapEnergyDensity g U z := by
  let core : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) (U z)) :=
    g.toRiemannianMetric.toCore (U z)
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) (U z)) := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) (U z)) := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ v w : TangentSpace 𝓘(ℝ, E) (U z),
      inner ℝ v w = g.inner (U z) v w := fun v w => rfl
  have hnorm : ∀ v : TangentSpace 𝓘(ℝ, E) (U z),
      ‖v‖ ^ 2 = g.inner (U z) v v := by
    intro v
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)]
    rfl
  have h := areaElement_le_energyDensity (V := TangentSpace 𝓘(ℝ, E) (U z))
    (v := diskMapPartial U z (1 : ℂ)) (w := diskMapPartial U z Complex.I)
  simpa only [riemannianAreaDensity, tangentTwoJacobian, diskMapEnergyDensity, diskMapPartial, hinner, hnorm] using h

theorem diskMapEnergyDensity_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (z : ℂ) : 0 ≤ diskMapEnergyDensity g U z :=
  (riemannianAreaDensity_nonneg g U z).trans (riemannianAreaDensity_le_diskMapEnergyDensity g U z)

theorem riemannianAreaDensity_eq_diskMapEnergyDensity_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) :
    riemannianAreaDensity g U z = diskMapEnergyDensity g U z ↔ DiskMapConformalAt g U z := by
  let core : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) (U z)) :=
    g.toRiemannianMetric.toCore (U z)
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) (U z)) := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) (U z)) := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ v w : TangentSpace 𝓘(ℝ, E) (U z),
      inner ℝ v w = g.inner (U z) v w := fun v w => rfl
  have hnorm : ∀ v : TangentSpace 𝓘(ℝ, E) (U z),
      ‖v‖ ^ 2 = g.inner (U z) v v := by
    intro v
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)]
    rfl
  have hnorm_iff : ∀ v w : TangentSpace 𝓘(ℝ, E) (U z),
      ‖v‖ = ‖w‖ ↔ g.inner (U z) v v = g.inner (U z) w w := by
    intro v w
    rw [← sq_eq_sq₀ (norm_nonneg v) (norm_nonneg w), hnorm v, hnorm w]
  have h := areaElement_eq_energyDensity_iff (V := TangentSpace 𝓘(ℝ, E) (U z))
    (v := diskMapPartial U z (1 : ℂ)) (w := diskMapPartial U z Complex.I)
  simpa only [riemannianAreaDensity, tangentTwoJacobian, diskMapEnergyDensity, diskMapPartial,
    DiskMapConformalAt, hinner, hnorm, hnorm_iff] using h

theorem riemannianAreaDensity_lt_diskMapEnergyDensity_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) :
    riemannianAreaDensity g U z < diskMapEnergyDensity g U z ↔ ¬ DiskMapConformalAt g U z := by
  have hle := riemannianAreaDensity_le_diskMapEnergyDensity g U z
  constructor
  · intro h hconf
    exact (ne_of_lt h) ((riemannianAreaDensity_eq_diskMapEnergyDensity_iff g U z).mpr hconf)
  · intro h
    exact lt_of_le_of_ne hle fun heq =>
      h ((riemannianAreaDensity_eq_diskMapEnergyDensity_iff g U z).mp heq)

theorem riemannianDiskArea_le_integral_diskMapEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (harea : IntegrableOn (riemannianAreaDensity g (diskExtension u)) (Metric.closedBall (0 : ℂ) 1))
    (henergy : IntegrableOn (diskMapEnergyDensity g (diskExtension u))
      (Metric.closedBall (0 : ℂ) 1)) :
    riemannianDiskArea g u ≤
      ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z := by
  rw [riemannianDiskArea, riemannianArea]
  exact setIntegral_mono_on harea henergy measurableSet_closedBall
    (fun z _ => riemannianAreaDensity_le_diskMapEnergyDensity g (diskExtension u) z)

variable [FiniteDimensional ℝ E] in
theorem IsMorreyDisk.riemannianDiskArea_eq_integral_diskMapEnergyDensity
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (h : IsMorreyDisk g γ u) :
    riemannianDiskArea g u =
      ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z :=
  riemannianDiskArea_eq_energy_of_conformal g u h.conformal

end DifferentialGeometry.Geometry
