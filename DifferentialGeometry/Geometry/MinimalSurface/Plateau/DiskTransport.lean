module

public import DifferentialGeometry.Geometry.Measure.Area.AreaBridge
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
public import DifferentialGeometry.Geometry.Measure.Area.Manifold
public import DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskAreaMetricVariation

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space A]

theorem diskJacobian_pullbackMetricCross_ae
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (u : Disk → A) :
    diskJacobian (Diffeomorph.pullbackMetricCross g Φ.symm) u
      =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 1)]
        diskJacobian g (fun z => Φ.symm (u z)) := by
  filter_upwards [ae_disk_interior] with z hz
  have hmem : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  rw [diskJacobian, diskJacobian,
    parametricJacobian_eq_riemannianAreaDensity_of_mem_nhds _ _ hmem,
    parametricJacobian_eq_riemannianAreaDensity_of_mem_nhds _ _ hmem,
    riemannianAreaDensity_pullbackMetricCross_general]
  congr 1
  funext w
  by_cases hw : w ∈ Metric.closedBall (0 : ℂ) 1 <;>
    simp only [DifferentialGeometry.Geometry.Measure.diskExtension, hw, ↓reduceDIte]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A] in
theorem mem_spanningDiskCompetitors_of_diskCompetitor
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : freeLoop Q)
    (v : DiskCompetitor g γ) : v.1.map ∈ spanningDiskCompetitors g γ := by
  rw [spanningDiskCompetitors, Set.mem_ofPred_eq]
  exact ⟨ContinuousMap.ext v.2, v.1.isLipschitz⟩

theorem diskArea_pullbackMetricCross
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [T2Space M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (g : SmoothRiemannianMetric I₂ M₂) (Ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (u : Disk → M₁) :
    diskArea (Diffeomorph.pullbackMetricCross g Ψ) u = diskArea g (fun z => Ψ (u z)) := by
  rw [diskArea_eq_riemannianDiskArea, diskArea_eq_riemannianDiskArea,
    riemannianDiskArea_pullbackMetricCross (I := I₂) (M := M₂)]

end DifferentialGeometry.Geometry
