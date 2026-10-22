import DifferentialGeometry.Geometry.Curvature.IntegralNegTraceRicci_GB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem AnalyticSurgeryProfile.integral_neg_trace_ricci_le_postMetric_GB
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (H : AnalyticSurgeryProfile F δ) {t : ℝ} (ht : 0 ≤ t)
    {uD : C(closedDisk, (postStage F.observation t).Carrier)}
    {U : ℂ → (postStage F.observation t).Carrier}
    (hu : SmoothDiskExtension (E := ThreeSpace) uD U)
    (hconf : ∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (postMetric F.observation t) U q)
    (hharm : ∀ q ∈ Metric.ball (0 : ℂ) 1, diskMapTension (postMetric F.observation t) U q = 0)
    (hnon : ¬ ∃ c : (postStage F.observation t).Carrier, ∀ z : closedDisk, uD z = c)
    {γ : ℝ → (postStage F.observation t).Carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ThreeSpace) ∞ γ)
    (hi : ∀ s, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ThreeSpace) γ s (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
        -(ricciTensor (I := 𝓘(ℝ, ThreeSpace)) (postMetric F.observation t) (U z)
            (diskMapPartial U z 1) (diskMapPartial U z 1) +
          ricciTensor (I := 𝓘(ℝ, ThreeSpace)) (postMetric F.observation t) (U z)
            (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I))) ≤
      3 * riemannianDiskArea (postMetric F.observation t) uD / (4 * (t + H.scalarShift)) -
        2 * Real.pi +
        ∫ θ in -Real.pi..Real.pi,
          diskMapTraceBoundaryDensity (postMetric F.observation t) U γ φ θ :=
  integral_neg_trace_ricci_le_scalarShift_GB (postMetric F.observation t)
    (by simp) hu hconf hharm hnon hγ hi hφ hm htrace
    (fun z _ => H.scalar_lower t ht (U z))

section MetricTermAlignment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

end MetricTermAlignment

end DifferentialGeometry.RicciFlow.LongTime
