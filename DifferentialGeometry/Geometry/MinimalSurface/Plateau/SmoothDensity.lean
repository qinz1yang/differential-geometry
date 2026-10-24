import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation
import DifferentialGeometry.Geometry.Measure.Area.Convergence
import DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import DifferentialGeometry.Geometry.Measure.Area.SmoothDensity
import DifferentialGeometry.Geometry.MinimalSurface.Approximation

noncomputable section

open Set Filter MeasureTheory Manifold Bundle Metric
open scoped ContDiff Topology NNReal ENNReal Manifold Bundle

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem exists_smooth_spanning_disks_smooth_extension_tendsto_area [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {v : C(closedDisk, M)} (hv : v ∈ spanningDiskCompetitors g γ) :
    ∃ (vj : ℕ → C(closedDisk, M)) (Uj : ℕ → ℂ → M),
      (∀ j, SmoothDiskExtension (E := E) (vj j) (Uj j) ∧ diskTrace (vj j) = γ) ∧
      Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v)) := by
  exact exists_smooth_disk_approximation_preserving_trace_area (E := E) g hγ hv

theorem exists_smooth_spanning_disks_tendsto_area [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {v : C(closedDisk, M)} (hv : v ∈ spanningDiskCompetitors g γ) :
    ∃ vj : ℕ → C(closedDisk, M),
      (∀ j, DiskSmoothUpToBoundary (E := E) (vj j) ∧ diskTrace (vj j) = γ) ∧
      Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v)) := by
  exact exists_smoothDisk_tendsto_area (E := E) g hγ hv

end DifferentialGeometry.Geometry
