module

public import DifferentialGeometry.Geometry.Measure.Area.SmoothDensity

@[expose] public section

noncomputable section

open Set Filter DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [T3Space M]

theorem exists_smoothDisk_tendsto_area
    (g : SmoothRiemannianMetric (modelWithCornersSelf ℝ E) M) {γ : freeLoop M}
    (hγ : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ∞
      (fun t : ℝ => γ (t : loopCircle)))
    {v : C(closedDisk, M)} (hv : v ∈ spanningDiskCompetitors g γ) :
    ∃ vj : ℕ → C(closedDisk, M),
      (∀ j, DiskSmoothUpToBoundary (E := E) (vj j) ∧ diskTrace (vj j) = γ) ∧
      Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (nhds (riemannianDiskArea g v)) := by
  obtain ⟨vj, Uj, h, ht⟩ :=
    exists_smooth_disk_approximation_preserving_trace_area (E := E) g hγ hv
  exact ⟨vj, fun j => ⟨(h j).1.smoothUpToBoundary, (h j).2⟩, ht⟩

end DifferentialGeometry.Geometry
