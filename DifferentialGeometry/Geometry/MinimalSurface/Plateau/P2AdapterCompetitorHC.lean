import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation
import DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import DifferentialGeometry.Topology.Manifold.Embedding.CompactRetraction

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem exists_smoothDiskExtension_diskTrace_of_continuous {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M)) (hq : diskTrace q = γ) {W : Set M} (hW : IsOpen W)
    (hqW : range q ⊆ W) :
    ∃ (v : C(closedDisk, M)) (V : ℂ → M),
      SmoothDiskExtension (E := E) v V ∧ diskTrace v = γ ∧ range v ⊆ W := by
  exact DifferentialGeometry.Geometry.exists_smoothDiskExtension_diskTrace_of_continuous
    hγ q hq hW hqW

theorem spanningDiskCompetitors_nonempty_of_filling
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (hfill : ∃ q : C(closedDisk, M), diskTrace q = γ) :
    (spanningDiskCompetitors g γ).Nonempty := by
  obtain ⟨q, hq⟩ := hfill
  obtain ⟨v, V, hV, hvtr, -⟩ :=
    DifferentialGeometry.Geometry.exists_smoothDiskExtension_diskTrace_of_continuous
      hγ q hq isOpen_univ (subset_univ _)
  exact ⟨v, hvtr, hV.lipschitz g⟩

end DifferentialGeometry.RicciFlow.LongTime
