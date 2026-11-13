module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CuspMeridianLoop
public import DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors
public import DifferentialGeometry.Geometry.Measure.Area.SpanningComponent
public import DifferentialGeometry.Geometry.Metric.LoopLipschitz
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u
open DifferentialGeometry.RicciFlow.LongTime

theorem spanningDiskCompetitors_nonempty_of_smooth_filling {P : OrientedThreeStage.{u}}
    (h : P.Metric) {γ : freeLoop P.Carrier}
    (hs : ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ (fun t : ℝ => γ (t : loopCircle)))
    (hfill : ∃ u : C(closedDisk, P.Carrier), diskTrace u = γ) :
    (spanningDiskCompetitors h γ).Nonempty := by
  obtain ⟨u, hu⟩ := hfill
  obtain ⟨L, hL⟩ := exists_riemannian_lipschitz_freeLoop_of_contMDiff h (hs.of_le (by simp))
  exact spanningDiskCompetitors_nonempty_of_compact h hL (hu ▸ diskTrace_nullhomotopic u)

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.spanningDiskCompetitors_nonempty
    (M : PrescribedCuspMeridianTop cores) (t : ℝ) (ht : M.exterior.start ≤ t) :
    (spanningDiskCompetitors (postMetric F.observation t) (M.transported t ht)).Nonempty := by
  obtain ⟨u, hu, -⟩ := M.fills t ht
  exact spanningDiskCompetitors_nonempty_of_smooth_filling _
    (M.transported_isSmoothEmbeddedLoop t ht).smooth ⟨u, hu⟩

end DifferentialGeometry.RicciFlow.LongTime
