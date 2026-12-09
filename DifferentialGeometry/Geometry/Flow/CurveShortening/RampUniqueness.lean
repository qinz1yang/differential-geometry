module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampContinuation
public import DifferentialGeometry.Topology.Connected.LocalContinuation

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem continuousOn_map {J : Set ℝ} {c : ProductCurve M} (hc : c.SmoothOn (I := I) J)
    (z : Surgery.Topology.Circle) : ContinuousOn (fun t : ℝ => c.map z t) J := by
  obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
  rw [← hx]
  have hmap : (fun t : ℝ => c.map (x : Surgery.Topology.Circle) t) =
      fun t : ℝ => (c.projection.lift x t, (c.y x t : Surgery.Topology.Circle)) := by
    funext t
    exact Prod.ext rfl (c.lift_eq x t).symm
  rw [hmap]
  refine ((CurveMap.time_slice_contMDiffOn c.projection J hc.1 x).continuousOn).prodMk ?_
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn
    ((hc.2.comp (by fun_prop : ContDiffOn ℝ ∞ (fun t : ℝ => (x, t)) J)
      (fun t ht => ⟨mem_univ x, ht⟩)).continuousOn)

end ProductCurve

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
