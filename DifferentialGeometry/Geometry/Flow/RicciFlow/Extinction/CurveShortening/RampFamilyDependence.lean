module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps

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
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ} {N : ℕ}

theorem RampFamilyInput.exists_isSolutionOn_and_contMDiffOn_projection_slice
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (L : RampFamilyInput (I := I) (M := M) (D := D) (a := a) (b := b) (N := N) B lambda e)
    {c₀ : ProductCurve M} (hs₀ : c₀.SmoothOn (I := I) {a})
    (hr₀ : c₀.IsRampOn B.family.metric lambda {a})
    {c : ProductCurve M} (hs : c.SmoothOn (I := I) {a})
    (hr : c.IsRampOn B.family.metric lambda {a}) :
    ∃ sol : ProductCurve M,
      sol.IsSolutionOn B.family.metric lambda (Icc a b) ∧
        (∀ z, sol.map z a = c.map z a) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I ∞
          (fun z : ℝ => (sol.map (z : Surgery.Topology.Circle) a).1) univ := by
  obtain ⟨solFam, -, hsol⟩ := L.local_dependence c₀ hs₀ hr₀
  obtain ⟨hsol_sol, -, hsol_map⟩ := hsol c hs hr
  refine ⟨solFam c hs hr, hsol_sol, hsol_map, ?_⟩
  simpa only [ProductCurve.projection, CurveMap.lift] using
    CurveMap.space_slice_contMDiffOn (solFam c hs hr).projection (Icc a b)
      hsol_sol.smooth.1 a ⟨le_rfl, B.lt.le⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
