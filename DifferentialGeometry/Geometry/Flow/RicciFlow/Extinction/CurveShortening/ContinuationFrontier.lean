module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.ContinuationFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [t2M : T2Space M] [compactM : CompactSpace M]
  [nonemptyM : Nonempty M] [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem curveShorteningContinuation_iff_terminalClosure_and_extension
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningContinuation (I := I) (M := M) B ↔
      curveShorteningTerminalClosure (I := I) (M := M) B ∧
        curveShorteningExtension (I := I) (M := M) B := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro T haT hTb c K hK hc hcurv
      obtain ⟨cT, _, hclosed, _⟩ := h T haT hTb c hc K hK hcurv
      obtain ⟨closed, hsol, hagr, _⟩ := hclosed
      exact ⟨closed, hsol, hagr⟩
    · intro T haT hTb c K hK hc hcurv
      obtain ⟨cT, _, _, hext⟩ := h T haT hTb.le c hc K hK hcurv
      exact hext hTb
  · rintro ⟨hclose, hext⟩ T haT hTb c hc K hK hcurv
    obtain ⟨closed, hsol, hagr⟩ := hclose T haT hTb c K hK hc hcurv
    exact ⟨DifferentialGeometry.Geometry.Flow.CurveShortening.SmoothImmersion.slice closed hsol.smooth hsol.immersed T ⟨haT.le, le_rfl⟩,
      fun N e => DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.tendsto_slice_of_terminalClosure e haT hsol hagr hc.smooth hc.immersed,
      ⟨closed, hsol, hagr, fun z => rfl⟩,
      fun hlt => hext T haT hlt c K hK hc hcurv⟩

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem curveShorteningExtension_of_terminalClosure_and_localWindow
    (B : RicciBackground (I := I) (M := M) D a b)
    (hclose : curveShorteningTerminalClosure (I := I) (M := M) B)
    (hwin : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow)
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) :
    curveShorteningExtension (I := I) (M := M) B := by
  intro T haT hTb c K hK hc hcurv
  obtain ⟨closed, hsol, hagr⟩ := hclose T haT hTb.le c K hK hc hcurv
  exact DifferentialGeometry.Geometry.Flow.CurveShortening.exists_extension_of_localWindow B.toSmoothMetricWindow e haT hTb hc
    ⟨closed, hsol, hagr⟩ hwin huniq

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
