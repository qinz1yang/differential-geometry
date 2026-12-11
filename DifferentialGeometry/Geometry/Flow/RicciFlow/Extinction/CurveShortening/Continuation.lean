module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Continuation
public import DifferentialGeometry.Geometry.Flow.CurveShortening.FamilyDependence
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ParabolicUniqueness
public import DifferentialGeometry.Analysis.Parabolic.ContinuousDependence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Connection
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

variable [SigmaCompactSpace M] [t2M : T2Space M] [compactM : CompactSpace M] [nonemptyM : Nonempty M]
  [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem rfs_csf_continuation (B : RicciBackground (I := I) (M := M) D a b)
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    (K : ℝ) (hK : 0 ≤ K)
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (hclose : curveShorteningTerminalClosure (I := I) (M := M) B)
    (hwin : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow)
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) :
    ∃ cT : DifferentialGeometry.Geometry.Flow.CurveShortening.SmoothImmersion (I := I) (M := M),
      (∀ (N : ℕ) (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N),
        letI := DifferentialGeometry.Geometry.Flow.CurveShortening.smoothImmersionTopology e
        Tendsto
          (fun t : {t : ℝ // t ∈ Ico a T} => DifferentialGeometry.Geometry.Flow.CurveShortening.SmoothImmersion.slice c hc.smooth hc.immersed t.1 t.2)
          (Filter.comap Subtype.val (𝓝[<] T)) (𝓝 cT)) ∧
      (∃ closed : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M, closed.IsSolutionOn B.family.metric (Icc a T) ∧
        (∀ z t, t ∈ Ico a T → closed z t = c z t) ∧ (∀ z, closed z T = cT.map z)) ∧
      (T < b → ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M,
        extended.IsSolutionOn B.family.metric (Icc a (T + τ)) ∧
        (∀ z t, t ∈ Ico a T → extended z t = c z t)) := by
  obtain ⟨closed, hsol, hagr⟩ := hclose T haT hTb c K hK hc hcurv
  refine ⟨DifferentialGeometry.Geometry.Flow.CurveShortening.SmoothImmersion.slice closed hsol.smooth hsol.immersed T ⟨haT.le, le_rfl⟩, ?_,
    ⟨closed, hsol, hagr, fun z => rfl⟩, ?_⟩
  · intro N' e'
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.tendsto_slice_of_terminalClosure e' haT hsol hagr hc.smooth hc.immersed
  · intro hTb'
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.exists_extension_of_localWindow B.toSmoothMetricWindow e haT hTb' hc
      ⟨closed, hsol, hagr⟩ hwin huniq

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem maximal_curvature_unbounded (B : RicciBackground (I := I) (M := M) D a b)
    {T : ℝ} (haT : a < T) (hTb : T < b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    (hmax : ∀ u : ℝ, T < u → u ≤ b →
      ¬∃ extended : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M, extended.IsSolutionOn B.family.metric (Icc a u) ∧
        ∀ z t, t ∈ Ico a T → extended z t = c z t)
    (hclose : curveShorteningTerminalClosure (I := I) (M := M) B)
    (hwin : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow)
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) :
    ∀ K : ℝ, ∃ x t, t ∈ Ico a T ∧ K < c.curvature B.family.metric x t := by
  intro K
  by_contra! hbound
  have hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ max K 0 := by
    intro x t ht
    exact (hbound x t ht).trans (le_max_left K 0)
  obtain ⟨cT, hlimit, hclosed, hextend⟩ :=
    rfs_csf_continuation B haT hTb.le c hc (max K 0) (le_max_right K 0) hcurv hclose hwin huniq e
  obtain ⟨τ, hτ, hτb, extended, hsol, heq⟩ := hextend hTb
  exact hmax (T + τ) (lt_add_of_pos_right T hτ) hτb ⟨extended, hsol, heq⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
