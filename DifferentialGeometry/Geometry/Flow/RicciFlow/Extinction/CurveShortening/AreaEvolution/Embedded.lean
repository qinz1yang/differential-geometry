module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.MinimizingDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauExistence

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [hBoundary : I.Boundaryless] [hT2 : T2Space M]
    [hCompact : CompactSpace M] [hNonempty : Nonempty M]

variable [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty

omit hNonempty in
theorem rfs_csf_embedded_area (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) :
    ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) -
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h ≤
        -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  intro t ht
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  let gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop I M := DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.regularLoopSlice γ hγ t htcc
  have hslice : ContMDiff 𝓘(ℝ, ℝ) I ∞ (DifferentialGeometry.Topology.LoopSpace.loopLift gamma.toContinuousLoop) :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).smooth_slice hγ htcc
  have himm : ∀ x, DifferentialGeometry.Topology.LoopSpace.loopVelocity (I := I) gamma.toContinuousLoop x ≠ 0 :=
    fun x => hi x t htcc
  obtain ⟨u, sigma, htrace, hconf, hharm, hmin⟩ := DifferentialGeometry.Geometry.MinimalSurface.Plateau.exists_conformal_harmonic_minimizing_disk_of_isContractibleLoop
    (B.family.metric t) gamma hslice (hemb t htcc) himm (hctr t htcc)
  exact leastArea_slope_le_of_conformal_minimizing_disk B hdim γ hγ hi hemb t ht
    (hctr t htcc) u sigma htrace hconf hharm hmin

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
