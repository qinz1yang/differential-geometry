module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Embedded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ImmersedAreaFrontier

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

theorem rfs_csf_immersed_area (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) := by
  obtain ⟨N, ⟨e⟩⟩ := DifferentialGeometry.Topology.LoopSpace.smoothLoopEmbedding_exists (I := I) (Q := M)
  refine rfs_csf_immersed_area_of_embedded_area_of_generic_curves
    (I := I) (M := M) B hdim e γ hγ hi hctr ?_
    (rfs_csf_generic_curves (I := I) (M := M) B hdim e γ hγ hi)
  intro a' b' B' hdim' γ' hγ' hi' hctr' hemb'
  exact rfs_csf_embedded_area (I := I) (M := M)
    B' hdim' γ' hγ' hi' hctr' hemb'

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
