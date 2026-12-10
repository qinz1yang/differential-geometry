module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Diffeomorphism
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BackgroundBounds
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea

public section

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]

theorem exists_ricciBackground_pullback [I.Boundaryless] [CompactSpace A]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) :
    ∃ B' : RicciBackground (I := 𝓘(ℝ, E)) (M := A) D a b,
      B'.family = (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family)
        Φ.symm) := by
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) := B.family
  obtain ⟨B', hB', _⟩ := rfs_csf_background (S.pullback Φ.symm)
    (IsSolutionOn.pullback S B.equation Φ.symm) B.lt B.regular
  exact ⟨B', hB'⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end
