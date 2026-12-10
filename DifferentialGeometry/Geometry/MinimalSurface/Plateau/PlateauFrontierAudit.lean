module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskAreaDensity
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskSmoothness
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauUpperComparisonReduction
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Width


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

section StandardEuclideanConstDisk

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

theorem SmoothDisk.const_isHarmonic (g : SmoothRiemannianMetric 𝓘(ℝ, F) M) (q : M) :
    (SmoothDisk.const (I := 𝓘(ℝ, F)) (Q := M) q).IsHarmonic g :=
  SmoothDisk.isHarmonic_of_diskMapTension_eq_zero_on_ball
    (SmoothDisk.const (I := 𝓘(ℝ, F)) (Q := M) q) g (Geometry.smoothDiskExtension_const q)
    (fun z _ => Geometry.diskMapTension_const g q z)

end StandardEuclideanConstDisk

end DifferentialGeometry.RicciFlow.Extinction.Width
