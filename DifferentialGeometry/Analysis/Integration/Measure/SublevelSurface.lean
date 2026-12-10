module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Boundary.SublevelMetric
public import DifferentialGeometry.Geometry.Boundary.SurfaceMeasure
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.Measure

open DifferentialGeometry.Geometry.Boundary MeasureTheory
open scoped _root_.Manifold ContDiff

noncomputable section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [local instance] borel
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
  borel (DifferentialGeometry.Topology.Morse.SublevelSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) := ⟨rfl⟩
local instance borelMeasurableSpaceLevelSetSpace
    (f : M → ℝ) (a : ℝ) : MeasurableSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
  borel (DifferentialGeometry.Topology.Morse.LevelSetSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) := ⟨rfl⟩

theorem surfaceMeasure_sublevelMetric_eq_map (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
      (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
    surfaceMeasure (sublevelMetric I g f a hf hreg) =
      Measure.map (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg).symm
        (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (levelSetMetric I g f a hf hreg)) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  let Φ := DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg
  have hg : DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric (sublevelMetric I g f a hf hreg) =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (levelSetMetric I g f a hf hreg) Φ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact inducedMetric_sublevelMetric_inner I g f a hf hreg x v w
  exact (congrArg
    (fun k => Integration.Measure.Riemannian.riemannianVolumeMeasure
      (I := DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModel (modelWithCornersEuclideanHalfSpace (m + 1)))
      (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.Morse.SublevelSpace f a)) k)
    hg).trans (Integration.Measure.riemannianVolumeMeasure_pullback_cross _ Φ)

theorem integral_surfaceMeasure_sublevelMetric_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
      (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
    ∀ u : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.Morse.SublevelSpace f a) → V,
      ∫ x, u x ∂(surfaceMeasure (sublevelMetric I g f a hf hreg)) =
        ∫ y, u ((DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg).symm y)
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
            (M := DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (levelSetMetric I g f a hf hreg)) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  intro u
  rw [surfaceMeasure_sublevelMetric_eq_map]
  exact (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg).symm.toHomeomorph.toMeasurableEquiv
    |>.measurableEmbedding.integral_map u

end

end DifferentialGeometry.Analysis.Integration.Measure
