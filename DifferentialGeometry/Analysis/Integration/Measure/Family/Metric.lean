module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Metric.Family.Basic

@[expose] public section


set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Integration.Measure.Family

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance Metric.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev metricForMeasure (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric I M :=
  g

abbrev volumeMeasureAt [T2Space M] [SigmaCompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
      (t : Time) :
    MeasureTheory.Measure M :=
  Riemannian.riemannianVolumeMeasure (I := I) (M := M) (G.metric t)

abbrev volumeMeasureOn [T2Space M] [SigmaCompactSpace M]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D) :
  MeasureTheory.Measure M :=
  Riemannian.riemannianVolumeMeasure (I := I) (M := M) (G.metricAt t)

@[simp]
theorem volumeMeasureOn_eq_metric [T2Space M] [SigmaCompactSpace M]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D) :
    volumeMeasureOn (I := I) (M := M) G t =
      Riemannian.riemannianVolumeMeasure (I := I) (M := M) (G.metric (t : Real)) := rfl

theorem volumeMeasureAt_isLocallyFiniteMeasure [T2Space M] [SigmaCompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
      (t : Time) :
    IsLocallyFiniteMeasure (volumeMeasureAt (I := I) (M := M) G t) := by
  exact Riemannian.riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) (M := M)
    (G.metric t)

theorem volumeMeasureAt_sigmaFinite [T2Space M] [SigmaCompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
      (t : Time) :
    SigmaFinite (volumeMeasureAt (I := I) (M := M) G t) := by
  exact Riemannian.riemannianVolumeMeasure_sigmaFinite (I := I) (M := M)
    (G.metric t)

theorem volumeMeasureAt_isFiniteMeasure_of_compactSpace
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
      (t : Time) :
    IsFiniteMeasure (volumeMeasureAt (I := I) (M := M) G t) := by
  exact Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := I) (M := M) (G.metric t)

theorem volumeMeasureOn_isLocallyFiniteMeasure [T2Space M] [SigmaCompactSpace M]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D) :
    IsLocallyFiniteMeasure (volumeMeasureOn (I := I) (M := M) G t) := by
  exact Riemannian.riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) (M := M)
    (G.metricAt t)

theorem volumeMeasureOn_sigmaFinite [T2Space M] [SigmaCompactSpace M]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D) :
    SigmaFinite (volumeMeasureOn (I := I) (M := M) G t) := by
  exact Riemannian.riemannianVolumeMeasure_sigmaFinite (I := I) (M := M)
    (G.metricAt t)

theorem volumeMeasureOn_isFiniteMeasure_of_compactSpace
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D) :
    IsFiniteMeasure (volumeMeasureOn (I := I) (M := M) G t) := by
  exact Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := I) (M := M) (G.metricAt t)

end

end DifferentialGeometry.Analysis.Integration.Measure.Family
