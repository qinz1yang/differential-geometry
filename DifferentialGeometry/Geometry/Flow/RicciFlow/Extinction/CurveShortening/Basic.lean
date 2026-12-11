module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

end CurveMap

variable [SigmaCompactSpace M] [T2Space M]

structure RicciBackground (D : Analysis.TimeInterval.RealTimeInterval) (a b : ℝ) extends
    DifferentialGeometry.Geometry.Flow.CurveShortening.SmoothMetricWindow (I := I) (M := M) D a b where
  equation : DifferentialGeometry.RicciFlow.IsSolutionOn family D
  B₀ : ℝ
  B₁ : ℝ
  B₂ : ℝ
  B₀_nonneg : 0 ≤ B₀
  B₁_nonneg : 0 ≤ B₁
  B₂_nonneg : 0 ≤ B₂
  ricci_bound : ∀ t ∈ Icc a b, ∀ p : M,
    normSq0S (family.metric t) p 2 (family.ricciAt t p) ≤ B₀ ^ 2
  riemann_bound : ∀ t ∈ Icc a b, ∀ p : M,
    normSq0S (family.metric t) p 4 (family.rm04At t p) ≤ B₁ ^ 2
  nablaRicci_bound : ∀ t ∈ Icc a b, ∀ p : M,
    normSq0S (family.metric t) p 3
      (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun 2 (family.connection t) (family.ricci t) p) ≤ B₂ ^ 2

def RicciBackground.C {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) : ℝ :=
  1 + 3 * B.B₀ + B.B₁ + 3 * B.B₂

namespace CurveMap

end CurveMap

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
