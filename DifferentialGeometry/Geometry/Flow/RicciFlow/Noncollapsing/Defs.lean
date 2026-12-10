module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.Metric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Noncollapsing

noncomputable section

universe u uE uH

open _root_.Bundle MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

structure FlowMetricBall (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D) where
  center : M
  radius : Real
  radius_pos : 0 < radius

namespace FlowMetricBall

variable {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
variable {time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D}
variable {time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D}

def setAt (B : FlowMetricBall S time) (t : Real) : Set M :=
  {x : M | DifferentialGeometry.riemannianEDistOf
    (I := I) (S.metric t) B.center x < ENNReal.ofReal B.radius}

def set (B : FlowMetricBall S time) : Set M :=
  B.setAt (time : Real)

def volume (B : FlowMetricBall S time) : ℝ≥0∞ :=
  DifferentialGeometry.Analysis.Integration.Measure.Family.volumeMeasureOn
    (I := I) (M := M) (S.family D) time B.set

def rmNormSq (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x)

def IsRmControlled (B : FlowMetricBall S time) : Prop :=
  Set.Icc ((time : Real) - B.radius ^ 2) (time : Real) ⊆ D.carrier ∧
    ∀ t ∈ Set.Icc ((time : Real) - B.radius ^ 2) (time : Real), ∀ x ∈ B.setAt t,
      B.radius ^ 4 * rmNormSq S t x ≤ 1

def IsKappaNoncollapsed (kappa : Real) (B : FlowMetricBall S time) : Prop :=
  0 < kappa ∧
    ENNReal.ofReal kappa * ENNReal.ofReal B.radius ^ Module.finrank Real E ≤ B.volume

def Nested (small large : FlowMetricBall S time) : Prop :=
  small.set ⊆ large.set

theorem volume_mono {small large : FlowMetricBall S time} (h : small.Nested large) :
    small.volume ≤ large.volume := by
  unfold volume
  exact measure_mono h

end FlowMetricBall

def KappaNoncollapsedBelowScale
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (kappa rho : Real) : Prop :=
  0 < rho ∧ ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D)
    (B : FlowMetricBall S t), B.radius ≤ rho →
    B.IsRmControlled → B.IsKappaNoncollapsed kappa

def NoLocalCollapsing
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (rho : Real) : Prop :=
  ∃ kappa : Real, 0 < kappa ∧ KappaNoncollapsedBelowScale S D kappa rho

end

end DifferentialGeometry.RicciFlow.Noncollapsing
