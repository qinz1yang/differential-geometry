module

public import DifferentialGeometry.Geometry.Metric.Family.Basic

@[expose] public section


set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle
open CovariantDerivative
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

section Smoothness

variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

def ConnectionFamilySmooth
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time) : Prop :=
  forall t : Time, ContMDiffCovariantDerivative (G.connection t) ∞

theorem connection_smooth_at_of_connectionFamilySmooth
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (hG : ConnectionFamilySmooth G) (t : Time) :
    ContMDiffCovariantDerivative (G.connection t) ∞ :=
  hG t

def ConnectionFamilySmoothOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D) : Prop :=
  forall t : Analysis.TimeInterval.RealTimeInterval.FlowTime D, ContMDiffCovariantDerivative (G.connectionAt t) ∞

theorem connection_smooth_at_of_connectionFamilySmoothOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D)
    (hG : ConnectionFamilySmoothOn (I := I) (M := M) G)
    (t : Analysis.TimeInterval.RealTimeInterval.FlowTime D) :
    ContMDiffCovariantDerivative (G.connectionAt t) ∞ :=
  hG t

end Smoothness

end DifferentialGeometry.Geometry.Connection
