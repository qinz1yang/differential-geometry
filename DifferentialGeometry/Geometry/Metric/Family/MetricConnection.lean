module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import DifferentialGeometry.Analysis.TimeInterval
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

public section

open DifferentialGeometry.Analysis.TimeInterval

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

structure MetricConnectionFamily (Time : Type*) where
  metric : Time -> SmoothRiemannianMetric I M
  connection : Time -> CovariantDerivative I E (TangentSpace I : M -> Type _)
  metricCompatible : forall t : Time,
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) (connection t)
      (metric t)

structure MetricConnectionFamilyOn (D : RealTimeInterval) where
  metric : Real -> SmoothRiemannianMetric I M
  connection : Real -> CovariantDerivative I E (TangentSpace I : M -> Type _)
  metricCompatible : forall t : RealTimeInterval.FlowTime D,
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (connection (t : Real)) (metric (t : Real))

namespace MetricConnectionFamily

@[expose] def restrict
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (D : RealTimeInterval) :
    MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := G.metric
  connection := G.connection
  metricCompatible := fun t => G.metricCompatible (t : Real)

end MetricConnectionFamily

namespace MetricConnectionFamilyOn

def toFlowTimeFamily
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D) :
    MetricConnectionFamily (I := I) (M := M) (RealTimeInterval.FlowTime D) where
  metric := fun t => G.metric (t : Real)
  connection := fun t => G.connection (t : Real)
  metricCompatible := fun t => G.metricCompatible t

def toRegularTimeFamily
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D) :
    MetricConnectionFamily (I := I) (M := M) (RealTimeInterval.RegularTime D) where
  metric := fun t => G.metric (t : Real)
  connection := fun t => G.connection (t : Real)
  metricCompatible := fun t => G.metricCompatible (RealTimeInterval.regularToFlow t)

@[expose] def metricAt
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.FlowTime D) :
    SmoothRiemannianMetric I M :=
  G.metric (t : Real)

@[expose] def connectionAt
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.FlowTime D) :
    CovariantDerivative I E (TangentSpace I : M -> Type _) :=
  G.connection (t : Real)

end MetricConnectionFamilyOn

section IntervalSmoothness

variable [FiniteDimensional Real E]

@[expose] def tensor0SFamilyContinuousOnSet
    (s : Nat) (K : Set Real)
    (A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    Prop :=
  Continuous (fun q : {t : Real // t ∈ K} × M =>
    TotalSpace.mk' (Tensor0SModel s Real E)
      (E := fun x : M => Tensor0SSpace s I x) q.2 (A q.1.1 q.2))

abbrev SmoothTwoTensorFamily : Type _ :=
  Real -> Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) 2

structure SmoothTwoTensorFamilyOnSet
    (K : Set Real) (A : SmoothTwoTensorFamily (I := I) (M := M)) : Prop where
  coeff :
    ∀ (x : M) (X Y : TangentSpace I x),
      ContDiffOn Real ⊤
        (fun t : Real => A t x (fun i : Fin 2 => if i = 0 then X else Y)) K
  tensor_cont :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => A t x)

structure MetricFamilySmoothOn
    (D : RealTimeInterval)
    (g_fam : ℝ → SmoothRiemannianMetric I M) : Prop where
  coeff :
    forall (x : M) (X Y : TangentSpace I x),
    ContDiffOn Real ∞ (fun t : Real => (g_fam t).inner x X Y) D.regular
  coeff_cont :
    forall (x : M) (X Y : TangentSpace I x),
    ContinuousOn (fun t : Real => (g_fam t).inner x X Y) D.carrier
  metricTensor_cont :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 D.carrier
      (fun t x => Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (g_fam t) x)
  frameCompSmooth :
    forall {Idx : Type} [Fintype Idx]
      (frame : Idx -> (x : M) -> TangentSpace I x) {u : Set M},
      IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u ->
      forall i j : Idx,
        ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun p : Real × M =>
            (g_fam p.1).inner p.2 (frame i p.2) (frame j p.2))
          (D.regular ×ˢ u)

@[expose] noncomputable def metricCoeff
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (x : M) (X Y : TangentSpace I x) : Real -> Real :=
  fun t => (g_fam t).inner x X Y

end IntervalSmoothness

end DifferentialGeometry.Geometry.Metric.Family
