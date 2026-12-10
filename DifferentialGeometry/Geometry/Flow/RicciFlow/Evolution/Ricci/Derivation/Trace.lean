module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Curvature.Components.Christoffel
public import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

def RicciTensorRealizesRm04TraceInFrameOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall t : Real,
    DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm04TraceInFrame
      (I := I) (S.ricci t) (Rm04 t) (gInv t) frame

def RicciTensorRealizesRm04FirstTraceInFrameOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall t : Real,
    DifferentialGeometry.Geometry.Curvature.RicciTensorRealizesRm04FirstTraceInFrame
      (I := I) (S.ricci t) (Rm04 t) (gInv t) frame

def RicciTensorRealizesRm04FirstTraceInFrameOnRegular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
    DifferentialGeometry.Geometry.Curvature.RicciTensorRealizesRm04FirstTraceInFrame
      (I := I) (S.ricci (t : Real)) (Rm04 (t : Real)) (gInv (t : Real)) frame

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] in
theorem ricciCompInFrame_eq_metricRm04_trace
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (htrace : RicciTensorRealizesRm04TraceInFrameOn
      (I := I) S Rm04 gInv frame)
    (t : Real) (x : M) (i j : Idx) :
    ricciCompInFrame (I := I) S frame t x i j =
      ∑ k : Idx, ∑ l : Idx,
        gInv t x k l *
          DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x k i j l := by
  unfold ricciCompInFrame
  rw [← S.ricci_apply t x]
  exact DifferentialGeometry.Geometry.Curvature.ricciComp_eq_trace (I := I)
    (S.ricci t) (Rm04 t) (gInv t) frame (htrace t) x i j

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem metricInverseInBasis_of_local
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
      (I := I) (M := M) (S.metric t) x
      (hframe.toBasisAt hx) (fun i j : Idx => gInv t x i j) := by
  intro i j
  constructor
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).1
  · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
      (hinv t x hx i j).2

omit [SigmaCompactSpace M] in
theorem ricciTensorRealizesRm04FirstTraceInFrameOnRegular_of_rm13Trace
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {u : Set M}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicTrace13 : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime
      D,
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
        (S.ricci (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x))
    :
    RicciTensorRealizesRm04FirstTraceInFrameOnRegular
      (I := I) S D Rm04 gInv frame := by
  intro t x i j
  have hx : x ∈ u := hcover x
  have hinvAt :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (M := M) (S.metric (t : Real)) x
        (hframe.toBasisAt hx)
        (fun a b : Idx => gInv (t : Real) x a b) :=
    metricInverseInBasis_of_local
      (I := I) S gInv frame hframe hinv (t : Real) hx
  have hAt :=
    DifferentialGeometry.Geometry.Curvature.ricciFirstTraceAt_of_curvatureTensor_section
      (I := I) (S.metric (t : Real)) (hframe.toBasisAt hx)
      (fun a b : Idx => gInv (t : Real) x a b) hinvAt
      (S.ricci (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRicTrace13 t) (hLower t x)
  simpa [DifferentialGeometry.Geometry.Curvature.RicciTensorRealizesRm04FirstTraceInFrame,
    IsLocalFrameOn.toBasisAt_coe] using hAt i j

def ConnectionLocallySmoothOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop :=
  forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.connection (t : Real)) (1 : WithTop ℕ∞)

def RicciSymmetricInFrameOnRegular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x i j,
    ricciCompInFrame (I := I) S frame (t : Real) x i j =
      ricciCompInFrame (I := I) S frame (t : Real) x j i

omit [SigmaCompactSpace M] in
theorem ricciSymm_regular
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {u : Set M}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hTrace : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hPair : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      forall W X Y Z : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 W X Y Z) =
          Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y Z W X))
    (hOutput : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (hInput : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      forall X Y Z W : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y X Z W) =
          -Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 X Y Z W)) :
    RicciSymmetricInFrameOnRegular (I := I) S D frame := by
  intro t x i j
  let basis := hframe.toBasisAt (hcover x)
  have hinvAt :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (M := M) (S.metric (t : Real)) x
        basis (fun a b : Idx => gInv (t : Real) x a b) :=
    metricInverseInBasis_of_local
      (I := I) S gInv frame hframe hinv (t : Real)
      (hcover x)
  have hsym :=
    DifferentialGeometry.Geometry.Curvature.ricciSymm_of_rm04 (I := I) basis
      (fun a b : Idx => gInv (t : Real) x a b)
      (S.ricci (t : Real) x) (Rm04 (t : Real) x)
      (hTrace t x) (hPair t x) (hOutput t x) (hInput t x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.symmetric
        (I := I) (M := M) (S.metric (t : Real)) x basis
        (fun a b : Idx => gInv (t : Real) x a b) hinvAt)
      i j
  simpa [basis, ricciCompInFrame, DifferentialGeometry.Geometry.Curvature.ricciComp,
    DifferentialGeometry.Geometry.Curvature.ricciComp, IsLocalFrameOn.toBasisAt_coe] using hsym

def RiemannEvolutionEquationInFrameOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (rm04Dt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (a i j l : Idx),
    HasDerivWithinAt
      (fun s : Real => DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 s) frame x a
        i j l)
      (rm04Dt (t : Real) x a i j l)
      D.carrier
      (t : Real)

end Components

end DifferentialGeometry.RicciFlow
