module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Components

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

def KoszulConnectionVariationInFrame
    (pairDt nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall t x i j l,
    pairDt t x i j l =
      christoffelVariationLoweredRHSInFrame nablaRic t x i j l

def ConnectionVariationPairingEquationInFrameOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (i j l : Idx),
    HasDerivWithinAt
      (fun s : Real =>
        (S.metric (t : Real)).inner x (frame l x)
          ((S.connection s (frame j) x) (frame i x)))
      (christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
      D.carrier
      (t : Real)

def ConnectionVariationPairingEquationInFrameOnLocal
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j l : Idx,
      HasDerivWithinAt
        (fun s : Real =>
          (S.metric (t : Real)).inner x (frame l x)
            ((S.connection s (frame j) x) (frame i x)))
        (christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        D.carrier
        (t : Real)

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionPairDt_eq_metricVariationRHS
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S D frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S D frame u metricCovDerivDt)
    (hunique : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
      (hx : x ∈ u)
    (i j l : Idx) :
    pairDt (t : Real) x i j l =
      connectionVariationLoweredRHSFromMetricVariationInFrame
        metricCovDerivDt (t : Real) x i j l := by
  have htcarrier : (t : Real) ∈ D.carrier := D.regular_subset t.2
  have hL : HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Connection.connectionDiffLowered (I := I)
          (S.metric s) (S.connection s) (S.connection (t : Real))
          frame x i j l)
      (pairDt (t : Real) x i j l) D.carrier (t : Real) := by
    simpa only [DifferentialGeometry.Geometry.Connection.connectionDiffLowered,
      connectionDiffLoweredInFrame, connectionDiffVectorInFrame] using hvarDiff t x hx i j l
  have hHijl : HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Connection.metricCovDerivComp (I := I)
          (S.metric s) (S.connection (t : Real)) frame x i j l)
      (metricCovDerivDt (t : Real) x i j l) D.carrier (t : Real) := by
    simpa only [DifferentialGeometry.Geometry.Connection.metricCovDerivComp,
      metricCovDerivCompInFrameAtBase] using hmetric t x hx i j l
  have hHjil : HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Connection.metricCovDerivComp (I := I)
          (S.metric s) (S.connection (t : Real)) frame x j i l)
      (metricCovDerivDt (t : Real) x j i l) D.carrier (t : Real) := by
    simpa only [DifferentialGeometry.Geometry.Connection.metricCovDerivComp,
      metricCovDerivCompInFrameAtBase] using hmetric t x hx j i l
  have hHlij : HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Geometry.Connection.metricCovDerivComp (I := I)
          (S.metric s) (S.connection (t : Real)) frame x l i j)
      (metricCovDerivDt (t : Real) x l i j) D.carrier (t : Real) := by
    simpa only [DifferentialGeometry.Geometry.Connection.metricCovDerivComp,
      metricCovDerivCompInFrameAtBase] using hmetric t x hx l i j
  have hrel :=
    DifferentialGeometry.Geometry.Connection.two_mul_hasDerivAt_connectionDiffLowered_eq_cyclic_metricCovDeriv
      (I := I) (D := D.carrier) (t := (t : Real))
      (g_s := fun s : Real => S.metric s)
      (nabla_s := fun s : Real => S.connection s)
      frame hframe hu hx i j l
      (fun s hs => DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.leviCivita (I := I) S ⟨s, hs⟩)
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.leviCivita (I := I) S ⟨(t : Real), htcarrier⟩).2
      htcarrier (hunique t) hL hHijl hHjil hHlij
  unfold connectionVariationLoweredRHSFromMetricVariationInFrame
  linarith

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionVariationPairing_of_metricVariation
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S D frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S D frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S D frame u metricCovDerivDt)
    (hunique : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M), x
      ∈ u ->
      forall i j l : Idx,
        HasDerivWithinAt
          (fun s : Real =>
            (S.metric (t : Real)).inner x (frame l x)
              ((S.connection s (frame j) x) (frame i x)))
          (connectionVariationLoweredRHSFromMetricVariationInFrame
            metricCovDerivDt (t : Real) x i j l)
          D.carrier
          (t : Real) := by
  intro t x hx i j l
  exact (hpair t x hx i j l).congr_deriv
    (connectionPairDt_eq_metricVariationRHS
      (I := I) S frame hframe hu pairDt metricCovDerivDt
      hvarDiff hmetric hunique t x hx i j l)

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionVariationPairing_of_ricciFlow
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S D frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S D frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S D frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic)
    (hunique : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    ConnectionVariationPairingEquationInFrameOnLocal
      (I := I) S D frame u nablaRic := by
  intro t x hx i j l
  have hmetricVar :=
    connectionVariationPairing_of_metricVariation
      (I := I) S frame hframe hu pairDt metricCovDerivDt
      hpair hvarDiff hmetric hunique t x hx i j l
  refine hmetricVar.congr_deriv ?_
  unfold connectionVariationLoweredRHSFromMetricVariationInFrame
    christoffelVariationLoweredRHSInFrame
  rw [hmetricRicci (t : Real) x i j l,
    hmetricRicci (t : Real) x j i l,
    hmetricRicci (t : Real) x l i j]
  ring

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem connectionVariationPairing_of_koszul
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (pairDt nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hdt : ConnectionPairingDerivativeInFrameOn (I := I) S D frame pairDt)
    (hkoszul : KoszulConnectionVariationInFrame (M := M) pairDt nablaRic) :
    ConnectionVariationPairingEquationInFrameOn
      (I := I) S D frame nablaRic := by
  intro t x i j l
  exact (hdt t x i j l).congr_deriv (hkoszul (t : Real) x i j l)

end Components

end DifferentialGeometry.RicciFlow
