import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Christoffel
import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelVariation

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped Manifold ContDiff BigOperators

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

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelMetricVariationEquationInFrameOn_of_metricVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    ChristoffelMetricVariationEquationInFrameOn
      (I := I) S gInv frame hframe metricCovDerivDt :=
  christoffelVariationEquationInFrameOn_of_pairing_local
    (I := I) S gInv frame hframe
    (connectionVariationLoweredRHSFromMetricVariationInFrame metricCovDerivDt)
    hinv
    (connectionVariationPairing_of_metricVariation
      (I := I) S frame hframe hu pairDt metricCovDerivDt
      hpair hvarDiff hmetric hunique)

omit [SigmaCompactSpace M] [T2Space M] in
private theorem christoffelEvolution_of_inverseMetricDerivative
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hInvDeriv : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M), x ∈ u -> forall a b : Idx,
      HasDerivWithinAt (fun s : Real => gInv s x a b)
        (gInvDt (t : Real) x a b) D.carrier (t : Real))
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  intro t x hx i j k
  have hDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u (christoffelVariationLoweredRHSInFrame nablaRic) :=
    variableMetricConnectionDiffDerivative_of_metricCovDeriv
      (I := I) S frame hframe hu metricCovDerivDt nablaRic
      hmetric hmetricRicci
  have h :=
    DifferentialGeometry.Geometry.Connection.hasDerivAt_christoffelSymbol_of_inverseMetric_and_connectionDifference_variation
      (I := I) (M := M)
      (cov := fun s => S.family.connection s)
      (frame := frame) (u := u) hframe hx i j k
      (J := D.carrier) (t := (t : Real))
      (gInv := gInv)
      (B := fun s y a b l =>
        connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s y a b l)
      (gInvDt := gInvDt (t : Real) x)
      (BDot := christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x)
      (hInv := hInvDeriv t x hx)
      (hB := hDiff t x hx)
      (hChrist := fun s a b c =>
        gammaSubLocal (I := I) S gInv frame hframe hinv
          (t : Real) s hx a b c)
  simpa [christoffelEvolutionRHSInFrame, connectionDiffLoweredInFrame_self] using h

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolution_of_metricFrameTimeRegularity
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hmetricFrame :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  exact christoffelEvolution_of_inverseMetricDerivative
    (I := I) S gInv gInvDt frame hframe hu metricCovDerivDt nablaRic
    (fun t x hx a b => hmetricFrame.inverseMetricDerivative t x hx a b)
    hmetricFrame.nondegenerateGram hmetric hmetricRicci
omit [SigmaCompactSpace M] [T2Space M] in
theorem gammaEvolutionOfInv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hinvEvolution : InverseMetricEvolutionEquationInFrame
      (I := I) S gInv frame u)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  exact christoffelEvolution_of_inverseMetricDerivative
    (I := I) S gInv
    (fun t x a b =>
      inverseMetricEvolutionRHSInFrame (I := I) S gInv frame t x a b)
    frame hframe hu metricCovDerivDt nablaRic
    (fun t x hx a b => hinvEvolution t x hx a b)
    hinv hmetric hmetricRicci

omit [SigmaCompactSpace M] [T2Space M] in
theorem gammaEvolutionLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hinvEvolution : InverseMetricEvolutionEquationInFrame
      (I := I) S gInv frame u)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  exact christoffelEvolution_of_inverseMetricDerivative
    (I := I) S gInv
    (fun t x a b =>
      inverseMetricEvolutionRHSInFrame (I := I) S gInv frame t x a b)
    frame hframe hu metricCovDerivDt nablaRic
    (fun t x hx a b => hinvEvolution t x hx a b)
    hinv hmetric hmetricRicci

omit [SigmaCompactSpace M] in
theorem christoffelEvolution_of_spacetimeSmoothMetric
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hreg :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (hnabla :
      NablaRicciComponentsByConnectionInFrameOn
        (I := I) S frame u nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic :=
  christoffelEvolution_of_metricFrameTimeRegularity
    (I := I) S gInv gInvDt frame hframe hu
    (fun t x d a b => (-2 : Real) * nablaRic t x d a b)
    nablaRic
    hreg.toMetricFrameTimeRegularityInFrameOnLocal
    (metricCovDerivDerivativeComponents_of_ricciFlow
      (I := I) S hS gInv gInvDt frame hreg nablaRic hnabla)
    (metricCovDerivDerivativeIsRicciFlowInFrame_neg_two
      (M := M) (Idx := Idx) nablaRic)

omit [SigmaCompactSpace M] in
theorem evolution_christoffel_inFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hreg :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (hnabla :
      NablaRicciComponentsByConnectionInFrameOn
        (I := I) S frame u nablaRic)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
      (hx : x ∈ u)
    (i j k : Idx) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection s) frame hframe x i j k)
      (DifferentialGeometry.Tensor.Coordinates.ricciFlowChristoffelEvolutionRHSInFrame
        (nablaRicLastRaisedInFrame (M := M) gInv nablaRic)
        (nablaRicDirectionRaisedInFrame (M := M) gInv nablaRic)
        (t : Real) x i j k)
      D.carrier
      (t : Real) := by
  have hEvolution :
      ChristoffelEvolutionEquationInFrameOn
        (I := I) S gInv frame hframe nablaRic :=
    christoffelEvolution_of_spacetimeSmoothMetric
      (I := I) S hS gInv gInvDt frame hframe hu nablaRic hreg hnabla
  exact (hEvolution t x hx i j k).congr_deriv
    (christoffelEvolutionRHSInFrame_eq_coordinates_rhs
      (M := M) gInv nablaRic (t : Real) x i j k)

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolution_of_ricciFlowMetricVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic :=
  christoffelEvolutionEquationInFrameOn_of_pairing_local
    (I := I) S gInv frame hframe nablaRic hinv
    (connectionVariationPairing_of_ricciFlow
      (I := I) S frame hframe hu pairDt metricCovDerivDt nablaRic
      hpair hvarDiff hmetric hmetricRicci hunique)

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolution_of_koszul
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (pairDt nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hdt : ConnectionPairingDerivativeInFrameOn (I := I) S frame pairDt)
    (hkoszul : KoszulConnectionVariationInFrame (M := M) pairDt nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic :=
  christoffelEvolutionEquationInFrameOn_of_pairing
    (I := I) S gInv frame hframe nablaRic hinv
    (connectionVariationPairing_of_koszul
      (I := I) S frame pairDt nablaRic hdt hkoszul)

end Components

end DifferentialGeometry.RicciFlow
